'use strict';
const express = require('express');
const http = require('http');
const { Server } = require('socket.io');

const app = express();
app.use(express.static('public'));
const server = http.createServer(app);
const io = new Server(server);

const MAP_W = 2400, MAP_H = 1800;
const TICK = 1000 / 60;      // мир работает на 60 Гц
const STATE_EVERY = 2;       // полный снимок — каждые 2 тика (30 Гц)
const PORT = process.env.PORT || 3000; // для хостинга

const WEAPONS = [
    { dmg: 16, cd: 10, spread: .1,  pellets: 1, speed: 13 },
    { dmg: 9,  cd: 5,  spread: .28, pellets: 1, speed: 14 },
    { dmg: 8,  cd: 34, spread: .55, pellets: 6, speed: 11 },
    { dmg: 60, cd: 40, spread: .02, pellets: 1, speed: 22, pierce: 3 },
    { dmg: 7,  cd: 2,  spread: .35, pellets: 1, speed: 15 },
];
const SHOP = [
    { name: '+25 МАКС. HP',       base: 45,  max: 99, apply: p => { p.maxHp += 25; p.hp = p.maxHp; } },
    { name: 'УРОН +15%',          base: 60,  max: 99, apply: p => p.dmgMul *= 1.15 },
    { name: 'СКОРОСТРЕЛЬН. +10%', base: 55,  max: 99, apply: p => p.rateMul *= .9 },
    { name: 'СКОРОСТЬ +8%',       base: 50,  max: 99, apply: p => p.speed *= 1.08 },
    { name: 'БРОНЯ +6%',          base: 70,  max: 6,  apply: p => p.armor = Math.min(.6, p.armor + .06) },
    { name: 'РЕГЕНЕРАЦИЯ +1/с',   base: 90,  max: 99, apply: p => p.regen += 1 },
    { name: 'РЫВОК БЫСТРЕЕ',      base: 65,  max: 4,  apply: p => p.dashCdMax = Math.round(p.dashCdMax * .8) },
    { name: 'ГРАНАТЫ x3',         base: 40,  max: 99, apply: p => p.grenades += 3 },
    { name: 'ЛЕЧЕНИЕ ПОЛНОЕ',     base: 30,  max: 99, apply: p => p.hp = p.maxHp },
    { name: 'ОРУЖИЕ: СНАЙПЕРКА',  base: 260, max: 1,  apply: p => p.unlocked[3] = true },
    { name: 'ОРУЖИЕ: МИНИГАН',    base: 450, max: 1,  apply: p => p.unlocked[4] = true },
];

// ================= СОБЫТИЯ =================
const EVENTS = [
    { id: 'horde',  name: 'ОРДА! Зомби валят толпой',       dur: 900,  spawnMul: 3 },
    { id: 'gold',   name: 'ЗОЛОТАЯ ЛИХОРАДКА — монеты x2',  dur: 1200, coinMul: 2 },
    { id: 'frenzy', name: 'БЕШЕНСТВО — зомби ускорились!',  dur: 720,  zSpeedMul: 1.6 },
    { id: 'fog',    name: 'СМЕРТНЫЙ ТУМАН — света мало',    dur: 900,  fog: true },
];
let activeEvent = null;
let eventTimer = 2400 + Math.floor(Math.random() * 1800); // первое событие через 40-70 с

// ================= МИР =================
const players = new Map();
const zombies = [], bullets = [], spits = [], grenades = [], pickups = [], obstacles = [];
let wave = 0, waveKills = 0, waveQuota = 8, gameState = 'menu';
const shopBought = SHOP.map(() => 0);
let zid = 0, bid = 0, spawnTimer = 0, spawnInterval = 90, tickCount = 0;

function genObstacles() {
    const tryPlace = () => {
        for (let t = 0; t < 40; t++) {
            const x = 80 + Math.random() * (MAP_W - 160), y = 80 + Math.random() * (MAP_H - 160);
            if (Math.hypot(x - MAP_W/2, y - MAP_H/2) < 160) continue;
            if (obstacles.every(o => Math.hypot(o.x - x, o.y - y) > 95)) return { x, y };
        }
        return null;
    };
    for (let i = 0; i < 18; i++) { const p = tryPlace(); if (p) obstacles.push({ ...p, r: 20, kind: 'crate', hp: 30, maxHp: 30 }); }
    for (let i = 0; i < 10; i++) { const p = tryPlace(); if (p) obstacles.push({ ...p, r: 15, kind: 'barrel', hp: 10, maxHp: 10 }); }
}
genObstacles();

const dist = (a, b) => Math.hypot(a.x - b.x, a.y - b.y);
const fx = (e) => io.emit('fx', e);
const emitBanner = (text) => io.emit('banner', text);

function newPlayer(id) {
    return { id, name: 'Игрок ' + id.slice(0, 4),
        x: MAP_W/2, y: MAP_H/2, r: 15, speed: 4, hp: 100, maxHp: 100,
        dmgMul: 1, rateMul: 1, armor: 0, regen: 0,
        dashCd: 0, dashCdMax: 70, dashTime: 0, invuln: 0, shield: 0,
        grenades: 2, grenCd: 0, rapid: 0, shootCd: 0,
        unlocked: [true, false, false, false, false], cur: 0,
        aimA: 0, keys: {}, coins: 30, kills: 0, score: 0, combo: 0, comboT: 0,
        dead: false, deathT: 0 };
}
function hurtPlayer(p, dmg) {
    if (p.dead || p.invuln > 0 || p.shield > 0) return;
    dmg *= (1 - p.armor);
    p.hp -= dmg; p.invuln = 25;
    fx({ t: 'hurt', id: p.id, x: p.x, y: p.y });
    if (p.hp <= 0) { p.hp = 0; p.dead = true; p.deathT = 180; p.combo = 0; }
}

// ================= ЗОМБИ =================
function spawnZombie(force) {
    const list = [...players.values()].filter(p => !p.dead);
    if (!list.length) return;
    const target = list[Math.floor(Math.random() * list.length)];
    const a = Math.random() * Math.PI * 2, d = 560 + Math.random() * 140;
    const x = Math.max(-25, Math.min(MAP_W + 25, target.x + Math.cos(a) * d));
    const y = Math.max(-25, Math.min(MAP_H + 25, target.y + Math.sin(a) * d));
    const roll = Math.random();
    const t = force || (roll < .5 ? 'walker' : roll < .7 ? 'runner' : roll < .82 ? 'tank'
            : roll < .9 ? 'exploder' : roll < .96 ? 'spitter' : 'shield');
    let z;
    switch (t) {
        case 'walker':   z = { hp: 30,            speed: 1.1 + wave*.06, r: 14 }; break;
        case 'runner':   z = { hp: 20,            speed: 2.2 + wave*.09, r: 11 }; break;
        case 'tank':     z = { hp: 90 + wave*6,   speed: .7  + wave*.03, r: 21 }; break;
        case 'exploder': z = { hp: 25,            speed: 1.8 + wave*.07, r: 13, exploder: true }; break;
        case 'spitter':  z = { hp: 35,            speed: 1.0 + wave*.04, r: 13, spitter: true, shootCd: 90 }; break;
        case 'shield':   z = { hp: 70 + wave*4,   speed: .9  + wave*.05, r: 15, shield: true }; break;
        default:         z = { hp: 300 + wave*50, speed: .9  + wave*.02, r: 32, boss: true }; break;
    }
    Object.assign(z, { id: zid++, type: t, maxHp: z.hp, x, y, angle: 0, flash: 0, wob: Math.random() * 6.28 });
    if (z.boss) { z.chargeCd = 180; z.charging = 0; z.spawned = false; }
    zombies.push(z);
}
function hurtZombie(z, dmg, ang, killer) {
    if (z.shield && ang !== undefined && Math.abs(ang - z.angle) < Math.PI * .4) dmg *= .3;
    z.hp -= dmg; z.flash = 6;
    if (ang !== undefined) { z.x += Math.cos(ang) * 3; z.y += Math.sin(ang) * 3; }
    if (z.hp <= 0) killZombie(z, killer);
}
function killZombie(z, killer) {
    const i = zombies.indexOf(z);
    if (i === -1) return;
    zombies.splice(i, 1);
    waveKills++;
    if (killer) {
        killer.kills++; killer.combo++; killer.comboT = 120;
        const mult = Math.min(3, 1 + killer.combo * .1);
        killer.score += Math.round(z.maxHp * mult);
        const coinMul = activeEvent && activeEvent.coinMul ? activeEvent.coinMul : 1;
        const cval = Math.max(1, Math.round((z.boss ? 30 : 3 + z.maxHp / 12) * mult * coinMul));
        const n = Math.min(8, cval);
        for (let k = 0; k < n; k++)
            pickups.push({ x: z.x + (Math.random()-.5)*20, y: z.y + (Math.random()-.5)*20,
                type: 'coin', val: Math.ceil(cval/n), life: 700,
                vx: (Math.random()-.5)*3, vy: (Math.random()-.5)*3 });
        const r = Math.random();
        if (r < .12) pickups.push({ x: z.x, y: z.y, type: 'med', life: 600 });
        else if (r < .18) pickups.push({ x: z.x, y: z.y, type: 'rapid', life: 600 });
        else if (r < .21) pickups.push({ x: z.x, y: z.y, type: 'shield', life: 600 });
        else if (r < .24 && killer.grenades < 5) pickups.push({ x: z.x, y: z.y, type: 'gren', life: 600 });
    }
    fx({ t: 'kill', x: z.x, y: z.y, type: z.type, boss: !!z.boss });
    if (z.exploder) explode(z.x, z.y, 65, 30, true);
    if (z.boss) {
        pickups.push({ x: z.x, y: z.y, type: 'med2', life: 600 });
        pickups.push({ x: z.x + 30, y: z.y, type: 'shield', life: 600 });
    }
}

// ================= ВЗРЫВЫ =================
function explode(x, y, radius, dmg, hurtP) {
    fx({ t: 'boom', x, y, r: radius });
    for (let j = zombies.length - 1; j >= 0; j--) {
        const z = zombies[j], d = Math.hypot(z.x - x, z.y - y);
        if (d < radius) hurtZombie(z, dmg * (1 - d / radius * .6), Math.atan2(z.y - y, z.x - x), null);
    }
    for (let j = obstacles.length - 1; j >= 0; j--) {
        const o = obstacles[j];
        if (Math.hypot(o.x - x, o.y - y) < radius + o.r) { o.hp -= dmg; if (o.hp <= 0) breakObstacle(j); }
    }
    if (hurtP) for (const p of players.values())
        if (!p.dead && Math.hypot(p.x - x, p.y - y) < radius + p.r) hurtPlayer(p, dmg * .7);
}
function breakObstacle(idx) {
    const o = obstacles[idx];
    if (o.kind === 'barrel') { obstacles.splice(idx, 1); explode(o.x, o.y, 90, 55, true); }
    else {
        obstacles.splice(idx, 1);
        if (Math.random() < .35) pickups.push({ x: o.x, y: o.y, type: Math.random() < .5 ? 'med' : 'coin', val: 10, life: 700 });
    }
}

// ================= МАГАЗИН / ВОЛНЫ =================
function shopCost(i) { return Math.floor(SHOP[i].base * Math.pow(1.35, shopBought[i])); }
function buy(i, p) {
    if (gameState !== 'shop' || !SHOP[i]) return;
    const cost = shopCost(i);
    if (p.coins < cost || shopBought[i] >= SHOP[i].max) return;
    p.coins -= cost; shopBought[i]++; SHOP[i].apply(p);
}
function startNextWave() {
    if (gameState === 'menu') { wave = 1; waveQuota = 8; gameState = 'play'; emitBanner('ВОЛНА 1'); return; }
    if (gameState !== 'shop') return;
    wave++; waveKills = 0;
    waveQuota = 8 + wave * 4;
    spawnInterval = Math.max(15, 90 - wave * 4);
    gameState = 'play';
    if (wave % 5 === 0) { spawnZombie('boss'); emitBanner('БОСС!'); }
    else emitBanner('ВОЛНА ' + wave);
}

// ================= ПОДКЛЮЧЕНИЯ =================
io.on('connection', (socket) => {
    const p = newPlayer(socket.id);
    players.set(socket.id, p);
    socket.emit('init', { id: socket.id, mapW: MAP_W, mapH: MAP_H });

    socket.on('input', (k) => { if (k) p.keys = k; });
    socket.on('aim', (a) => { if (typeof a === 'number' && isFinite(a)) p.aimA = a; });
    socket.on('start', startNextWave);
    socket.on('buy', (i) => buy(i, p));
    socket.on('dash', () => {
        if (p.dead || gameState !== 'play' || p.dashCd > 0) return;
        p.dashTime = 8; p.dashCd = p.dashCdMax;
        p.invuln = Math.max(p.invuln, 16);
    });
    socket.on('gren', () => {
        if (p.dead || gameState !== 'play' || p.grenades <= 0 || p.grenCd > 0) return;
        p.grenades--; p.grenCd = 40;
        grenades.push({ x: p.x, y: p.y, vx: Math.cos(p.aimA) * 9, vy: Math.sin(p.aimA) * 9, fuse: 55 });
    });
    socket.on('shoot', () => {
        if (p.dead || gameState !== 'play' || p.shootCd > 0) return;
        const w = WEAPONS[p.cur];
        p.shootCd = Math.max(1, w.cd * p.rateMul * (p.rapid > 0 ? .45 : 1));
        const a = p.aimA;
        for (let i = 0; i < w.pellets; i++) {
            const ang = a + (Math.random() - .5) * w.spread * 2;
            bullets.push({ owner: p.id,
                x: p.x + Math.cos(a) * 25, y: p.y + Math.sin(a) * 25,
                vx: Math.cos(ang) * w.speed, vy: Math.sin(ang) * w.speed,
                life: 70, dmg: w.dmg * p.dmgMul, pierce: w.pierce || 0 });
        }
        fx({ t: 'shot', id: p.id, x: p.x, y: p.y, a });
    });
    socket.on('disconnect', () => players.delete(socket.id));
});

// ================= ТИК МИРА (60 Гц) =================
setInterval(() => {
    tickCount++;
    if (gameState !== 'play') return;

    // --- события ---
    if (activeEvent) {
        activeEvent.t--;
        if (activeEvent.t <= 0) {
            emitBanner('СОБЫТИЕ ЗАВЕРШЕНО');
            activeEvent = null;
            eventTimer = 2400 + Math.floor(Math.random() * 1800);
        }
    } else {
        eventTimer--;
        if (eventTimer <= 0) {
            activeEvent = { ...EVENTS[Math.floor(Math.random() * EVENTS.length)], t: 0 };
            activeEvent.t = activeEvent.dur;
            emitBanner('СОБЫТИЕ: ' + activeEvent.name);
        }
    }
    const spawnMul = activeEvent && activeEvent.spawnMul ? activeEvent.spawnMul : 1;
    const zSpeedMul = activeEvent && activeEvent.zSpeedMul ? activeEvent.zSpeedMul : 1;

    // --- игроки ---
    for (const p of players.values()) {
        if (p.dead) { p.deathT--; if (p.deathT <= 0) { p.dead = false; p.hp = p.maxHp; p.x = MAP_W/2; p.y = MAP_H/2; } continue; }
        let dx = 0, dy = 0;
        if (p.keys.w) dy -= 1;
        if (p.keys.s) dy += 1;
        if (p.keys.a) dx -= 1;
        if (p.keys.d) dx += 1;
        const len = Math.hypot(dx, dy);
        if (len > 0) {
            const sp = p.speed * (p.dashTime > 0 ? 3.4 : 1);
            p.x += dx / len * sp;
            p.y += dy / len * sp;
        }
        p.x = Math.max(p.r, Math.min(MAP_W - p.r, p.x));
        p.y = Math.max(p.r, Math.min(MAP_H - p.r, p.y));
        if (p.dashTime > 0) p.dashTime--;
        if (p.dashCd > 0) p.dashCd--;
        if (p.invuln > 0) p.invuln--;
        if (p.shield > 0) p.shield--;
        if (p.shootCd > 0) p.shootCd--;
        if (p.grenCd > 0) p.grenCd--;
        if (p.rapid > 0) p.rapid--;
        if (p.regen > 0) p.hp = Math.min(p.maxHp, p.hp + p.regen / 60);
        if (p.comboT > 0) { p.comboT--; if (p.comboT <= 0) p.combo = 0; }
    }

    // --- спавн (с учётом события «орда») ---
    spawnTimer++;
    const effInterval = Math.max(5, Math.round(spawnInterval / spawnMul));
    if (spawnTimer >= effInterval && zombies.length < 90) {
        spawnTimer = 0;
        for (let i = 0; i < spawnMul; i++) {
            spawnZombie();
            if (wave > 3 && Math.random() < .35) spawnZombie();
        }
    }

    // --- зомби ---
    for (const z of zombies) {
        let best = null, bd = 1e9;
        for (const p of players.values()) {
            if (p.dead) continue;
            const d = dist(z, p);
            if (d < bd) { bd = d; best = p; }
        }
        if (!best) continue;
        const a = Math.atan2(best.y - z.y, best.x - z.x);
        z.angle = a; z.wob += .15;
        if (z.flash > 0) z.flash--;
        let mx = Math.cos(a), my = Math.sin(a);
        if (z.type === 'runner') {
            mx += Math.cos(a + Math.PI/2) * Math.sin(z.wob) * .5;
            my += Math.sin(a + Math.PI/2) * Math.sin(z.wob) * .5;
        }
        if (z.spitter) {
            if (bd < 170) { mx *= -1; my *= -1; }
            z.shootCd--;
            if (z.shootCd <= 0 && bd < 320) {
                z.shootCd = 90;
                spits.push({ x: z.x, y: z.y, vx: Math.cos(a) * 5, vy: Math.sin(a) * 5, life: 40, dmg: 12 });
            }
        }
        if (z.boss) {
            if (z.charging > 0) {
                z.charging--;
                z.x += Math.cos(z.angle) * 7; z.y += Math.sin(z.angle) * 7;
                if (dist(z, best) < z.r + best.r) hurtPlayer(best, 25);
                if (z.charging <= 0) z.chargeCd = 150;
                continue;
            } else {
                z.chargeCd--;
                if (z.chargeCd <= 0) z.charging = 30;
            }
            if (!z.spawned && z.hp < z.maxHp * .5) {
                z.spawned = true;
                for (let k = 0; k < 4; k++) spawnZombie('runner');
            }
        }
        const zm = z.boss ? 1 : zSpeedMul;
        z.x += mx * z.speed * zm; z.y += my * z.speed * zm;
        for (const o of obstacles) {
            const d = dist(z, o), min = z.r + o.r;
            if (d > 0 && d < min) { z.x += (z.x - o.x) / d * (min - d); z.y += (z.y - o.y) / d * (min - d); }
        }
        if (!z.boss && dist(z, best) < z.r + best.r) {
            hurtPlayer(best, z.exploder ? 30 : 6 + wave * .4);
            if (z.exploder) killZombie(z, null);
        }
    }
    for (let i = 0; i < zombies.length; i++)
        for (let j = i + 1; j < zombies.length; j++) {
            const za = zombies[i], zb = zombies[j];
            const d = dist(za, zb), min = za.r + zb.r;
            if (d > 0 && d < min) {
                const push = (min - d) / 2, nx = (zb.x - za.x) / d, ny = (zb.y - za.y) / d;
                za.x -= nx * push; za.y -= ny * push; zb.x += nx * push; zb.y += ny * push;
            }
        }

    // --- пули (каждый тик!) ---
    for (let i = bullets.length - 1; i >= 0; i--) {
        const b = bullets[i];
        b.x += b.vx; b.y += b.vy; b.life--;
        if (b.life <= 0 || b.x < -20 || b.x > MAP_W + 20 || b.y < -20 || b.y > MAP_H + 20) { bullets.splice(i, 1); continue; }
        let hit = false;
        for (let k = obstacles.length - 1; k >= 0; k--) {
            const o = obstacles[k];
            if (Math.hypot(o.x - b.x, o.y - b.y) < o.r + 4) {
                o.hp -= b.dmg; hit = true;
                if (o.hp <= 0) breakObstacle(k);
                break;
            }
        }
        if (hit) { bullets.splice(i, 1); continue; }
        for (let j = zombies.length - 1; j >= 0; j--) {
            const z = zombies[j];
            if (Math.hypot(z.x - b.x, z.y - b.y) < z.r + 4) {
                hurtZombie(z, b.dmg, Math.atan2(b.vy, b.vx), players.get(b.owner) || null);
                if (b.pierce > 0) b.pierce--; else bullets.splice(i, 1);
                break;
            }
        }
    }

    // --- гранаты, плевки ---
    for (let i = grenades.length - 1; i >= 0; i--) {
        const g = grenades[i];
        g.x += g.vx; g.y += g.vy;
        g.vx *= .93; g.vy *= .93;
        g.fuse--;
        if (g.fuse <= 0) { grenades.splice(i, 1); explode(g.x, g.y, 90, 70, true); }
    }
    for (let i = spits.length - 1; i >= 0; i--) {
        const s = spits[i];
        s.x += s.vx; s.y += s.vy; s.life--;
        if (s.life <= 0) { spits.splice(i, 1); continue; }
        for (const p of players.values()) {
            if (!p.dead && Math.hypot(p.x - s.x, p.y - s.y) < p.r + 5) { spits.splice(i, 1); hurtPlayer(p, s.dmg); break; }
        }
    }

    // --- лут ---
    for (let i = pickups.length - 1; i >= 0; i--) {
        const pk = pickups[i];
        pk.life--;
        if (pk.vx || pk.vy) { pk.x += pk.vx; pk.y += pk.vy; pk.vx *= .9; pk.vy *= .9; }
        if (pk.life <= 0) { pickups.splice(i, 1); continue; }
        for (const p of players.values()) {
            if (p.dead) continue;
            const d = Math.hypot(p.x - pk.x, p.y - pk.y);
            if (pk.type === 'coin' && d < 80) {
                const a = Math.atan2(p.y - pk.y, p.x - pk.x);
                pk.x += Math.cos(a) * 7; pk.y += Math.sin(a) * 7;
            }
            if (d < p.r + 16) {
                if (pk.type === 'med')   p.hp = Math.min(p.maxHp, p.hp + 25);
                if (pk.type === 'med2')  p.hp = Math.min(p.maxHp, p.hp + 60);
                if (pk.type === 'rapid') p.rapid = 480;
                if (pk.type === 'shield')p.shield = 300;
                if (pk.type === 'gren')  p.grenades += 1;
                if (pk.type === 'coin')  p.coins += pk.val;
                fx({ t: 'pick', id: p.id, x: pk.x, y: pk.y, type: pk.type });
                pickups.splice(i, 1);
                break;
            }
        }
    }

    // --- волна ---
    if (gameState === 'play' && waveKills >= waveQuota) {
        gameState = 'shop';
        activeEvent = null;
        emitBanner('ВОЛНА ' + wave + ' ЗАВЕРШЕНА');
    }

    // --- ПУЛИ: рассылка каждый тик (60 Гц) ---
    io.emit('bullets', bullets.map(b => ({ x: b.x, y: b.y, vx: b.vx, vy: b.vy })));

    // --- полный снимок каждые 2 тика ---
    if (tickCount % STATE_EVERY === 0) {
        const top = [...players.values()]
            .sort((a, b) => b.score - a.score).slice(0, 5)
            .map(p => ({ n: p.name, s: p.score, k: p.kills }));
        io.emit('state', {
            state: gameState, wave, waveKills, waveQuota, shopBought, top,
            ev: activeEvent ? { n: activeEvent.name, fog: !!activeEvent.fog, t: Math.ceil(activeEvent.t / 60) } : null,
            players: [...players.values()].map(p => ({
                id: p.id, name: p.name, x: Math.round(p.x * 10) / 10, y: Math.round(p.y * 10) / 10,
                hp: Math.round(p.hp), maxHp: p.maxHp, speed: p.speed, aimA: p.aimA,
                coins: p.coins, kills: p.kills, score: p.score, combo: p.combo,
                cur: p.cur, unlocked: p.unlocked, shield: p.shield, rapid: p.rapid,
                grenades: p.grenades, dashCd: Math.max(0, p.dashCd), dashCdMax: p.dashCdMax,
                dead: p.dead, rateMul: p.rateMul,
            })),
            zombies: zombies.map(z => ({ id: z.id, type: z.type, x: z.x, y: z.y,
                r: z.r, hp: z.hp, maxHp: z.maxHp, angle: +z.angle.toFixed(2),
                f: z.flash > 0, ch: z.boss ? z.charging > 0 : false, sc: z.spitter ? z.shootCd : 0 })),
            spits: spits.map(s => ({ x: s.x, y: s.y })),
            grenades: grenades.map(g => ({ x: g.x, y: g.y })),
            pickups: pickups.map(pk => ({ x: pk.x, y: pk.y, type: pk.type, val: pk.val || 0, life: pk.life })),
            obstacles: obstacles.map(o => ({ x: o.x, y: o.y, r: o.r, kind: o.kind, hp: o.hp, maxHp: o.maxHp })),
        });
    }
}, TICK);

server.listen(PORT, () => console.log('Сервер запущен на порту ' + PORT));
