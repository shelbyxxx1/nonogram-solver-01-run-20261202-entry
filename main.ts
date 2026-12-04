import { readFileSync as rf, writeFileSync as wf, mkdirSync as mk, readdirSync as rd } from 'node:fs';
import { join as J } from 'node:path';
const I = process.env.MAKEFUN_INPUT_DIR || '/input', O = process.env.MAKEFUN_OUTPUT_DIR || '/output';
const p = new Int32Array(81), q = new Int32Array(81);
const F = new Uint8Array(41 * 81), G = new Uint8Array(41 * 81);
const D = new Int32Array(82), L = new Int8Array(80);
function a(c, b) {
  const n = c.length, k = b.length, w = n + 1;
  for (let i = 0; i < n; i++) { p[i + 1] = p[i] + (c[i] === 1); q[i + 1] = q[i] + (c[i] === 2); }
  for (let i = 0; i <= n; i++) { F[i] = p[i] === 0; G[k * w + i] = p[n] - p[i] === 0; }
  for (let j = 1; j <= k; j++) {
    const z = b[j - 1], r = j * w, u = r - w;
    for (let i = 0; i <= n; i++) {
      let v = 0;
      if (i > 0 && F[r + i - 1] && c[i - 1] !== 1) v = 1;
      if (i >= z && q[i] - q[i - z] === 0) {
        if (j === 1) { if (F[i - z]) v = 1; }
        else if (i - z >= 1 && c[i - z - 1] !== 1 && F[u + i - z - 1]) v = 1;
      }
      F[r + i] = v;
    }
  }
  for (let j = k - 1; j >= 0; j--) {
    const z = b[j], r = j * w, d = r + w;
    for (let i = n; i >= 0; i--) {
      let v = 0;
      if (i < n && G[r + i + 1] && c[i] !== 1) v = 1;
      if (i + z <= n && q[i + z] - q[i] === 0) {
        if (j === k - 1) { if (G[k * w + i + z]) v = 1; }
        else if (i + z < n && c[i + z] !== 1 && G[d + i + z + 1]) v = 1;
      }
      G[r + i] = v;
    }
  }
  if (!F[k * w + n]) return null;
  for (let i = 0; i <= n; i++) D[i] = 0;
  for (let j = 0; j < k; j++) {
    const z = b[j];
    for (let s = 0; s + z <= n; s++) {
      if (q[s + z] - q[s]) continue;
      const e = j === 0 ? F[s] : (s >= 1 && c[s - 1] !== 1 && F[j * w + s - 1]);
      if (!e) continue;
      const t = j === k - 1 ? G[k * w + s + z] : (s + z < n && c[s + z] !== 1 && G[(j + 1) * w + s + z + 1]);
      if (!t) continue;
      D[s]++; D[s + z]--;
    }
  }
  let h = false, run = 0;
  for (let i = 0; i < n; i++) {
    run += D[i];
    if (c[i]) continue;
    let e = false;
    for (let j = 0; j <= k; j++) if (F[j * w + i] && G[j * w + i + 1]) { e = true; break; }
    if (!e && !run) return null;
    if (!e) { c[i] = 1; h = true; }
    else if (!run) { c[i] = 2; h = true; }
  }
  return h;
}
function b(g, W, H, R, C, seed, ch) {
  const inq = new Uint8Array(H + W), qq = [];
  const push = id => { if (!inq[id]) { qq.push(id); inq[id] = 1; } };
  if (seed >= 0) { push((seed / W) | 0); push(H + (seed % W)); }
  else for (let i = 0; i < H + W; i++) push(i);
  while (qq.length) {
    const id = qq.pop(); inq[id] = 0;
    const row = id < H, len = row ? W : H, cl = row ? R[id] : C[id - H];
    for (let t = 0; t < len; t++) L[t] = row ? g[id * W + t] : g[t * W + id - H];
    if (a(L.subarray(0, len), cl) === null) return false;
    for (let t = 0; t < len; t++) {
      const x = row ? id * W + t : t * W + id - H;
      if (L[t] !== g[x]) { g[x] = L[t]; if (ch) ch.push(x); push(row ? H + t : t); }
    }
  }
  return true;
}
let w = 0, wc = 30000, V = 0;
function c(g, W, H, R, C) {
  const inq = new Uint8Array(W * H), qq = [];
  const push = x => { if (!inq[x] && !g[x]) { qq.push(x); inq[x] = 1; } };
  const fo = new Int32Array(H + W);
  for (let id = 0; id < H + W; id++) {
    const row = id < H, len = row ? W : H, cl = row ? R[id] : C[id - H];
    let nd = 0, un = 0;
    for (const z of cl) nd += z;
    for (let t = 0; t < len; t++) {
      const v = row ? g[id * W + t] : g[t * W + id - H];
      if (v === 1) nd--; else if (!v) un++;
    }
    fo[id] = un - nd;
  }
  const cs = [];
  for (let i = 0; i < W * H; i++) if (!g[i]) cs.push(i);
  const dir = V & 2 ? -1 : 1;
  cs.sort((x, y) => dir * (Math.min(fo[(x / W) | 0], fo[H + (x % W)]) - Math.min(fo[(y / W) | 0], fo[H + (y % W)])));
  for (let i = cs.length - 1; i >= 0; i--) push(cs[i]);
  const ch = [], pc = [];
  let be = null, sp = 0;
  while (qq.length) {
    const x = qq.pop(); inq[x] = 0;
    if (g[x]) continue;
    let bad = 0; const gn = [0, 0, 0];
    for (const v of [1, 2]) {
      if (++w > wc || ++sp > 3000) return be;
      const g2 = Int8Array.from(g); g2[x] = v;
      pc.length = 0;
      if (!b(g2, W, H, R, C, x, pc)) { bad = v; break; }
      gn[v] = pc.length;
    }
    if (bad) {
      g[x] = 3 - bad;
      ch.length = 0;
      if (!b(g, W, H, R, C, x, ch)) return 'contra';
      const ln = new Set();
      ln.add((x / W) | 0); ln.add(H + (x % W));
      for (const ci of ch) { ln.add((ci / W) | 0); ln.add(H + (ci % W)); }
      for (const id of ln) {
        const row = id < H, len = row ? W : H;
        for (let t = 0; t < len; t++) push(row ? id * W + t : t * W + id - H);
      }
    } else {
      const im = gn[1] + gn[2];
      if (!be || im > be.im) be = { x, val: gn[1] >= gn[2] ? 1 : 2, im };
    }
  }
  return be;
}
function d(g, W, H, R, C, seed) {
  if (!b(g, W, H, R, C, seed)) return null;
  const pf = c(g, W, H, R, C);
  if (pf === 'contra') return null;
  let bi = -1, bv = 1;
  if (pf && !g[pf.x]) { bi = pf.x; bv = pf.val; }
  else {
    let bs = -1, bf = Infinity, bt = -1, line = -1;
    for (let id = 0; id < H + W; id++) {
      const row = id < H, len = row ? W : H, cl = row ? R[id] : C[id - H];
      let nd = 0, st = 0, un = 0, ft = -1;
      for (const z of cl) nd += z;
      for (let t = 0; t < len; t++) {
        const v = row ? g[id * W + t] : g[t * W + id - H];
        if (v === 1) { st++; nd--; }
        else if (v === 2) st++;
        else { un++; if (ft < 0) ft = t; }
      }
      if (!un) continue;
      const fr = un - nd;
      if (st > bs || (st === bs && fr < bf)) { bs = st; bf = fr; line = id; bt = ft; }
    }
    if (line < 0) return g;
    bi = line < H ? line * W + bt : bt * W + line - H;
  }
  if (w > wc) return null;
  const f1 = V & 1 ? 3 - bv : bv;
  for (const v of [f1, 3 - f1]) {
    w++;
    const g2 = Int8Array.from(g); g2[bi] = v;
    const s = d(g2, W, H, R, C, bi);
    if (s) return s;
    if (w > wc) return null;
  }
  return null;
}
for (const id of rd(I).filter(x => /^i\d+$/.test(x)).sort()) {
  const ls = rf(J(I, id, 'puzzle.txt'), 'utf8').split('\n').map(s => s.trim());
  const [W, H] = ls[0].split(/\s+/).map(Number);
  const pz = t => t.split(/\s+/).map(Number).filter(x => x > 0);
  const R = [], C = [];
  for (let r = 0; r < H; r++) R.push(pz(ls[1 + r]));
  for (let x = 0; x < W; x++) C.push(pz(ls[1 + H + x]));
  const part = new Int8Array(W * H);
  b(part, W, H, R, C, -1);
  let sol = null;
  const mv = W * H > 2500 ? 2 : 3;
  wc = W * H > 2500 ? 15000 : 20000;
  for (V = 0; V < mv && !sol; V++) {
    w = 0;
    sol = d(new Int8Array(W * H), W, H, R, C, -1);
  }
  const g = sol || part;
  let out = '';
  for (let r = 0; r < H; r++) {
    for (let x = 0; x < W; x++) out += g[r * W + x] === 1 ? '#' : '.';
    out += '\n';
  }
  mk(J(O, id), { recursive: true });
  wf(J(O, id, 'solution.txt'), out);
}
