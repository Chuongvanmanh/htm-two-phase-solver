// Rubik's cube solver: Kociemba two-phase over 6 views (3 axes x inverse) and pre-moves, with a full
// lower bound (exact phase-1 distance on all three axes, 140M-entry table, plus a corner pattern
// database) pruning every phase-1 node. Work is budgeted by node counts, so two runs write the same bytes.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const IN = process.env.MAKEFUN_INPUT_DIR ?? '/input', OUT = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
const BUDGET = 40e6, PRE2 = true; // nodes for the whole set; two pre-moves

type Cube = { cp: number[]; co: number[]; ep: number[]; eo: number[] };
const id = (): Cube => ({ cp: [0, 1, 2, 3, 4, 5, 6, 7], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], eo: Array(12).fill(0) });
const mk = (cp: number[], co: number[], ep: number[], eo: number[]): Cube => ({ cp, co, ep, eo });
function mul(a: Cube, b: Cube): Cube {
  const r = id();
  for (let i = 0; i < 8; i++) {
    const j = b.cp[i], x = a.co[j], y = b.co[i];
    r.cp[i] = a.cp[j];
    r.co[i] = x < 3 ? (y < 3 ? (x + y) % 3 : x + y >= 6 ? x + y - 3 : x + y) : y < 3 ? (x - y < 3 ? x - y + 3 : x - y) : x - y < 0 ? x - y + 3 : x - y;
  }
  for (let i = 0; i < 12; i++) { const j = b.ep[i]; r.ep[i] = a.ep[j]; r.eo[i] = (a.eo[j] + b.eo[i]) & 1; }
  return r;
}
function inv(a: Cube): Cube {
  const r = id();
  for (let i = 0; i < 12; i++) r.ep[a.ep[i]] = i;
  for (let i = 0; i < 12; i++) r.eo[i] = a.eo[r.ep[i]];
  for (let i = 0; i < 8; i++) r.cp[a.cp[i]] = i;
  for (let i = 0; i < 8; i++) { const o = a.co[r.cp[i]]; r.co[i] = o >= 3 ? o : (3 - o) % 3; }
  return r;
}
const Z8 = [0, 0, 0, 0, 0, 0, 0, 0], Z12 = Array(12).fill(0);
const FACEMOVE = [
  mk([3, 0, 1, 2, 4, 5, 6, 7], Z8, [3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11], Z12),
  mk([4, 1, 2, 0, 7, 5, 6, 3], [2, 0, 0, 1, 1, 0, 0, 2], [8, 1, 2, 3, 11, 5, 6, 7, 4, 9, 10, 0], Z12),
  mk([1, 5, 2, 3, 0, 4, 6, 7], [1, 2, 0, 0, 2, 1, 0, 0], [0, 9, 2, 3, 4, 8, 6, 7, 1, 5, 10, 11], [0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0]),
  mk([0, 1, 2, 3, 5, 6, 7, 4], Z8, [0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11], Z12),
  mk([0, 2, 6, 3, 4, 1, 5, 7], [0, 1, 2, 0, 0, 2, 1, 0], [0, 1, 10, 3, 4, 5, 9, 7, 8, 2, 6, 11], Z12),
  mk([0, 1, 3, 7, 4, 5, 2, 6], [0, 0, 1, 2, 0, 0, 2, 1], [0, 1, 2, 11, 4, 5, 6, 10, 8, 9, 3, 7], [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1]),
];
const MV: Cube[] = [];
for (let f = 0; f < 6; f++) { let c = id(); for (let p = 0; p < 3; p++) MV.push(c = mul(c, FACEMOVE[f])); }
const FACE = MV.map((_, m) => (m / 3) | 0);
const same = (a: Cube, b: Cube) => a.cp.every((x, i) => x === b.cp[i] && a.co[i] === b.co[i]) && a.ep.every((x, i) => x === b.ep[i] && a.eo[i] === b.eo[i]);
const moveOf = (c: Cube) => MV.findIndex((m) => same(m, c));

// the 48 symmetries (only the 16 that keep the UD axis and the two URF rotations are used)
const SY: Cube[] = [];
{
  const urf = mk([0, 4, 5, 1, 3, 7, 6, 2], [1, 2, 1, 2, 2, 1, 2, 1], [1, 8, 5, 9, 3, 11, 7, 10, 0, 4, 6, 2], [1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 1, 1]);
  const f2 = mk([5, 4, 7, 6, 1, 0, 3, 2], Z8, [6, 5, 4, 7, 2, 1, 0, 3, 9, 8, 11, 10], Z12);
  const u4 = mk([3, 0, 1, 2, 7, 4, 5, 6], Z8, [3, 0, 1, 2, 7, 4, 5, 6, 11, 8, 9, 10], [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1]);
  const lr = mk([1, 0, 3, 2, 5, 4, 7, 6], [3, 3, 3, 3, 3, 3, 3, 3], [2, 1, 0, 3, 6, 5, 4, 7, 9, 8, 11, 10], Z12);
  let c = id();
  for (let a = 0; a < 3; a++) { for (let b = 0; b < 2; b++) { for (let u = 0; u < 4; u++) { for (let l = 0; l < 2; l++) { SY.push(c); c = mul(c, lr); } c = mul(c, u4); } c = mul(c, f2); } c = mul(c, urf); }
}
const SINV = SY.map((s) => SY.findIndex((t) => same(mul(s, t), id())));

// coordinates
const twist = (c: Cube) => { let r = 0; for (let i = 0; i < 7; i++) r = r * 3 + c.co[i]; return r; };
const flip = (c: Cube) => { let r = 0; for (let i = 0; i < 11; i++) r = r * 2 + c.eo[i]; return r; };
const choose = (n: number, k: number) => { let v = 1; for (let i = 0; i < k; i++) v = (v * (n - i)) / (i + 1); return k > n ? 0 : Math.round(v); };
function sliceSorted(c: Cube) { // positions of FR,FL,BL,BR (x24) and their order
  let a = 0, x = 0; const e = [0, 0, 0, 0];
  for (let j = 11; j >= 0; j--) if (c.ep[j] >= 8) { a += choose(11 - j, x + 1); e[3 - x] = c.ep[j]; x++; }
  let b = 0;
  for (let j = 3; j > 0; j--) { let k = 0; while (e[j] !== j + 8) { e.splice(j, 0, e.shift()!); k++; } b = (j + 1) * b + k; }
  return 24 * a + b;
}
const rank = (p: ArrayLike<number>, n: number) => { let r = 0; for (let i = 0; i < n; i++) { let s = 0; for (let j = i + 1; j < n; j++) if (p[j] < p[i]) s++; r = r * (n - i) + s; } return r; };
const cperm = (c: Cube) => rank(c.cp, 8), udperm = (c: Cube) => rank(c.ep, 8);

// move tables, each built by a breadth-first walk from the solved cube
const ALL = [...Array(18).keys()], P2 = [0, 1, 2, 9, 10, 11, 4, 13, 7, 16];
function table(n: number, get: (c: Cube) => number, moves: number[]) {
  const T = new Int32Array(n * 18), rep: Cube[] = [], q = [get(id())];
  rep[q[0]] = id();
  for (let h = 0; h < q.length; h++) for (const m of moves) {
    const d = mul(rep[q[h]], MV[m]), y = get(d);
    T[q[h] * 18 + m] = y;
    if (!rep[y]) { rep[y] = d; q.push(y); }
  }
  return { T, rep };
}
const TWm = table(2187, twist, ALL), FLm = table(2048, flip, ALL), SSm = table(11880, sliceSorted, ALL), CPm = table(40320, cperm, ALL);
const TW = TWm.T, FL = FLm.T, SS = SSm.T, CPM = CPm.T, UDM = table(40320, udperm, P2).T;
const conj = (c: Cube, s: number) => mul(mul(SY[SINV[s]], c), SY[s]); // S^-1 c S
const TC = new Uint16Array(2187 * 16);
for (let t = 0; t < 2187; t++) for (let s = 0; s < 16; s++) TC[t * 16 + s] = twist(conj(TWm.rep[t], s));

// symmetry classes: flip x UD-slice (64430) and corner permutation (2768)
const fsCls = new Uint16Array(1013760).fill(65535), fsSym = new Uint8Array(1013760), fsRep = new Uint32Array(64430), fsSS = new Uint16Array(64430);
{
  const sliceRep: Cube[] = [];
  for (let x = 0; x < 11880; x++) sliceRep[(x / 24) | 0] ??= SSm.rep[x];
  let n = 0;
  for (let sl = 0; sl < 495; sl++) for (let f = 0; f < 2048; f++) {
    const i = sl * 2048 + f;
    if (fsCls[i] !== 65535) continue;
    const c = mk(Z8, Z8, sliceRep[sl].ep, FLm.rep[f].eo);
    fsRep[n] = i;
    for (let s = 0; s < 16; s++) {
      const d = conj(c, SINV[s]), j = ((sliceSorted(d) / 24) | 0) * 2048 + flip(d);
      if (j === i) fsSS[n] |= 1 << s;
      if (fsCls[j] === 65535) { fsCls[j] = n; fsSym[j] = s; }
    }
    n++;
  }
}
const cCls = new Uint16Array(40320).fill(65535), cSym = new Uint8Array(40320), cRep = new Uint16Array(2768), cSS = new Uint16Array(2768);
for (let p = 0, n = 0; p < 40320; p++) {
  if (cCls[p] !== 65535) continue;
  cRep[n] = p;
  for (let s = 0; s < 16; s++) {
    const q = cperm(conj(CPm.rep[p], SINV[s]));
    if (q === p) cSS[n] |= 1 << s;
    if (cCls[q] === 65535) { cCls[q] = n; cSym[q] = s; }
  }
  n++;
}

// phase-1 distance (flip, slice, twist) mod 3, two bits an entry, 64430 x 2187 entries; exact to 9,
// the rest (true 10 to 12) kept as 10, still a lower bound
const NP1 = 64430 * 2187, P1 = new Uint32Array(Math.ceil(NP1 / 16)).fill(-1);
const get = (i: number) => (P1[i >>> 4] >>> ((i & 15) << 1)) & 3;
const put = (i: number, v: number) => { P1[i >>> 4] ^= (3 ^ v) << ((i & 15) << 1); };
{
  put(fsCls[0] * 2187, 0);
  const nc = new Int32Array(18), ns = new Int32Array(18);
  for (let depth = 0; depth < 9; depth++) {
    const d3 = depth % 3, n3 = (depth + 1) % 3;
    for (let c = 0, i = 0; c < 64430; c++) {
      const f0 = fsRep[c] & 2047, s0 = (fsRep[c] >>> 11) * 24;
      for (let m = 0; m < 18; m++) { const j = (((SS[s0 * 18 + m] / 24) | 0) << 11) | FL[f0 * 18 + m]; nc[m] = fsCls[j] * 2187; ns[m] = fsSym[j]; }
      for (let t = 0; t < 2187; t++, i++) {
        const w = P1[i >>> 4];
        if ((i & 15) === 0 && t < 2171 && w === -1 >>> 0) { t += 15; i += 15; continue; }
        if (((w >>> ((i & 15) << 1)) & 3) !== d3) continue;
        for (let m = 0; m < 18; m++) {
          const t2 = TC[TW[t * 18 + m] * 16 + ns[m]], j = nc[m] + t2;
          if (get(j) !== 3) continue;
          put(j, n3);
          for (let k = 1, sy = fsSS[nc[m] / 2187] >> 1; sy; k++, sy >>= 1) if (sy & 1) {
            const j2 = nc[m] + TC[t2 * 16 + k];
            if (get(j2) === 3) put(j2, n3);
          }
        }
      }
    }
  }
  for (let i = 0; i < P1.length; i++) { const w = P1[i]; P1[i] = w ^ ((w & (w >>> 1) & 0x55555555) << 1); }
}
// corner pattern database (permutation class x twist), exact distances
const NCP = 2768 * 2187, CPD = new Uint8Array(NCP).fill(255);
{
  CPD[cCls[0] * 2187] = 0;
  const nc = new Int32Array(18), ns = new Int32Array(18);
  for (let d = 0, n = 1, done = 1; n; d++) {
    const back = n > (NCP - done) / 4;
    n = 0;
    for (let c = 0, i = 0; c < 2768; c++) {
      const p = cRep[c];
      for (let m = 0; m < 18; m++) { const p1 = CPM[p * 18 + m]; nc[m] = cCls[p1]; ns[m] = cSym[p1]; }
      for (let t = 0; t < 2187; t++, i++) {
        if (CPD[i] !== (back ? 255 : d)) continue;
        for (let m = 0; m < 18; m++) {
          const t2 = TC[TW[t * 18 + m] * 16 + ns[m]];
          if (back) { if (CPD[nc[m] * 2187 + t2] === d) { CPD[i] = d + 1; n++; break; } continue; }
          for (let k = 0, sy = cSS[nc[m]]; sy; k++, sy >>= 1) if (sy & 1) {
            const j = nc[m] * 2187 + TC[t2 * 16 + k];
            if (CPD[j] === 255) { CPD[j] = d + 1; n++; }
          }
        }
      }
    }
    done += n;
  }
}
// phase-2 tables: corner permutation x slice order, U/D edge permutation x slice order
const P2C = new Uint8Array(40320 * 24).fill(255), P2E = new Uint8Array(40320 * 24).fill(255);
for (const [P, M] of [[P2C, CPM], [P2E, UDM]] as const) {
  P[0] = 0;
  for (let fr = [0], d = 0; fr.length; d++) {
    const nf: number[] = [];
    for (const i of fr) for (const m of P2) { const j = M[((i / 24) | 0) * 18 + m] * 24 + SS[(i % 24) * 18 + m]; if (P[j] === 255) { P[j] = d + 1; nf.push(j); } }
    fr = nf;
  }
}

// three views of the cube: c, and c conjugated by the URF rotation and its square
const AX = [0, 16, 32];
const CM = new Int32Array(54), ICM = new Int32Array(54);
for (let k = 0; k < 3; k++) for (let m = 0; m < 18; m++) { const x = moveOf(conj(MV[m], AX[k])); CM[k * 18 + m] = x; ICM[k * 18 + x] = m; }
const DL = new Int8Array([0, 1, -1, 0, -1, 0, 1, 0, 1, -1, 0, 0]); // distance change from (parent % 3, child mod 3)
const p1i = (tw: number, fl: number, ss: number) => { const j = (((ss / 24) | 0) << 11) | fl; return fsCls[j] * 2187 + TC[tw * 16 + fsSym[j]]; };
function p1dist(tw: number, fl: number, ss: number) {
  let d3 = get(p1i(tw, fl, ss)), d = 0;
  for (let go = 1; go && (tw || fl || ss >= 24); ) {
    if (!d3) d3 = 3;
    go = 0;
    for (let m = 0; m < 18 && !go; m++) {
      const a = TW[tw * 18 + m], b = FL[fl * 18 + m], c = SS[ss * 18 + m];
      if (get(p1i(a, b, c)) === d3 - 1) { tw = a; fl = b; ss = c; d3--; d++; go = 1; }
    }
    if (!go) d += 10; // no neighbour one closer: a state kept as 10
  }
  return d;
}

// search state, one row a depth: per view twist, flip, slice and distance; corner permutation
const sTW = new Int32Array(99), sFL = new Int32Array(99), sSS = new Int32Array(99), sD = new Int32Array(99), sCP = new Int32Array(33), mv = new Int32Array(33), p2mv = new Int32Array(33);
let nodes = 0, budget = 0, best = 0, bestSeq: number[] | null = null, base: Cube = id(), view = 0, pre: number[] = [];
function setup(c: Cube) {
  for (let k = 0; k < 3; k++) {
    const x = conj(c, AX[k]);
    sTW[k] = twist(x); sFL[k] = flip(x); sSS[k] = sliceSorted(x); sD[k] = p1dist(sTW[k], sFL[k], sSS[k]);
  }
  sCP[0] = cperm(c);
}
function p2dfs(n: number, togo: number, lf: number, cp: number, ud: number, sp: number): number {
  if (!togo) return cp === 0 && ud === 0 && sp === 0 ? 1 : 0;
  if (++nodes > budget) return -1;
  for (const m of P2) {
    const f = FACE[m];
    if (f === lf || f === lf - 3) continue;
    const c1 = CPM[cp * 18 + m], u1 = UDM[ud * 18 + m], s1 = SS[sp * 18 + m];
    if (P2C[c1 * 24 + s1] >= togo || P2E[u1 * 24 + s1] >= togo) continue;
    p2mv[n] = m;
    const r = p2dfs(n + 1, togo - 1, f, c1, u1, s1);
    if (r) return r;
  }
  return 0;
}
const epw = new Int8Array(12), ept = new Int8Array(12);
function leaf(n: number) { // the cube is in the phase-2 group after n phase-1 moves
  for (let i = 0; i < 12; i++) epw[i] = base.ep[i];
  for (let d = 0; d < n; d++) { const e = MV[mv[d]].ep; for (let i = 0; i < 12; i++) ept[i] = epw[e[i]]; epw.set(ept); }
  const ud = rank(epw, 8), cp = sCP[n], sp = sSS[n * 3];
  const lf = n ? FACE[mv[n - 1]] : -9;
  for (let D = Math.max(P2C[cp * 24 + sp], P2E[ud * 24 + sp]); n + D + pre.length < best; D++) {
    const r = p2dfs(0, D, lf, cp, ud, sp);
    if (r < 0) return r;
    if (r) {
      const seq = simplify(mapBack([...mv.subarray(0, n), ...p2mv.subarray(0, D), ...pre]));
      if (seq.length < best) { best = seq.length; bestSeq = seq; }
      return 0;
    }
  }
  return 0;
}
function p1dfs(n: number, togo: number, lf: number): number {
  if (!togo) {
    if (n) { const m = mv[n - 1], f = FACE[m]; if (f === 0 || f === 3 || m % 3 === 1) return 0; }
    return leaf(n);
  }
  if (++nodes > budget) return -1;
  const b = n * 3, nb = b + 3, tg = togo - 1, lim = best - 2 - pre.length - n;
  const cp = sCP[n] * 18, pd0 = sD[b], pd1 = sD[b + 1], pd2 = sD[b + 2], m0 = (pd0 % 3) * 4, m1 = (pd1 % 3) * 4, m2 = (pd2 % 3) * 4;
  const tw0 = sTW[b] * 18, fl0 = sFL[b] * 18, ss0 = sSS[b] * 18, tw1 = sTW[b + 1] * 18, fl1 = sFL[b + 1] * 18, ss1 = sSS[b + 1] * 18, tw2 = sTW[b + 2] * 18, fl2 = sFL[b + 2] * 18, ss2 = sSS[b + 2] * 18;
  for (let m = 0; m < 18; m++) {
    const f = FACE[m];
    if (f === lf || f === lf - 3) continue;
    const t0 = TW[tw0 + m], f0 = FL[fl0 + m], s0 = SS[ss0 + m];
    let j = (((s0 / 24) | 0) << 11) | f0, i = fsCls[j] * 2187 + TC[(t0 << 4) | fsSym[j]];
    const e0 = pd0 + DL[m0 + ((P1[i >>> 4] >>> ((i & 15) << 1)) & 3)];
    if (e0 > tg || e0 > lim) continue;
    const c1 = CPM[cp + m];
    if (CPD[cCls[c1] * 2187 + TC[(t0 << 4) | cSym[c1]]] > lim) continue;
    const a = CM[18 + m], t1 = TW[tw1 + a], f1 = FL[fl1 + a], s1 = SS[ss1 + a];
    j = (((s1 / 24) | 0) << 11) | f1; i = fsCls[j] * 2187 + TC[(t1 << 4) | fsSym[j]];
    const e1 = pd1 + DL[m1 + ((P1[i >>> 4] >>> ((i & 15) << 1)) & 3)];
    if (e1 > lim) continue;
    const z = CM[36 + m], t2 = TW[tw2 + z], f2 = FL[fl2 + z], s2 = SS[ss2 + z];
    j = (((s2 / 24) | 0) << 11) | f2; i = fsCls[j] * 2187 + TC[(t2 << 4) | fsSym[j]];
    const e2 = pd2 + DL[m2 + ((P1[i >>> 4] >>> ((i & 15) << 1)) & 3)];
    if (e2 > lim) continue;
    sTW[nb] = t0; sFL[nb] = f0; sSS[nb] = s0; sD[nb] = e0;
    sTW[nb + 1] = t1; sFL[nb + 1] = f1; sSS[nb + 1] = s1; sD[nb + 1] = e1;
    sTW[nb + 2] = t2; sFL[nb + 2] = f2; sSS[nb + 2] = s2; sD[nb + 2] = e2;
    sCP[n + 1] = c1; mv[n] = m;
    if (p1dfs(n + 1, tg, f) < 0) return -1;
  }
  return 0;
}
function mapBack(seq: number[]) { // a solution of the view back to the cube
  const s = seq.map((m) => ICM[(view % 3) * 18 + m]);
  return view < 3 ? s : s.reverse().map((m) => m - (m % 3) + 2 - (m % 3));
}
function simplify(s: number[]) { // merge turns of one face, also across a turn of the opposite face
  for (let i = 0; i < s.length; i++) for (const j of [i + 1, i + 2]) {
    if (j >= s.length || FACE[s[i]] !== FACE[s[j]] || (j === i + 2 && FACE[s[i + 1]] % 3 !== FACE[s[i]] % 3)) continue;
    const p = ((s[i] % 3) + (s[j] % 3) + 2) % 4;
    s.splice(j, 1);
    if (p === 0) s.splice(i, 1); else s[i] = s[i] - (s[i] % 3) + p - 1;
    return simplify(s);
  }
  return s;
}
const NONH = [3, 5, 6, 8, 12, 14, 15, 17];
function solve(c: Cube, bud: number) {
  nodes = 0; budget = bud; best = 99; bestSeq = null;
  const runs: { v: number; p: number[]; b: Cube; h: number }[] = [];
  for (let v = 0; v < 6; v++) {
    const b0 = conj(v < 3 ? c : inv(c), AX[v % 3]);
    runs.push({ v, p: [], b: b0, h: 0 });
    for (const p of NONH) {
      runs.push({ v, p: [p], b: mul(MV[p], b0), h: 0 });
      if (PRE2) for (let q = 0; q < 18; q++) if (FACE[q] !== FACE[p] && FACE[q] !== FACE[p] - 3) runs.push({ v, p: [p, q], b: mul(mul(MV[p], MV[q]), b0), h: 0 });
    }
  }
  for (const r of runs) { setup(r.b); r.h = sD[0]; }
  for (let L = 0; L < best; L++) for (const r of runs) {
    const L1 = L - r.p.length;
    if (L1 < r.h) continue;
    view = r.v; base = r.b; pre = r.p; setup(base);
    if (p1dfs(0, L1, -9) < 0) { if (bestSeq) return bestSeq; budget += 1e5; }
  }
  return bestSeq!;
}

// facelets (Kociemba's U, R, F, D, L, B order) to cubies
const CF = [[8, 9, 20], [6, 18, 38], [0, 36, 47], [2, 45, 11], [29, 26, 15], [27, 44, 24], [33, 53, 42], [35, 17, 51]];
const EF = [[5, 10], [7, 19], [3, 37], [1, 46], [32, 16], [28, 25], [30, 43], [34, 52], [23, 12], [21, 41], [50, 39], [48, 14]];
const CC = ['URF', 'UFL', 'ULB', 'UBR', 'DFR', 'DLF', 'DBL', 'DRB'], EC = ['UR', 'UF', 'UL', 'UB', 'DR', 'DF', 'DL', 'DB', 'FR', 'FL', 'BL', 'BR'];
function parse(s: string): Cube {
  const c = id();
  for (let i = 0; i < 8; i++) {
    let o = 0;
    while (s[CF[i][o]] !== 'U' && s[CF[i][o]] !== 'D') o++;
    c.cp[i] = CC.indexOf(s[CF[i][o]] + s[CF[i][(o + 1) % 3]] + s[CF[i][(o + 2) % 3]]); c.co[i] = o;
  }
  for (let i = 0; i < 12; i++) {
    const x = s[EF[i][0]] + s[EF[i][1]], j = EC.indexOf(x);
    c.ep[i] = j < 0 ? EC.indexOf(x[1] + x[0]) : j; c.eo[i] = j < 0 ? 1 : 0;
  }
  return c;
}

const ids = readdirSync(IN).sort();
let spent = 0;
ids.forEach((x, k) => {
  const c = parse(readFileSync(join(IN, x, 'cube.txt'), 'utf8').trim());
  const seq = solve(c, Math.floor((BUDGET - spent) / (ids.length - k)));
  spent += nodes;
  mkdirSync(join(OUT, x), { recursive: true });
  writeFileSync(join(OUT, x, 'solution.txt'), seq.map((m) => 'URFDLB'[FACE[m]] + ['', '2', "'"][m % 3]).join(' ') + '\n');
});
