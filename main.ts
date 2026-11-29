// Two-phase Rubik's Cube solver, written from scratch for this bounty.
//
// Approach: Herbert Kociemba's two-phase algorithm, implemented from my own
// knowledge of the method (cubie model, twist/flip/slice coordinates, pruning
// tables built by breadth-first search at startup, iterative-deepening A*
// in each phase). No code is copied from any existing solver.
//
// Phase 1 drives the cube into the subgroup G1 (all corners and edges
// oriented, the four middle-slice edges in the slice) using the full 18
// moves. Phase 2 finishes inside G1 with the 10 moves U, U2, U', D, D2, D',
// R2, L2, F2, B2. The search enumerates phase-1 solutions at the minimal
// depth and one and two deeper, solves phase 2 optimally for each, and keeps
// the shortest verified total. All search is budgeted by counted nodes, never
// by the wall clock, so two runs of this program write identical bytes.
//
// The program answers every instance of a set in one run: it reads
// <input>/<id>/cube.txt (Kociemba facelet order, faces U, R, F, D, L, B) and
// writes <output>/<id>/solution.txt, creating the directories itself.
//
// MIT License. SPDX-License-Identifier: MIT
import { mkdirSync, readdirSync, readFileSync, rmSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

// ---------------------------------------------------------------------------
// Cubie model. Corners URF UFL ULB UBR DFR DLF DBL DRB are 0..7, edges
// UR UF UL UB DR DF DL DB FR FL BL BR are 0..11. A cube is {cp, co, ep, eo}.
// ---------------------------------------------------------------------------

// The six face turns, as cubie permutations and orientation deltas. For a
// move m, the cubie now at position `to` came from position m.cp[to] (corners)
// or m.ep[to] (edges), gaining m.co[to] / m.eo[to] of twist / flip.
const BASIC = [
  { cp: [3, 0, 1, 2, 4, 5, 6, 7], co: [0, 0, 0, 0, 0, 0, 0, 0],
    ep: [3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] }, // U
  { cp: [4, 1, 2, 0, 7, 5, 6, 3], co: [2, 0, 0, 1, 1, 0, 0, 2],
    ep: [8, 1, 2, 3, 11, 5, 6, 7, 4, 9, 10, 0], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] }, // R
  { cp: [1, 5, 2, 3, 0, 4, 6, 7], co: [1, 2, 0, 0, 2, 1, 0, 0],
    ep: [0, 9, 2, 3, 4, 8, 6, 7, 1, 5, 10, 11], eo: [0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0] }, // F
  { cp: [0, 1, 2, 3, 5, 6, 7, 4], co: [0, 0, 0, 0, 0, 0, 0, 0],
    ep: [0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] }, // D
  { cp: [0, 2, 6, 3, 4, 1, 5, 7], co: [0, 1, 2, 0, 0, 2, 1, 0],
    ep: [0, 1, 10, 3, 4, 5, 9, 7, 8, 2, 6, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] }, // L
  { cp: [0, 1, 3, 7, 4, 5, 2, 6], co: [0, 0, 1, 2, 0, 0, 2, 1],
    ep: [0, 1, 2, 11, 4, 5, 6, 10, 8, 9, 3, 7], eo: [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1] }, // B
];

const FACES = 'URFDLB';

// Move numbers: face * 3 + power, power 0 quarter, 1 half, 2 counter-quarter.
const MOVE_NAME = (m) => FACES[(m / 3) | 0] + ['', '2', "'"][m % 3];
// Phase-2 moves (the subgroup G1): U U2 U' D D2 D' R2 L2 F2 B2.
const P2_MOVES = [0, 1, 2, 9, 10, 11, 4, 13, 7, 16];

// Facelet slots of each corner / edge in the 54-letter string (faces U, R, F,
// D, L, B, nine facelets each, row by row as seen from outside). The first
// slot of a corner is its U/D facelet; of an edge, its U/D (or F/B) facelet.
const CORNER_FACELET = [
  [8, 9, 20], [6, 18, 38], [0, 36, 47], [2, 45, 11],
  [29, 26, 15], [27, 44, 24], [33, 53, 42], [35, 17, 51],
];
const EDGE_FACELET = [
  [5, 10], [7, 19], [3, 37], [1, 46],
  [32, 16], [28, 25], [30, 43], [34, 52],
  [23, 12], [21, 41], [50, 39], [48, 14],
];
const CORNER_COLOR = ['URF', 'UFL', 'ULB', 'UBR', 'DFR', 'DLF', 'DBL', 'DRB'];
const EDGE_COLOR = ['UR', 'UF', 'UL', 'UB', 'DR', 'DF', 'DL', 'DB', 'FR', 'FL', 'BL', 'BR'];

function solvedCube() {
  return { cp: [0, 1, 2, 3, 4, 5, 6, 7], co: [0, 0, 0, 0, 0, 0, 0, 0],
           ep: [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] };
}

function cloneCube(c) {
  return { cp: c.cp.slice(), co: c.co.slice(), ep: c.ep.slice(), eo: c.eo.slice() };
}

function isSolved(c) {
  for (let i = 0; i < 8; i++) if (c.cp[i] !== i || c.co[i] !== 0) return false;
  for (let i = 0; i < 12; i++) if (c.ep[i] !== i || c.eo[i] !== 0) return false;
  return true;
}

// Apply move number m (face * 3 + power) to cube c, in place.
function applyMove(c, m) {
  const mv = BASIC[(m / 3) | 0];
  const times = (m % 3) + 1;
  for (let k = 0; k < times; k++) {
    const cp = c.cp, co = c.co, ep = c.ep, eo = c.eo;
    const ncp = new Array(8), nco = new Array(8), nep = new Array(12), neo = new Array(12);
    for (let to = 0; to < 8; to++) { const f = mv.cp[to]; ncp[to] = cp[f]; nco[to] = (co[f] + mv.co[to]) % 3; }
    for (let to = 0; to < 12; to++) { const f = mv.ep[to]; nep[to] = ep[f]; neo[to] = (eo[f] + mv.eo[to]) % 2; }
    c.cp = ncp; c.co = nco; c.ep = nep; c.eo = neo;
  }
}

function applyMoves(c, moves) { for (const m of moves) applyMove(c, m); return c; }

// Parse a 54-letter facelet string into a cubie cube.
function faceletsToCubie(s) {
  const cp = new Array(8), co = new Array(8), ep = new Array(12), eo = new Array(12);
  for (let i = 0; i < 8; i++) {
    const f = CORNER_FACELET[i];
    const a = s[f[0]], b = s[f[1]], d = s[f[2]];
    let piece = -1;
    for (let j = 0; j < 8; j++) {
      const col = CORNER_COLOR[j];
      if ((col[0] === a || col[0] === b || col[0] === d) &&
          (col[1] === a || col[1] === b || col[1] === d) &&
          (col[2] === a || col[2] === b || col[2] === d)) { piece = j; break; }
    }
    if (piece < 0) throw new Error('bad corner facelets');
    cp[i] = piece;
    const c0 = CORNER_COLOR[piece][0];
    co[i] = a === c0 ? 0 : (b === c0 ? 1 : 2);
  }
  for (let i = 0; i < 12; i++) {
    const f = EDGE_FACELET[i];
    const a = s[f[0]], b = s[f[1]];
    let piece = -1;
    for (let j = 0; j < 12; j++) {
      const col = EDGE_COLOR[j];
      if ((col[0] === a || col[0] === b) && (col[1] === a || col[1] === b)) { piece = j; break; }
    }
    if (piece < 0) throw new Error('bad edge facelets');
    ep[i] = piece;
    eo[i] = a === EDGE_COLOR[piece][0] ? 0 : 1;
  }
  return { cp, co, ep, eo };
}

// Render a cubie cube back to its 54-letter facelet string (used to check the
// parser round-trips; the solver itself never needs it).
function cubieToFacelets(c) {
  const out = new Array(54);
  for (let i = 0; i < 6; i++) out[9 * i + 4] = FACES[i];
  for (let i = 0; i < 8; i++)
    for (let n = 0; n < 3; n++) out[CORNER_FACELET[i][(n + c.co[i]) % 3]] = CORNER_COLOR[c.cp[i]][n];
  for (let i = 0; i < 12; i++)
    for (let n = 0; n < 2; n++) out[EDGE_FACELET[i][(n + c.eo[i]) % 2]] = EDGE_COLOR[c.ep[i]][n];
  return out.join('');
}

// ---------------------------------------------------------------------------
// Coordinates. Twist (corner orientation, 0..2186), flip (edge orientation,
// 0..2047), slice (which 4 of the 12 edge slots hold the middle-slice edges,
// 0..494, with 0 the solved slice), corner permutation (0..40319), the
// permutation of the 8 U/D edges (0..40319) and the permutation of the 4 slice
// edges (0..23). Solved is 0 in every coordinate.
// ---------------------------------------------------------------------------

const FACT = [1, 1, 2, 6, 24, 120, 720, 5040];

// Binomial coefficients C(n, k) for n <= 12, k <= 4.
const CNK = [];
for (let n = 0; n <= 12; n++) {
  CNK[n] = [];
  for (let k = 0; k <= 4; k++) {
    if (k === 0) CNK[n][k] = 1;
    else if (k > n) CNK[n][k] = 0;
    else CNK[n][k] = CNK[n - 1][k - 1] + CNK[n - 1][k];
  }
}

function twistOf(co) {
  let t = 0;
  for (let i = 6; i >= 0; i--) t = t * 3 + co[i];
  return t;
}

function twistToCo(tw) {
  const co = new Array(8);
  let sum = 0;
  for (let i = 0; i < 7; i++) { co[i] = tw % 3; sum += co[i]; tw = (tw / 3) | 0; }
  co[7] = (3 - (sum % 3)) % 3;
  return co;
}

function flipOf(eo) {
  let f = 0;
  for (let i = 10; i >= 0; i--) f = f * 2 + eo[i];
  return f;
}

function flipToEo(fl) {
  const eo = new Array(12);
  let sum = 0;
  for (let i = 0; i < 11; i++) { eo[i] = fl & 1; sum += eo[i]; fl >>= 1; }
  eo[11] = sum % 2;
  return eo;
}

// Rank of the 4 chosen positions (combinadic), 0 for the solved slice's
// complement order; slice = 494 - rank so the solved slice is 0.
function sliceRank(pos) { // pos: 4 sorted positions
  return CNK[pos[0]][1] + CNK[pos[1]][2] + CNK[pos[2]][3] + CNK[pos[3]][4];
}

function sliceOf(ep) {
  const pos = [];
  for (let i = 0; i < 12; i++) if (ep[i] >= 8) pos.push(i);
  return 494 - sliceRank(pos);
}

function sliceToEp(sl) {
  let r = 494 - sl;
  const pos = new Array(4);
  for (let k = 4; k >= 1; k--) {
    let p = k - 1;
    while (CNK[p + 1][k] <= r) p++;
    pos[k - 1] = p;
    r -= CNK[p][k];
  }
  const ep = new Array(12);
  let slicePiece = 8, otherPiece = 0;
  for (let i = 0; i < 12; i++) {
    if (pos.includes(i)) ep[i] = slicePiece++;
    else ep[i] = otherPiece++;
  }
  return ep;
}

// Lehmer code of a permutation (0 for the identity).
function permOf(p) {
  let idx = 0;
  const n = p.length;
  for (let i = 0; i < n; i++) {
    let cnt = 0;
    for (let j = i + 1; j < n; j++) if (p[j] < p[i]) cnt++;
    idx += cnt * FACT[n - 1 - i];
  }
  return idx;
}

function permTo(p, idx, n) {
  const avail = [];
  for (let i = 0; i < n; i++) avail.push(i);
  for (let i = 0; i < n; i++) {
    const f = FACT[n - 1 - i];
    const q = (idx / f) | 0;
    idx -= q * f;
    p[i] = avail.splice(q, 1)[0];
  }
  return p;
}

function cpOf(cp) { return permOf(cp); }
function cpToCp(idx) { return permTo(new Array(8), idx, 8); }
function ep8Of(ep) { return permOf(ep.slice(0, 8)); }
function ep8ToEp(idx) { return permTo(new Array(8), idx, 8); }
function spOf(ep) { return permOf(ep.slice(8, 12).map((v) => v - 8)); }
function spToEp(idx) { const p = permTo(new Array(4), idx, 4); return p.map((v) => v + 8); }

// ---------------------------------------------------------------------------
// Move tables and pruning tables, all built at startup (nothing is shipped:
// the repository stays far under its 1 MiB cap).
//
// Phase 1 uses twistMove[2187][18], flipMove[2048][18], sliceMove[495][18].
// Phase 2 uses cpMove[40320][10], epMove[40320][10], spMove[24][10] over the
// 10 subgroup moves. Pruning tables are breadth-first distances to the goal
// in the projected spaces: twistSlice, flipSlice, cpSlice, epSlice.
// ---------------------------------------------------------------------------

let twistMove, flipMove, sliceMove, cpMove, epMove, spMove;
let pruneTS, pruneFS, pruneCP, pruneEP;

function applyBasicToCo(co, face, times) {
  const mv = BASIC[face];
  const out = co.slice();
  for (let k = 0; k < times; k++) {
    const tmp = new Array(8);
    for (let to = 0; to < 8; to++) tmp[to] = (out[mv.cp[to]] + mv.co[to]) % 3;
    for (let to = 0; to < 8; to++) out[to] = tmp[to];
  }
  return out;
}

function applyBasicToEo(eo, face, times) {
  const mv = BASIC[face];
  const out = eo.slice();
  for (let k = 0; k < times; k++) {
    const tmp = new Array(12);
    for (let to = 0; to < 12; to++) tmp[to] = (out[mv.ep[to]] + mv.eo[to]) % 2;
    for (let to = 0; to < 12; to++) out[to] = tmp[to];
  }
  return out;
}

function applyBasicToEp(ep, face, times) {
  const mv = BASIC[face];
  const out = ep.slice();
  for (let k = 0; k < times; k++) {
    const tmp = new Array(12);
    for (let to = 0; to < 12; to++) tmp[to] = out[mv.ep[to]];
    for (let to = 0; to < 12; to++) out[to] = tmp[to];
  }
  return out;
}

function applyBasicToCp(cp, face, times) {
  const mv = BASIC[face];
  const out = cp.slice();
  for (let k = 0; k < times; k++) {
    const tmp = new Array(8);
    for (let to = 0; to < 8; to++) tmp[to] = out[mv.cp[to]];
    for (let to = 0; to < 8; to++) out[to] = tmp[to];
  }
  return out;
}

function buildMoveTables() {
  twistMove = new Int16Array(2187 * 18);
  for (let tw = 0; tw < 2187; tw++) {
    const co = twistToCo(tw);
    for (let m = 0; m < 18; m++) {
      twistMove[tw * 18 + m] = twistOf(applyBasicToCo(co, (m / 3) | 0, (m % 3) + 1));
    }
  }
  flipMove = new Int16Array(2048 * 18);
  for (let fl = 0; fl < 2048; fl++) {
    const eo = flipToEo(fl);
    for (let m = 0; m < 18; m++) {
      flipMove[fl * 18 + m] = flipOf(applyBasicToEo(eo, (m / 3) | 0, (m % 3) + 1));
    }
  }
  sliceMove = new Int16Array(495 * 18);
  for (let sl = 0; sl < 495; sl++) {
    const ep = sliceToEp(sl);
    for (let m = 0; m < 18; m++) {
      sliceMove[sl * 18 + m] = sliceOf(applyBasicToEp(ep, (m / 3) | 0, (m % 3) + 1));
    }
  }
  cpMove = new Int32Array(40320 * 10); // indices reach 40319: Int16 would overflow
  for (let idx = 0; idx < 40320; idx++) {
    const cp = cpToCp(idx);
    for (let mi = 0; mi < 10; mi++) {
      const m = P2_MOVES[mi];
      cpMove[idx * 10 + mi] = cpOf(applyBasicToCp(cp, (m / 3) | 0, (m % 3) + 1));
    }
  }
  epMove = new Int32Array(40320 * 10); // indices reach 40319: Int16 would overflow
  for (let idx = 0; idx < 40320; idx++) {
    const p8 = ep8ToEp(idx);
    const ep = p8.concat([8, 9, 10, 11]);
    for (let mi = 0; mi < 10; mi++) {
      const m = P2_MOVES[mi];
      epMove[idx * 10 + mi] = ep8Of(applyBasicToEp(ep, (m / 3) | 0, (m % 3) + 1));
    }
  }
  spMove = new Int16Array(24 * 10);
  for (let idx = 0; idx < 24; idx++) {
    const p4 = spToEp(idx);
    const ep = [0, 1, 2, 3, 4, 5, 6, 7].concat(p4);
    for (let mi = 0; mi < 10; mi++) {
      const m = P2_MOVES[mi];
      spMove[idx * 10 + mi] = spOf(applyBasicToEp(ep, (m / 3) | 0, (m % 3) + 1));
    }
  }
}

// Breadth-first distances from (0, 0) over the product of two coordinates.
// moveA / moveB are flat tables with `stride` moves per coordinate value.
function buildPrune(moveA, moveB, nA, nB, stride) {
  const N = nA * nB;
  const dist = new Int8Array(N).fill(-1);
  const queue = new Int32Array(N);
  let head = 0, tail = 0;
  dist[0] = 0;
  queue[tail++] = 0;
  while (head < tail) {
    const s = queue[head++];
    const a = (s / nB) | 0, b = s % nB;
    const d = dist[s] + 1;
    const baseA = a * stride, baseB = b * stride;
    for (let mi = 0; mi < stride; mi++) {
      const ns = moveA[baseA + mi] * nB + moveB[baseB + mi];
      if (dist[ns] < 0) { dist[ns] = d; queue[tail++] = ns; }
    }
  }
  return dist;
}

function buildTables() {
  buildMoveTables();
  pruneTS = buildPrune(twistMove, sliceMove, 2187, 495, 18);
  pruneFS = buildPrune(flipMove, sliceMove, 2048, 495, 18);
  pruneCP = buildPrune(cpMove, spMove, 40320, 24, 10);
  pruneEP = buildPrune(epMove, spMove, 40320, 24, 10);
}

// ---------------------------------------------------------------------------
// Search. All budgets are counted nodes, never wall time, so two executions
// of this program write the same bytes.
// ---------------------------------------------------------------------------

let nodes = 0;        // nodes visited in the current cube's search
let nodeLimit = 0;    // hard cap for the current cube
let aborted = false;  // set once the cap is hit; unwinds every search
let bestNow = null;   // best verified solution of the current cube (live)
let totalNodes = 0;   // nodes visited across the whole set (wall-time bound)
// The whole run's node budget: at ~25M nodes/s this is ~14 s locally, and
// still inside the 60 s wall even on a several-times-slower grader CPU.
const TOTAL_NODE_LIMIT = 350000000;

function tick() {
  nodes++;
  totalNodes++;
  if (nodes >= nodeLimit || totalNodes >= TOTAL_NODE_LIMIT) aborted = true;
}

// Phase-1 depth-first search. Calls onSolution(seq) for every phase-1
// solution found at depth <= limit (a solution ends its branch, as in
// Kociemba's search). Returns false when the caller should stop enumerating
// (budget hit or the solution cap reached); onSolution returning true also
// stops the enumeration.
function dfs1(tw, fl, sl, depth, limit, prevFace, seq, onSolution) {
  tick();
  if (aborted) return false;
  const h = Math.max(pruneTS[tw * 495 + sl], pruneFS[fl * 495 + sl]);
  if (h === 0) return onSolution(seq);
  if (depth + h > limit) return true;
  if (depth >= limit) return true;
  if (bestNow !== null && depth + h >= bestNow.length) return true;
  for (let m = 0; m < 18; m++) {
    const face = (m / 3) | 0;
    if (face === prevFace) continue;
    seq.push(m);
    const goOn = dfs1(
      twistMove[tw * 18 + m], flipMove[fl * 18 + m], sliceMove[sl * 18 + m],
      depth + 1, limit, face, seq, onSolution,
    );
    seq.pop();
    if (!goOn) return false;
  }
  return true;
}

// Phase-2 iterative-deepening search for one phase-1 state. Returns the
// shortest phase-2 move list of length at most maxLen, or null when the
// budget runs out or no such finish exists.
function solvePhase2(cpI, epI, spI, maxLen) {
  const h0 = Math.max(pruneCP[cpI * 24 + spI], pruneEP[epI * 24 + spI]);
  for (let limit = h0; limit <= Math.min(24, maxLen); limit++) {
    const seq = [];
    if (dfs2(cpI, epI, spI, 0, limit, -1, seq)) return seq;
    if (aborted) return null;
  }
  return null;
}

function dfs2(cpI, epI, spI, depth, limit, prevFace, seq) {
  tick();
  if (aborted) return false;
  const h = Math.max(pruneCP[cpI * 24 + spI], pruneEP[epI * 24 + spI]);
  if (h === 0) return true;
  if (depth + h > limit) return false;
  if (depth >= limit) return false;
  for (let mi = 0; mi < 10; mi++) {
    const face = (P2_MOVES[mi] / 3) | 0;
    if (face === prevFace) continue;
    seq.push(P2_MOVES[mi]);
    if (dfs2(cpMove[cpI * 10 + mi], epMove[epI * 10 + mi], spMove[spI * 10 + mi],
             depth + 1, limit, face, seq)) return true;
    seq.pop();
    if (aborted) return false;
  }
  return false;
}

// Budgets, tuned on the practice set so the whole run stays well inside the
// 60-second wall on one CPU while still finding short solutions.
const PER_CUBE_NODES = 60000000;
const CAND_CAP = 1000; // phase-1 candidates collected per level before sorting

function getStats() { return { nodes, aborted, totalNodes }; }

function solveCube(cube) {
  nodes = 0;
  // Each cube gets its per-cube budget, or what is left of the run budget,
  // but never less than a small emergency budget so every instance is
  // answered even on a hard set.
  nodeLimit = Math.max(5000000, Math.min(PER_CUBE_NODES, TOTAL_NODE_LIMIT - totalNodes));
  aborted = false;
  const tw0 = twistOf(cube.co), fl0 = flipOf(cube.eo), sl0 = sliceOf(cube.ep);
  const h1 = Math.max(pruneTS[tw0 * 495 + sl0], pruneFS[fl0 * 495 + sl0]);
  let best = null;
  bestNow = null;
  const triedSeqs = new Set();

  // Phase-2 lower bound of a phase-1 state, from its cubie cube.
  const phase2Bound = (c1) => {
    const cpI = cpOf(c1.cp), epI = ep8Of(c1.ep), spI = spOf(c1.ep);
    return { cpI, epI, spI, h2: Math.max(pruneCP[cpI * 24 + spI], pruneEP[epI * 24 + spI]) };
  };

  const consider = (seq1) => {
    if (aborted) return false;
    const c1 = applyMoves(cloneCube(cube), seq1);
    const { cpI, epI, spI, h2 } = phase2Bound(c1);
    if (best !== null && seq1.length + h2 >= best.length) return true;
    // Only a finish shorter than the current best can help.
    const seq2 = solvePhase2(cpI, epI, spI, best === null ? 24 : best.length - seq1.length - 1);
    if (seq2 === null) return !aborted;
    const all = seq1.concat(seq2);
    if (best === null || all.length < best.length) {
      // Trust nothing unverified: replay the whole solution first.
      if (isSolved(applyMoves(cloneCube(cube), all))) { best = all; bestNow = all; }
    }
    return !aborted;
  };

  let d1min = -1;
  // Phase A: find the minimal phase-1 depth. The heuristic is only a lower
  // bound, so the limit rises until a solution actually appears.
  for (let limit = h1; limit <= 14 && d1min < 0 && !aborted; limit++) {
    dfs1(tw0, fl0, sl0, 0, limit, -1, [], (seq) => {
      const key = seq.join(',');
      if (triedSeqs.has(key)) return true;
      triedSeqs.add(key);
      d1min = seq.length;
      consider(seq);
      return false; // one solution is enough: this limit is minimal
    });
  }
  // Phase B: per level, collect phase-1 candidates, try the most promising
  // (shortest phase-1 + phase-2 lower bound) first, and solve phase 2 for
  // each until the node budget runs out.
  for (let level = 0; level < 3 && !aborted && d1min >= 0; level++) {
    const limit = d1min + level;
    if (best !== null && limit >= best.length) break;
    const cands = [];
    dfs1(tw0, fl0, sl0, 0, limit, -1, [], (seq) => {
      const key = seq.join(',');
      if (triedSeqs.has(key)) return true;
      triedSeqs.add(key);
      const c1 = applyMoves(cloneCube(cube), seq);
      const { h2 } = phase2Bound(c1);
      if (best === null || seq.length + h2 < best.length) {
        cands.push({ seq: seq.slice(), lb: seq.length + h2 });
      }
      return cands.length < CAND_CAP;
    });
    cands.sort((a, b) => (a.lb - b.lb) || (a.seq.length - b.seq.length));
    for (const cand of cands) {
      if (aborted) break;
      if (best !== null && cand.lb >= best.length) break;
      if (!consider(cand.seq)) break;
    }
  }
  bestNow = null;
  return best;
}

// ---------------------------------------------------------------------------
// Entry point.
// ---------------------------------------------------------------------------

function main() {
  const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
  const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
  // Clear only the contents of /output, never /output itself.
  mkdirSync(O, { recursive: true });
  for (const child of readdirSync(O)) rmSync(join(O, child), { recursive: true, force: true });
  buildTables();
  for (const id of readdirSync(I).sort()) {
    let moves = [];
    try {
      const text = readFileSync(join(I, id, 'cube.txt'), 'utf8').trim();
      if (!/^[URFDLB]{54}$/.test(text)) throw new Error(`${id}: bad cube.txt`);
      const cube = faceletsToCubie(text);
      if (cubieToFacelets(cube) !== text) throw new Error(`${id}: facelet round-trip failed`);
      moves = solveCube(cube) ?? [];
    } catch {
      moves = [];
    }
    mkdirSync(join(O, id), { recursive: true });
    writeFileSync(join(O, id, 'solution.txt'), moves.map(MOVE_NAME).join(' ') + '\n');
  }
}

// Run main() only when executed directly, so the pieces can be imported and
// tested without solving anything.
if (process.argv[1] !== undefined && process.argv[1].endsWith('main.ts')) main();

export { faceletsToCubie, cubieToFacelets, applyMove, applyMoves, solvedCube, isSolved,
         buildTables, solveCube, MOVE_NAME, twistOf, flipOf, sliceOf, cpOf, ep8Of, spOf,
         getTables, getStats }; function getTables() { return { twistMove, flipMove, sliceMove, cpMove, epMove, spMove, pruneTS, pruneFS, pruneCP, pruneEP }; }
