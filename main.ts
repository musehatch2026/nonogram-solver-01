import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
const UNK = 0, FIL = 1, EMP = 2;
const CAP = 1e15;
let work = 0;
function makeLine(runs, n) {
return { runs, n, k: runs.length, placements: 0, unknowns: n, margF: new Float64Array(n), margE: new Float64Array(n), starts: [] };
}
let A = new Float64Array(0), B = new Float64Array(0), empP = new Int32Array(0), canE = new Uint8Array(0), diff = new Float64Array(0), fillOk = new Uint8Array(0);
function ensure(n, k) {
const need = (n + 1) * (k + 1);
if (A.length < need) { A = new Float64Array(need); B = new Float64Array(need); }
if (empP.length < n + 1) { empP = new Int32Array(n + 1); canE = new Uint8Array(n); diff = new Float64Array(n + 1); }
if (fillOk.length < k * (n + 1)) fillOk = new Uint8Array(k * (n + 1));
}
function lineDP(L, grid, off, stride) {
work++;
const runs = L.runs, n = L.n, k = L.k, mf = L.margF, me = L.margE;
ensure(n, k);
empP[0] = 0;
let unk = 0;
for (let i = 0; i < n; i++) {
const c = grid[off + i * stride];
empP[i + 1] = empP[i] + (c === EMP ? 1 : 0);
canE[i] = c === FIL ? 0 : 1;
if (c === UNK) unk++;
}
L.unknowns = unk;
if (unk === 0) {
let j = 0, r = 0;
for (let i = 0; i <= n; i++) {
const c = i < n ? grid[off + i * stride] : EMP;
if (c === FIL) r++;
else if (r > 0) { if (j >= k || runs[j] !== r) return false; j++; r = 0; }
}
if (j !== k) return false;
L.placements = 1;
for (let i = 0; i < n; i++) { const f = grid[off + i * stride] === FIL; mf[i] = f ? 1 : 0; me[i] = f ? 0 : 1; }
L.starts = runs.map(() => []);
return true;
}
for (let j = 0; j < k; j++) {
const r = runs[j], fo = j * (n + 1);
for (let s = 0; s + r <= n; s++) fillOk[fo + s] = empP[s + r] - empP[s] === 0 ? 1 : 0;
}
const W = k + 1;
B.fill(0, 0, (n + 1) * W);
B[n * W + k] = 1;
for (let i = n - 1; i >= 0; i--) {
const bo = i * W;
for (let j = k; j >= 0; j--) {
let v = canE[i] ? B[bo + W + j] : 0;
if (j < k) {
const m = i + runs[j];
if (m <= n && fillOk[j * (n + 1) + i]) {
if (m === n) { if (j === k - 1) v += 1; }
else if (canE[m]) v += B[(m + 1) * W + j + 1];
}
}
B[bo + j] = v > CAP ? CAP : v;
}
}
L.placements = B[0];
if (B[0] === 0) return false;
A.fill(0, 0, (n + 1) * W);
A[0] = 1;
for (let i = 1; i <= n; i++) {
if (!canE[i - 1]) continue;
const ao = i * W, po = (i - 1) * W;
for (let j = 0; j <= k; j++) {
let v = A[po + j];
if (j >= 1) {
const s = i - 1 - runs[j - 1];
if (s >= 0 && fillOk[(j - 1) * (n + 1) + s]) v += A[s * W + j - 1];
}
A[ao + j] = v > CAP ? CAP : v;
}
}
mf.fill(0);
const starts = new Array(k);
for (let j = 0; j < k; j++) {
const r = runs[j], fo = j * (n + 1), arr = [];
diff.fill(0, 0, n + 1);
for (let s = 0; s + r <= n; s++) {
const a = A[s * W + j];
if (a === 0 || !fillOk[fo + s]) continue;
const m = s + r;
let suf = 0;
if (m === n) suf = j === k - 1 ? 1 : 0;
else if (canE[m]) suf = B[(m + 1) * W + j + 1];
if (suf === 0) continue;
arr.push(s);
const w = a * suf;
diff[s] += w; diff[m] -= w;
}
starts[j] = arr;
let acc = 0;
for (let i = 0; i < n; i++) { acc += diff[i]; if (acc > 0) mf[i] += acc; }
}
L.starts = starts;
for (let i = 0; i < n; i++) {
if (!canE[i]) { me[i] = 0; continue; }
let v = 0;
const ao = i * W, bo = (i + 1) * W;
for (let j = 0; j <= k; j++) {
let a = A[ao + j];
if (j >= 1) {
const s = i - runs[j - 1];
if (s >= 0 && fillOk[(j - 1) * (n + 1) + s]) a += A[s * W + j - 1];
}
v += a * B[bo + j];
}
me[i] = v;
}
return true;
}
function mulberry32(seed) {
let a = seed >>> 0;
return () => { a = (a + 0x6d2b79f5) >>> 0; let t = a; t = Math.imul(t ^ (t >>> 15), t | 1); t ^= t + Math.imul(t ^ (t >>> 7), t | 61); return ((t ^ (t >>> 14)) >>> 0) / 4294967296; };
}
class ProbeSolver {
constructor(p, budget, rng, phase) {
this.W = p.W; this.H = p.H; this.budget = budget; this.rng = rng; this.phase = phase || null;
this.lines = [];
for (let y = 0; y < p.H; y++) this.lines.push(makeLine(p.rows[y], p.W));
for (let x = 0; x < p.W; x++) this.lines.push(makeLine(p.cols[x], p.H));
this.grid = new Int8Array(p.W * p.H);
this.trail = []; this.unknowns = p.W * p.H;
this.queue = []; this.inQ = new Uint8Array(p.H + p.W);
for (let li = 0; li < p.H + p.W; li++) this.enqueue(li);
this.nodes = 0; this.probes = 0; this.deductions = 0;
this.impact = new Float64Array(p.W * p.H);
this.cache = new Map();
this.lineHash = new Uint32Array(p.H + p.W);
}
enqueue(li) { if (!this.inQ[li]) { this.inQ[li] = 1; this.queue.push(li); } }
offOf(li) { return li < this.H ? li * this.W : li - this.H; }
strideOf(li) { return li < this.H ? 1 : this.W; }
cellAt(li, i) { return li < this.H ? li * this.W + i : i * this.W + (li - this.H); }
mixHash(i, v) { return (Math.imul(i + 1, 0x9e3779b1) ^ Math.imul(v + 1, 0x85ebca6b)) >>> 0; }
setCell(idx, v) {
this.grid[idx] = v; this.trail.push(idx); this.unknowns--;
const y = (idx / this.W) | 0, x = idx % this.W;
this.lineHash[y] ^= this.mixHash(x, v);
this.lineHash[this.H + x] ^= this.mixHash(y, v);
this.enqueue(y); this.enqueue(this.H + x);
}
undoTo(mark) {
const undone = [];
while (this.trail.length > mark) {
const idx = this.trail.pop();
const v = this.grid[idx];
this.grid[idx] = UNK; this.unknowns++;
const y = (idx / this.W) | 0, x = idx % this.W;
this.lineHash[y] ^= this.mixHash(x, v);
this.lineHash[this.H + x] ^= this.mixHash(y, v);
undone.push(idx);
}
for (const idx of undone) { this.enqueue((idx / this.W) | 0); this.enqueue(this.H + (idx % this.W)); }
}
dp(li) {
const L = this.lines[li];
const off = this.offOf(li), st = this.strideOf(li);
const key = li * 4294967296 + this.lineHash[li];
const hit = this.cache.get(key);
if (hit) {
let same = true;
for (let i = 0; i < L.n; i++) if (hit.pat[i] !== this.grid[off + i * st]) { same = false; break; }
if (same) {
work += 0.08;
L.placements = hit.p; L.unknowns = hit.u; L.starts = hit.starts;
L.margF.set(hit.f); L.margE.set(hit.e);
return hit.ok;
}
}
const ok = lineDP(L, this.grid, off, st);
if (this.cache.size > 40000) this.cache.clear();
const pat = new Int8Array(L.n);
for (let i = 0; i < L.n; i++) pat[i] = this.grid[off + i * st];
this.cache.set(key, { ok, p: L.placements, u: L.unknowns, f: L.margF.slice(), e: L.margE.slice(), starts: L.starts, pat });
return ok;
}
propagate() {
let head = 0;
while (head < this.queue.length) {
const li = this.queue[head++]; this.inQ[li] = 0;
const L = this.lines[li];
if (!this.dp(li)) { this.queue.length = 0; this.inQ.fill(0); return false; }
const off = this.offOf(li), st = this.strideOf(li);
for (let i = 0; i < L.n; i++) {
if (this.grid[off + i * st] !== UNK) continue;
if (L.margF[i] === 0) { if (L.margE[i] === 0) { this.queue.length = 0; this.inQ.fill(0); return false; } this.setCell(this.cellAt(li, i), EMP); }
else if (L.margE[i] === 0) this.setCell(this.cellAt(li, i), FIL);
}
if (work > this.budget) { this.queue.length = 0; this.inQ.fill(0); return false; }
}
this.queue.length = 0;
return true;
}
cellOdds(idx) {
const y = (idx / this.W) | 0, x = idx % this.W;
const R = this.lines[y], C = this.lines[this.H + x];
return Math.log((R.margF[x] + 1) / (R.margE[x] + 1)) + Math.log((C.margF[y] + 1) / (C.margE[y] + 1));
}
probeIntersect(idx) {
this.probes++;
const trials = [];
for (const v of [FIL, EMP]) {
const mark = this.trail.length;
this.setCell(idx, v);
const ok = this.propagate();
const forced = [];
for (let t = mark; t < this.trail.length; t++) forced.push([this.trail[t], this.grid[this.trail[t]]]);
const solvedNow = ok && this.unknowns === 0;
if (!solvedNow) this.undoTo(mark);
trials.push({ v, ok, forced, solvedNow });
if (solvedNow) return 'solved';
if (work > this.budget) return 'none';
}
const [tF, tE] = trials;
this.impact[idx] = tF.forced.length + tE.forced.length;
if (!tF.ok && !tE.ok) return 'fail';
let apply = null;
if (!tF.ok) apply = tE.forced;
else if (!tE.ok) apply = tF.forced;
else {
const mapE = new Map(tE.forced);
apply = tF.forced.filter(([i, v]) => mapE.get(i) === v && i !== idx);
}
if (!apply.length) return 'none';
for (const [i, v] of apply) if (this.grid[i] === UNK) { this.setCell(i, v); this.deductions++; }
if (!this.propagate()) return 'fail';
return this.unknowns === 0 ? 'solved' : 'deduced';
}
probeFixpoint(maxRounds) {
for (let r = 0; r < maxRounds; r++) {
const cand = [];
for (let idx = 0; idx < this.grid.length; idx++) if (this.grid[idx] === UNK) cand.push(idx);
const score = (idx) => Math.min(this.lines[(idx / this.W) | 0].placements, this.lines[this.H + (idx % this.W)].placements);
cand.sort((a, b) => score(a) - score(b) || a - b);
let deduced = false;
for (const idx of cand) {
if (work > this.budget) return 'ok';
if (this.grid[idx] !== UNK) continue;
const res = this.probeIntersect(idx);
if (res === 'solved') return 'solved';
if (res === 'fail') return 'fail';
if (res === 'deduced') deduced = true;
}
if (!deduced) return 'ok';
}
return 'ok';
}
solve() {
const stack = [{ mark0: 0, mark: 0, state: 'enter', branch: -1, values: null, next: 0, depth: 0 }];
while (stack.length) {
const f = stack[stack.length - 1];
if (f.state === 'enter') {
this.nodes++;
if (!this.propagate()) { this.undoTo(f.mark0); stack.pop(); continue; }
if (this.unknowns === 0) return true;
if (work > this.budget) return false;
const r = this.probeFixpoint(f.depth === 0 ? 10 : 3);
if (r === 'solved') return true;
if (r === 'fail') { this.undoTo(f.mark0); stack.pop(); continue; }
if (this.unknowns === 0) return true;
if (work > this.budget) return false;
let bestIdx = -1, bestScore = -1;
for (let idx = 0; idx < this.grid.length; idx++) {
if (this.grid[idx] !== UNK) continue;
const s = this.impact[idx] * (0.9 + this.rng() * 0.2);
if (s > bestScore) { bestScore = s; bestIdx = idx; }
}
if (bestIdx < 0) { this.undoTo(f.mark0); stack.pop(); continue; }
f.branch = bestIdx;
const first = this.phase ? this.phase[bestIdx] : (this.cellOdds(bestIdx) >= 0 ? FIL : EMP);
f.values = [first, first === FIL ? EMP : FIL];
f.next = 0;
f.mark = this.trail.length;
f.state = 'try';
}
if (f.state === 'try') {
if (f.next < 2) {
this.undoTo(f.mark);
this.setCell(f.branch, f.values[f.next++]);
stack.push({ mark0: f.mark, mark: f.mark, state: 'enter', branch: -1, values: null, next: 0, depth: f.depth + 1 });
} else {
this.undoTo(f.mark0);
stack.pop();
}
}
if (work > this.budget) return false;
}
return false;
}
}
const INF = 1e9;
function lineTables(runs, n, costF, costE, T) {
const k = runs.length, W = k + 1;
const { A, B, prefF } = T;
prefF[0] = 0;
for (let i = 0; i < n; i++) prefF[i + 1] = prefF[i] + costF[i];
const segF = (s, len) => prefF[s + len] - prefF[s];
A.fill(INF, 0, (n + 1) * W); B.fill(INF, 0, (n + 1) * W);
A[0] = 0;
for (let i = 1; i <= n; i++) {
const ao = i * W, po = (i - 1) * W, ce = costE[i - 1];
for (let j = 0; j <= k; j++) {
let v = A[po + j] + ce;
if (j >= 1) {
const s = i - 1 - runs[j - 1];
if (s >= 0) { const cand = A[s * W + j - 1] + segF(s, runs[j - 1]) + ce; if (cand < v) v = cand; }
}
A[ao + j] = v;
}
}
B[n * W + k] = 0;
for (let i = n - 1; i >= 0; i--) {
const bo = i * W;
for (let j = k; j >= 0; j--) {
let v = costE[i] + B[bo + W + j];
if (j < k) {
const m = i + runs[j];
if (m <= n) {
let suf;
if (m === n) suf = j === k - 1 ? 0 : INF;
else suf = costE[m] + B[(m + 1) * W + j + 1];
const cand = segF(i, runs[j]) + suf;
if (cand < v) v = cand;
}
}
B[bo + j] = v;
}
}
return B[0];
}
function forcedCost(runs, n, costF, costE, T, i, v) {
const k = runs.length, W = k + 1;
const { A, B, prefF } = T;
const segF = (s, len) => prefF[s + len] - prefF[s];
if (v === EMP) {
if (costE[i] >= INF) return INF;
let best = INF;
for (let j = 0; j <= k; j++) {
let a = A[i * W + j];
if (j >= 1) {
const s = i - runs[j - 1];
if (s >= 0) { const cand = A[s * W + j - 1] + segF(s, runs[j - 1]); if (cand < a) a = cand; }
}
const tot = a + costE[i] + B[(i + 1) * W + j];
if (tot < best) best = tot;
}
return best;
}
if (costF[i] >= INF) return INF;
let best = INF;
for (let j = 0; j < k; j++) {
const r = runs[j];
for (let s = Math.max(0, i - r + 1); s <= Math.min(i, n - r); s++) {
const a = A[s * W + j];
if (a >= INF) continue;
const m = s + r;
let suf;
if (m === n) suf = j === k - 1 ? 0 : INF;
else suf = costE[m] + B[(m + 1) * W + j + 1];
const tot = a + segF(s, r) + suf;
if (tot < best) best = tot;
}
}
return best;
}
function basePropagate(p) {
const lines = [];
for (let y = 0; y < p.H; y++) lines.push(makeLine(p.rows[y], p.W));
for (let x = 0; x < p.W; x++) lines.push(makeLine(p.cols[x], p.H));
const grid = new Int8Array(p.W * p.H);
const queue = []; const inQ = new Uint8Array(p.H + p.W);
const enq = (li) => { if (!inQ[li]) { inQ[li] = 1; queue.push(li); } };
for (let li = 0; li < p.H + p.W; li++) enq(li);
const offOf = (li) => (li < p.H ? li * p.W : li - p.H);
const stOf = (li) => (li < p.H ? 1 : p.W);
let head = 0;
while (head < queue.length) {
const li = queue[head++]; inQ[li] = 0;
const L = lines[li];
if (!lineDP(L, grid, offOf(li), stOf(li))) break;
const off = offOf(li), st = stOf(li);
for (let i = 0; i < L.n; i++) {
if (grid[off + i * st] !== UNK) continue;
if (L.margF[i] === 0) { grid[off + i * st] = EMP; enq(li < p.H ? p.H + i : i); }
else if (L.margE[i] === 0) { grid[off + i * st] = FIL; enq(li < p.H ? p.H + i : i); }
}
}
const phase = new Int8Array(p.W * p.H);
const act = new Float64Array(p.W * p.H);
for (let idx = 0; idx < p.W * p.H; idx++) {
const y = (idx / p.W) | 0, x = idx % p.W;
const R = lines[y], C = lines[p.H + x];
const odds = Math.log((R.margF[x] + 1) / (R.margE[x] + 1)) + Math.log((C.margF[y] + 1) / (C.margE[y] + 1));
phase[idx] = odds >= 0 ? 1 : 0;
act[idx] = Math.min(R.margF[x], R.margE[x]) / (R.margF[x] + R.margE[x] + 1e-9) + Math.min(C.margF[y], C.margE[y]) / (C.margF[y] + C.margE[y] + 1e-9);
}
return { grid, lines, phase, act };
}
function anneal(p, base, maxMoves, seed, budgetCap) {
const { W, H } = p;
const fixed = base.grid;
const rng = mulberry32(seed);
const grid = new Int8Array(W * H);
const mkT = () => ({ A: new Float64Array(71 * 40), B: new Float64Array(71 * 40), prefF: new Float64Array(72), costF: new Float64Array(70), costE: new Float64Array(70), cost: 0, stale: true });
const rowT = Array.from({ length: H }, mkT);
const colT = Array.from({ length: W }, mkT);
const tabu = new Int32Array(W * H).fill(-1e9);
const fillCosts = (T, off, st, n) => {
for (let i = 0; i < n; i++) {
const idx = off + i * st;
const g = grid[idx];
if (fixed[idx] !== UNK) { T.costF[i] = g === FIL ? 0 : INF; T.costE[i] = g === EMP ? 0 : INF; }
else { T.costF[i] = g === FIL ? 0 : 1; T.costE[i] = g === EMP ? 0 : 1; }
}
};
const refresh = (isRow, li) => {
const T = isRow ? rowT[li] : colT[li];
if (!T.stale) return T.cost;
const off = isRow ? li * W : li, st = isRow ? 1 : W, n = isRow ? W : H;
fillCosts(T, off, st, n);
T.cost = lineTables(isRow ? p.rows[li] : p.cols[li], n, T.costF, T.costE, T);
T.stale = false;
return T.cost;
};
const totalCost = () => { let t = 0; for (let y = 0; y < H; y++) t += refresh(true, y); for (let x = 0; x < W; x++) t += refresh(false, x); return t; };
const fill = (randomize) => {
for (let idx = 0; idx < W * H; idx++) {
if (fixed[idx] !== UNK) { grid[idx] = fixed[idx]; continue; }
const y = (idx / W) | 0, x = idx % W;
const R = base.lines[y], C = base.lines[H + x];
const odds = Math.log((R.margF[x] + 1) / (R.margE[x] + 1)) + Math.log((C.margF[y] + 1) / (C.margE[y] + 1));
grid[idx] = randomize ? (rng() < 1 / (1 + Math.exp(-odds)) ? FIL : EMP) : (odds >= 0 ? FIL : EMP);
}
for (const T of rowT) T.stale = true;
for (const T of colT) T.stale = true;
};
fill(false);
let total = totalCost();
let best = total, bestGrid = grid.slice();
let moves = 0, sinceBest = 0, perturb = 0.01;
let T = 2.2;
const NL = H + W;
const viol = [], violPos = new Int32Array(NL).fill(-1);
const violSet = (li, on) => {
if (on && violPos[li] < 0) { violPos[li] = viol.length; viol.push(li); }
else if (!on && violPos[li] >= 0) { const p0 = violPos[li], last = viol[viol.length - 1]; viol[p0] = last; violPos[last] = p0; viol.pop(); violPos[li] = -1; }
};
const rebuildViol = () => { viol.length = 0; violPos.fill(-1); for (let y = 0; y < H; y++) if (rowT[y].cost > 0) violSet(y, true); for (let x = 0; x < W; x++) if (colT[x].cost > 0) violSet(H + x, true); };
rebuildViol();
while (moves < maxMoves && total > 0) {
if ((moves & 511) === 0 && work > budgetCap) break;
if (!viol.length) break;
const li = viol[(rng() * viol.length) | 0];
const isRow = li < H;
const lineIdx = isRow ? li : li - H;
const runs = isRow ? p.rows[lineIdx] : p.cols[lineIdx];
const n = isRow ? W : H;
const Tt = isRow ? rowT[lineIdx] : colT[lineIdx];
refresh(isRow, lineIdx);
let bestI = -1, bestDL = Infinity;
const cands = [];
for (let i = 0; i < n; i++) {
const idx = isRow ? lineIdx * W + i : i * W + lineIdx;
if (fixed[idx] !== UNK) continue;
const opp = grid[idx] === FIL ? EMP : FIL;
const dl = forcedCost(runs, n, Tt.costF, Tt.costE, Tt, i, opp) - Tt.cost;
if (dl < bestDL) { bestDL = dl; bestI = i; cands.length = 0; cands.push(i); }
else if (dl === bestDL) cands.push(i);
}
if (bestI < 0) break;
let pickI;
if (rng() < (T > 0.5 ? 0.08 : 0.02)) {
const opts = [];
for (let i = 0; i < n; i++) { const idx = isRow ? lineIdx * W + i : i * W + lineIdx; if (fixed[idx] === UNK) opts.push(i); }
pickI = opts[(rng() * opts.length) | 0];
} else pickI = cands[(rng() * cands.length) | 0];
const idx = isRow ? lineIdx * W + pickI : pickI * W + lineIdx;
const y = (idx / W) | 0, x = idx % W;
const opp = grid[idx] === FIL ? EMP : FIL;
const dLine = forcedCost(runs, n, Tt.costF, Tt.costE, Tt, pickI, opp) - Tt.cost;
const pRuns = isRow ? p.cols[x] : p.rows[y];
const pN = isRow ? H : W;
const pT = isRow ? colT[x] : rowT[y];
refresh(!isRow, isRow ? x : y);
const dPerp = forcedCost(pRuns, pN, pT.costF, pT.costE, pT, isRow ? y : x, opp) - pT.cost;
const delta = dLine + dPerp - 2;
const isTabu = moves - tabu[idx] < 30 && total + delta >= best;
if (!isTabu && (delta <= 0 || rng() < Math.exp(-delta / T))) {
grid[idx] = opp;
tabu[idx] = moves;
total += delta;
Tt.cost += dLine - 1; pT.cost += dPerp - 1;
Tt.stale = true; pT.stale = true;
violSet(y, rowT[y].cost > 0);
violSet(H + x, colT[x].cost > 0);
if ((moves & 4095) === 0) { total = totalCost(); rebuildViol(); }
}
moves++;
work += 3;
T = Math.max(0.03, T * 0.999985);
if (total < best) { best = total; bestGrid = grid.slice(); sinceBest = 0; perturb = 0.01; } else sinceBest++;
if (sinceBest > 25000) {
grid.set(bestGrid);
for (const TT of rowT) TT.stale = true;
for (const TT of colT) TT.stale = true;
total = totalCost();
const flips = Math.max(10, (W * H * perturb) | 0);
for (let f = 0; f < flips; f++) {
const idx2 = (rng() * W * H) | 0;
if (fixed[idx2] !== UNK) continue;
grid[idx2] = grid[idx2] === FIL ? EMP : FIL;
}
for (const TT of rowT) TT.stale = true;
for (const TT of colT) TT.stale = true;
total = totalCost();
rebuildViol();
if (total < best) { best = total; bestGrid = grid.slice(); }
perturb = Math.min(0.08, perturb * 1.6);
T = 1.2 + rng() * 0.8;
sinceBest = 0;
}
}
return { grid: bestGrid, best, moves };
}
class CDCL {
constructor(p, budget, initPhase, initAct) {
this.W = p.W; this.H = p.H; this.N = p.W * p.H; this.budget = budget;
this.lines = [];
for (let y = 0; y < p.H; y++) this.lines.push(makeLine(p.rows[y], p.W));
for (let x = 0; x < p.W; x++) this.lines.push(makeLine(p.cols[x], p.H));
this.grid = new Int8Array(this.N);
this.val = new Array(this.N).fill(-1);
this.level = new Array(this.N).fill(0);
this.reason = new Array(this.N).fill(null);
this.atime = new Array(this.N).fill(0);
this.phase = Array.from(initPhase);
this.activity = Array.from(initAct);
this.pvars = new Map();
this.numVars = this.N;
this.cellUnknowns = this.N;
this.varInc = 1;
this.trail = [];
this.qhead = 0;
this.dl = 0;
this.clauses = [];
this.watchers = Array.from({ length: this.N * 2 }, () => []);
this.lineQ = [];
this.inQ = new Uint8Array(p.H + p.W);
for (let li = 0; li < p.H + p.W; li++) this.enqueueLine(li);
this.conflicts = 0; this.decisions = 0; this.props = 0; this.restarts = 0;
this.seen = new Array(this.N).fill(0);
this.seen2 = new Array(this.N).fill(0);
this.heap = [];
for (let v = 0; v < this.N; v++) this.heapPush(v);
this.claInc = 1;
this.lbdSum = 0; this.lbdRecent = [];
this.cache = new Map();
this.reasonCache = new Map();
this.conflictCache = new Map();
this.scratchLines = this.lines.map((L) => makeLine(L.runs, L.n));
this.tmpPat = new Int8Array(71);
this.lineHash = new Uint32Array(p.H + p.W);
}
enqueueLine(li) { if (!this.inQ[li]) { this.inQ[li] = 1; this.lineQ.push(li); } }
offOf(li) { return li < this.H ? li * this.W : li - this.H; }
strideOf(li) { return li < this.H ? 1 : this.W; }
cellAt(li, i) { return li < this.H ? li * this.W + i : i * this.W + (li - this.H); }
litVal(lit) { const v = this.val[lit >> 1]; if (v < 0) return -1; return (lit & 1) === 0 ? v : 1 - v; }
heapLess(a, b) { const d = this.activity[a] - this.activity[b]; return d !== 0 ? d < 0 : a > b; }
heapPush(v) {
const h = this.heap;
h.push(v);
let i = h.length - 1;
while (i > 0) { const par = (i - 1) >> 1; if (this.heapLess(h[par], h[i])) { const t = h[par]; h[par] = h[i]; h[i] = t; i = par; } else break; }
}
heapPop() {
const h = this.heap;
const top = h[0];
const last = h.pop();
if (h.length) {
h[0] = last;
let i = 0;
for (;;) {
let l = i * 2 + 1, r = l + 1, m = i;
if (l < h.length && this.heapLess(h[m], h[l])) m = l;
if (r < h.length && this.heapLess(h[m], h[r])) m = r;
if (m === i) break;
const t = h[m]; h[m] = h[i]; h[i] = t; i = m;
}
}
return top;
}
bump(v) {
this.activity[v] += this.varInc;
if (this.activity[v] > 1e100) { for (let i = 0; i < this.numVars; i++) this.activity[i] *= 1e-100; this.varInc *= 1e-100; }
}
mixHash(i, v) { return (Math.imul(i + 1, 0x9e3779b1) ^ Math.imul(v + 1, 0x85ebca6b)) >>> 0; }
getPVar(li, j, s) {
const key = (li * 64 + j) * 128 + s;
let v = this.pvars.get(key);
if (v !== undefined) return v;
v = this.numVars++;
this.pvars.set(key, v);
this.val.push(-1); this.level.push(0); this.reason.push(null); this.atime.push(0);
this.phase.push(1); this.activity.push(0); this.seen.push(0); this.seen2.push(0);
this.watchers.push([], []);
const L = this.lines[li], r = L.runs[j], n = L.n;
const negP = v * 2 + 1;
const add = (lits) => {
const cid = this.addClause(lits, 0);
if (this.lastUnit >= 0) {
const u = this.lastUnit;
this.assign(u >> 1, (u & 1) === 0 ? 1 : 0, { type: 'clause', id: cid });
}
};
for (let t = s; t < s + r; t++) add([negP, this.cellAt(li, t) * 2]);
if (s > 0) add([negP, this.cellAt(li, s - 1) * 2 + 1]);
if (s + r < n) add([negP, this.cellAt(li, s + r) * 2 + 1]);
const notAt = [v * 2];
for (let t = s; t < s + r; t++) notAt.push(this.cellAt(li, t) * 2 + 1);
if (s > 0) notAt.push(this.cellAt(li, s - 1) * 2);
if (s + r < n) notAt.push(this.cellAt(li, s + r) * 2);
add(notAt);
return v;
}
assign(v, value, reason, atime) {
this.val[v] = value;
this.level[v] = this.dl;
this.reason[v] = reason;
this.atime[v] = atime === undefined ? this.trail.length : atime;
this.phase[v] = value;
this.trail.push(v * 2 + (value === 1 ? 0 : 1));
if (v < this.N) {
this.cellUnknowns--;
this.grid[v] = value === 1 ? FIL : EMP;
const y = (v / this.W) | 0, x = v % this.W;
this.lineHash[y] ^= this.mixHash(x, value);
this.lineHash[this.H + x] ^= this.mixHash(y, value);
this.enqueueLine(y);
this.enqueueLine(this.H + x);
}
}
unassign(v) {
const value = this.val[v];
this.val[v] = -1;
this.reason[v] = null;
if (v < this.N) {
this.cellUnknowns++;
this.grid[v] = UNK;
const y = (v / this.W) | 0, x = v % this.W;
this.lineHash[y] ^= this.mixHash(x, value);
this.lineHash[this.H + x] ^= this.mixHash(y, value);
this.heapPush(v);
this.enqueueLine(y);
this.enqueueLine(this.H + x);
}
}
dp(li) {
const L = this.lines[li];
const off = this.offOf(li), st = this.strideOf(li);
const key = li * 4294967296 + this.lineHash[li];
const hit = this.cache.get(key);
if (hit) {
let same = true;
for (let i = 0; i < L.n; i++) if (hit.pat[i] !== this.grid[off + i * st]) { same = false; break; }
if (same) {
work += 0.08;
L.placements = hit.p; L.unknowns = hit.u; L.starts = hit.starts;
L.margF.set(hit.f); L.margE.set(hit.e);
return hit.ok;
}
}
const ok = lineDP(L, this.grid, off, st);
if (this.cache.size > 40000) this.cache.clear();
const pat = new Int8Array(L.n);
for (let i = 0; i < L.n; i++) pat[i] = this.grid[off + i * st];
this.cache.set(key, { ok, p: L.placements, u: L.unknowns, f: L.margF.slice(), e: L.margE.slice(), starts: L.starts, pat });
return ok;
}
addClause(lits, lbd) {
let w = 0;
for (let i = 0; i < lits.length && w < 2; i++) {
if (this.litVal(lits[i]) !== 0) { const t = lits[w]; lits[w] = lits[i]; lits[i] = t; w++; }
}
this.lastUnit = (w === 1 && this.litVal(lits[0]) === -1) ? lits[0] : -1;
const id = this.clauses.length;
this.clauses.push({ lits: Int32Array.from(lits), lbd, deleted: false, act: 0 });
this.watchers[lits[0] ^ 1].push(id);
if (lits.length > 1) this.watchers[lits[1] ^ 1].push(id);
return id;
}
propagateClauses() {
while (this.qhead < this.trail.length) {
const p = this.trail[this.qhead++];
const ws = this.watchers[p];
let i = 0, j = 0;
while (i < ws.length) {
const cid = ws[i];
const cl = this.clauses[cid];
if (cl.deleted) { i++; continue; }
const lits = cl.lits;
if (lits.length === 1) {
if (this.litVal(lits[0]) === 0) {
while (i < ws.length) ws[j++] = ws[i++];
ws.length = j;
return cid;
}
ws[j++] = cid; i++; continue;
}
if (lits[0] === (p ^ 1)) { lits[0] = lits[1]; lits[1] = p ^ 1; }
if (this.litVal(lits[0]) === 1) { ws[j++] = cid; i++; continue; }
let found = false;
for (let k = 2; k < lits.length; k++) {
if (this.litVal(lits[k]) !== 0) {
const t = lits[1]; lits[1] = lits[k]; lits[k] = t;
this.watchers[lits[1] ^ 1].push(cid);
found = true;
break;
}
}
if (found) { i++; continue; }
ws[j++] = cid; i++;
const v0 = this.litVal(lits[0]);
if (v0 === 0) {
while (i < ws.length) ws[j++] = ws[i++];
ws.length = j;
return cid;
}
this.props++;
work += 0.02;
const v = lits[0] >> 1;
this.assign(v, (lits[0] & 1) === 0 ? 1 : 0, { type: 'clause', id: cid });
}
ws.length = j;
}
return -1;
}
propagateLines() {
let head = 0;
while (head < this.lineQ.length) {
const li = this.lineQ[head++]; this.inQ[li] = 0;
const L = this.lines[li];
const batchTime = this.trail.length;
const batchHash = this.lineHash[li];
if (!this.dp(li)) {
this.lineQ.length = 0; this.inQ.fill(0);
return this.lineConflictLits(li);
}
const off = this.offOf(li), st = this.strideOf(li);
for (let i = 0; i < L.n; i++) {
const idx = off + i * st;
if (this.grid[idx] !== UNK) continue;
if (L.margF[i] === 0) {
if (L.margE[i] === 0) { this.lineQ.length = 0; this.inQ.fill(0); return this.lineConflictLits(li); }
this.assign(idx, 0, { type: 'line', li, time: batchTime, hash: batchHash }, batchTime);
} else if (L.margE[i] === 0) {
this.assign(idx, 1, { type: 'line', li, time: batchTime, hash: batchHash }, batchTime);
}
}
if (work > this.budget) { this.lineQ.length = 0; this.inQ.fill(0); return 'budget'; }
}
this.lineQ.length = 0;
return null;
}
testForces(li, subset, v) {
const L = this.scratchLines[li];
const pat = this.tmpPat;
pat.fill(UNK, 0, L.n);
let hash = 0;
for (const u of subset) {
const pos = li < this.H ? u % this.W : (u / this.W) | 0;
pat[pos] = this.val[u] === 1 ? FIL : EMP;
hash ^= this.mixHash(pos, this.val[u]);
}
const key = li * 4294967296 + hash;
const hit = this.cache.get(key);
let ok, canF, canE;
if (hit) {
let same = true;
for (let i = 0; i < L.n; i++) if (hit.pat[i] !== pat[i]) { same = false; break; }
if (same) { ok = hit.ok; canF = hit.f; canE = hit.e; work += 0.08; }
}
if (ok === undefined) {
ok = lineDP(L, pat, 0, 1);
if (this.cache.size > 40000) this.cache.clear();
this.cache.set(key, { ok, p: L.placements, u: L.unknowns, f: L.margF.slice(), e: L.margE.slice(), starts: L.starts, pat: pat.slice(0, L.n) });
canF = L.margF; canE = L.margE;
}
if (!ok) return true;
const pos = li < this.H ? v % this.W : (v / this.W) | 0;
return this.val[v] === 1 ? canE[pos] === 0 : canF[pos] === 0;
}
testConflict(li, subset) {
const L = this.scratchLines[li];
const pat = this.tmpPat;
pat.fill(UNK, 0, L.n);
let hash = 0;
for (const u of subset) {
const pos = li < this.H ? u % this.W : (u / this.W) | 0;
pat[pos] = this.val[u] === 1 ? FIL : EMP;
hash ^= this.mixHash(pos, this.val[u]);
}
const key = li * 4294967296 + hash;
const hit = this.cache.get(key);
if (hit) {
let same = true;
for (let i = 0; i < L.n; i++) if (hit.pat[i] !== pat[i]) { same = false; break; }
if (same) { work += 0.08; return !hit.ok; }
}
const ok = lineDP(L, pat, 0, 1);
if (this.cache.size > 40000) this.cache.clear();
this.cache.set(key, { ok, p: L.placements, u: L.unknowns, f: L.margF.slice(), e: L.margE.slice(), starts: L.starts, pat: pat.slice(0, L.n) });
return !ok;
}
truncateSet(vars, testFn) {
if (vars.length <= 16) return vars;
const sorted = [...vars].sort((a, b) => this.activity[b] - this.activity[a]);
for (const cap of [10, 16, 24, 36]) {
if (cap >= vars.length) break;
const sub = sorted.slice(0, cap);
if (testFn(sub)) return sub;
}
return vars;
}
linePattern(li, timeLimit) {
const L = this.lines[li];
const pat = new Int8Array(L.n);
for (let i = 0; i < L.n; i++) {
const u = this.cellAt(li, i);
pat[i] = this.val[u] >= 0 && (timeLimit === undefined || this.atime[u] < timeLimit) ? this.grid[u] : UNK;
}
return pat;
}
lineConflictLits(li) {
const key = li * 4294967296 + this.lineHash[li];
const pat = this.linePattern(li);
const hit = this.conflictCache.get(key);
if (hit) {
let same = true;
for (let i = 0; i < pat.length; i++) if (hit.pat[i] !== pat[i]) { same = false; break; }
if (same) return hit.lits;
}
const L = this.lines[li];
const vars = [];
for (let i = 0; i < L.n; i++) {
const idx = this.cellAt(li, i);
if (this.val[idx] >= 0) vars.push(idx);
}
const sub = this.truncateSet(vars, (s) => this.testConflict(li, s));
const out = sub.map((idx) => idx * 2 + (this.val[idx] === 1 ? 1 : 0));
if (this.conflictCache.size > 30000) this.conflictCache.clear();
this.conflictCache.set(key, { pat, lits: out });
return out;
}
reasonLits(v) {
const r = this.reason[v];
if (r.type === 'clause') { this.clauses[r.id].act += this.claInc; return this.clauses[r.id].lits; }
const key = (r.li * 4294967296 + r.hash) * 8192 + v;
const pat = this.linePattern(r.li, r.time);
const hit = this.reasonCache.get(key);
if (hit) {
let same = true;
for (let i = 0; i < pat.length; i++) if (hit.pat[i] !== pat[i]) { same = false; break; }
if (same) return hit.lits;
}
const L = this.lines[r.li];
const vars = [];
for (let i = 0; i < L.n; i++) {
const u = this.cellAt(r.li, i);
if (u !== v && this.val[u] >= 0 && this.atime[u] < r.time) vars.push(u);
}
const sub = this.truncateSet(vars, (s) => this.testForces(r.li, s, v));
const out = [v * 2 + (this.val[v] === 1 ? 0 : 1), ...sub.map((u) => u * 2 + (this.val[u] === 1 ? 1 : 0))];
if (this.reasonCache.size > 30000) this.reasonCache.clear();
this.reasonCache.set(key, { pat, lits: out });
return out;
}
propagate() {
for (;;) {
const cid = this.propagateClauses();
if (cid >= 0) return { type: 'clause', id: cid };
const lc = this.propagateLines();
if (lc === 'budget') return 'budget';
if (lc) return { type: 'lits', lits: lc };
if (this.qhead >= this.trail.length && this.lineQ.length === 0) return null;
if (work > this.budget) return 'budget';
}
}
litRedundant(lit) {
const stack = [lit >> 1];
const touched = [];
let ok = true;
while (stack.length) {
const v = stack.pop();
if (!this.reason[v]) { ok = false; break; }
const r = this.reasonLits(v);
for (let j = 1; j < r.length; j++) {
const u = r[j] >> 1;
if (this.level[u] === 0 || this.seen[u]) continue;
if (!this.reason[u] || this.seen2[u] === 2) { ok = false; break; }
if (this.seen2[u] === 0) { this.seen2[u] = 1; touched.push(u); stack.push(u); }
}
if (!ok) break;
}
for (const u of touched) this.seen2[u] = ok ? 2 : 0;
return ok;
}
analyze(conflict) {
const learnt = [0];
let pathC = 0;
let p = -1;
let idx = this.trail.length - 1;
let clause = conflict.type === 'clause' ? this.clauses[conflict.id].lits : conflict.lits;
if (conflict.type === 'clause') this.clauses[conflict.id].act += this.claInc;
do {
const start = p === -1 ? 0 : 1;
for (let j = start; j < clause.length; j++) {
const lit = clause[j];
const v = lit >> 1;
if (!this.seen[v] && this.level[v] > 0) {
this.seen[v] = 1;
this.bump(v);
if (this.level[v] >= this.dl) pathC++;
else learnt.push(lit);
}
}
while (idx >= 0 && !this.seen[this.trail[idx] >> 1]) idx--;
p = this.trail[idx--];
this.seen[p >> 1] = 0;
pathC--;
if (pathC > 0) clause = this.reasonLits(p >> 1);
} while (pathC > 0);
learnt[0] = p ^ 1;
this.seen2.fill(0);
const minLearnt = [learnt[0]];
for (let i = 1; i < learnt.length; i++) this.seen[learnt[i] >> 1] = 1;
for (let i = 1; i < learnt.length; i++) {
if (!this.litRedundant(learnt[i])) minLearnt.push(learnt[i]);
}
for (let i = 1; i < learnt.length; i++) this.seen[learnt[i] >> 1] = 0;
let backLevel = 0;
for (let i = 1; i < minLearnt.length; i++) backLevel = Math.max(backLevel, this.level[minLearnt[i] >> 1]);
if (minLearnt.length > 1) {
let mi = 1;
for (let i = 2; i < minLearnt.length; i++) if (this.level[minLearnt[i] >> 1] > this.level[minLearnt[mi] >> 1]) mi = i;
const t = minLearnt[1]; minLearnt[1] = minLearnt[mi]; minLearnt[mi] = t;
}
const lv = new Set();
for (const lit of minLearnt) lv.add(this.level[lit >> 1]);
return { learnt: minLearnt, backLevel, lbd: lv.size };
}
backjump(level) {
while (this.trail.length && this.level[this.trail[this.trail.length - 1] >> 1] > level) {
const lit = this.trail.pop();
this.unassign(lit >> 1);
}
this.dl = level;
this.qhead = this.trail.length;
}
reduceDB() {
if (this.clauses.length < 10000) return;
const locked = new Set();
for (const lit of this.trail) {
const r = this.reason[lit >> 1];
if (r && r.type === 'clause') locked.add(r.id);
}
const cand = [];
for (let id = 0; id < this.clauses.length; id++) {
const c = this.clauses[id];
if (!c.deleted && !locked.has(id) && c.lbd > 2) cand.push({ id, lbd: c.lbd, len: c.lits.length, act: c.act });
}
cand.sort((a, b) => (b.lbd - a.lbd) || (a.act - b.act) || (b.len - a.len) || (b.id - a.id));
const del = Math.floor(cand.length / 2);
for (let i = 0; i < del; i++) this.clauses[cand[i].id].deleted = true;
}
allCellsAssigned() { return this.cellUnknowns === 0; }
decide() {
const candLines = [];
for (let li = 0; li < this.H + this.W; li++) if (this.lines[li].unknowns > 0) candLines.push(li);
candLines.sort((a, b) => (this.lines[a].unknowns - this.lines[b].unknowns) || (a - b));
let best = null;
for (const li of candLines.slice(0, 8)) {
const L = this.lines[li];
this.dp(li);
for (let j = 0; j < L.k; j++) {
const starts = L.starts[j] || [];
if (starts.length < 2) continue;
const viable = [];
for (const s of starts) {
const pv = this.pvars.get((li * 64 + j) * 128 + s);
if (pv === undefined || this.val[pv] !== 0) viable.push(s);
}
if (!viable.length) continue;
if (!best || viable.length < best.viable.length) best = { li, j, viable };
}
if (best && best.viable.length === 2) break;
}
if (best) {
const { li, j, viable } = best;
const L = this.lines[li], r = L.runs[j];
let bestS = viable[0], bestScore = -Infinity;
for (const s of viable) {
let score = 0;
for (let t = s; t < s + r; t++) score += this.phase[this.cellAt(li, t)] === 1 ? 1 : -1;
if (s > 0) score += this.phase[this.cellAt(li, s - 1)] === 0 ? 1 : -1;
if (s + r < L.n) score += this.phase[this.cellAt(li, s + r)] === 0 ? 1 : -1;
if (score > bestScore) { bestScore = score; bestS = s; }
}
const v = this.getPVar(li, j, bestS);
if (this.val[v] < 0) return v;
}
while (this.heap.length) {
const cand = this.heapPop();
if (this.val[cand] < 0) return cand;
}
return -1;
}
luby(i) {
let k = 1;
while ((1 << k) - 1 < i + 1) k++;
if (i + 1 === (1 << k) - 1) return 1 << (k - 1);
return this.luby(i - ((1 << (k - 1)) - 1));
}
solve() {
let confl = this.propagate();
if (confl) return false;
let restartBase = 0;
let lubyIdx = 0;
let conflictsAtRestart = this.luby(lubyIdx++) * 250;
for (;;) {
confl = this.propagate();
if (confl === 'budget') return false;
if (confl) {
this.conflicts++;
work += 40;
if (this.dl === 0) return false;
const { learnt, backLevel, lbd } = this.analyze(confl);
this.backjump(backLevel);
const cid = this.addClause(learnt, lbd);
this.assign(learnt[0] >> 1, (learnt[0] & 1) === 0 ? 1 : 0, { type: 'clause', id: cid });
this.varInc *= 1 / 0.95;
this.claInc *= 1 / 0.999;
if (this.claInc > 1e20) { for (const c of this.clauses) c.act *= 1e-20; this.claInc *= 1e-20; }
this.lbdSum += lbd;
this.lbdRecent.push(lbd);
if (this.lbdRecent.length > 100) this.lbdRecent.shift();
if (this.conflicts % 2000 === 0) this.reduceDB();
const sinceRestart = this.conflicts - restartBase;
let doRestart = false;
if (sinceRestart >= 100 && this.lbdRecent.length >= 100) {
const recentAvg = this.lbdRecent.reduce((a, b) => a + b, 0) / 100;
const globalAvg = this.lbdSum / this.conflicts;
if (recentAvg > globalAvg * 1.15) doRestart = true;
}
if (sinceRestart >= conflictsAtRestart) doRestart = true;
if (doRestart) {
this.backjump(0);
this.restarts++;
restartBase = this.conflicts;
conflictsAtRestart = this.luby(lubyIdx++) * 250;
}
} else {
if (this.allCellsAssigned()) return true;
const dv = this.decide();
if (dv < 0) return this.allCellsAssigned();
this.dl++;
this.decisions++;
this.assign(dv, dv < this.N ? this.phase[dv] : 1, null);
}
if (work > this.budget) return false;
}
}
}
function parsePuzzle(text) {
const ls = text.trim().split('\n');
const [W, H] = ls[0].trim().split(/\s+/).map(Number);
const clue = (l) => (l.trim() === '0' ? [] : l.trim().split(/\s+/).map(Number));
return { W, H, rows: ls.slice(1, 1 + H).map(clue), cols: ls.slice(1 + H, 1 + H + W).map(clue) };
}
function hashText(s) {
let h = 2166136261;
for (let i = 0; i < s.length; i++) { h ^= s.charCodeAt(i); h = Math.imul(h, 16777619); }
return h >>> 0;
}
const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
const writeOut = (p, grid) => {
const rows = [];
for (let y = 0; y < p.H; y++) {
let s = '';
for (let x = 0; x < p.W; x++) s += grid[y * p.W + x] === FIL ? '#' : '.';
rows.push(s);
}
mkdirSync(join(O, p.id), { recursive: true });
writeFileSync(join(O, p.id, 'solution.txt'), rows.join('\n') + '\n');
};
const puzzles = [];
for (const id of readdirSync(I).sort()) {
try {
const text = readFileSync(join(I, id, 'puzzle.txt'), 'utf8');
const p = { id, seed: hashText(text), ...parsePuzzle(text) };
if (!(p.W > 0 && p.H > 0 && p.rows.length === p.H && p.cols.length === p.W)) continue;
puzzles.push(p);
writeOut(p, new Int8Array(p.W * p.H).fill(EMP));
} catch { continue; }
}
const GLOBAL_BUDGET = 1000000;
const results = new Map();
const byArea = [...puzzles].sort((a, b) => a.W * a.H - b.W * b.H);
const bases = new Map();
for (const p of puzzles) bases.set(p.id, basePropagate(p));
for (let attempt = 0; attempt < 2; attempt++) {
for (const p of byArea) {
if (results.get(p.id)?.solved) continue;
if (work > GLOBAL_BUDGET) break;
const area = p.W * p.H;
if (attempt === 1 && area >= 3600) continue;
const slice = attempt === 0 ? (area >= 3600 ? 12000 : area * 8) : area * 25;
const budget = Math.min(GLOBAL_BUDGET, work + slice);
const w0 = work;
const s = new ProbeSolver(p, budget, mulberry32(p.seed + attempt * 2654435761));
const solved = s.solve();
if (solved) { results.set(p.id, { grid: s.grid, solved: true }); writeOut(p, s.grid); }
else if (!results.has(p.id)) results.set(p.id, { grid: s.grid, solved: false });
}
}
const runCombo = (p, round) => {
const base = bases.get(p.id);
const w0 = work;
let phase = base.phase;
const area = p.W * p.H;
if (area >= 1200) {
const moves = area >= 3600 ? 20000 : 120000;
const sa = anneal(p, base, moves, (p.seed ^ 0x5a5a5a5a) + round * 7919, GLOBAL_BUDGET);
if (sa.best === 0) { results.set(p.id, { grid: sa.grid, solved: true }); writeOut(p, sa.grid); return; }
phase = new Int8Array(area);
for (let i = 0; i < area; i++) phase[i] = sa.grid[i] === FIL ? 1 : 0;
}
if (work >= GLOBAL_BUDGET) return;
const remaining = GLOBAL_BUDGET - work;
const unsolved = byArea.filter((q) => !results.get(q.id)?.solved);
const slice = area >= 3600 ? Math.min(120000, Math.max(50000, remaining / Math.max(1, unsolved.length))) : 260000;
const budget = Math.min(GLOBAL_BUDGET, work + slice);
const s = new CDCL(p, budget, phase, base.act);
const solved = s.solve();
if (solved) { results.set(p.id, { grid: s.grid, solved: true }); writeOut(p, s.grid); }
};
for (const p of byArea) {
if (results.get(p.id)?.solved) continue;
if (work > GLOBAL_BUDGET) break;
runCombo(p, 0);
}
for (const p of byArea) {
if (results.get(p.id)?.solved) continue;
if (work > GLOBAL_BUDGET) break;
runCombo(p, 1);
}
for (const p of puzzles) {
let r = results.get(p.id);
if (!r) r = { grid: bases.get(p.id).grid, solved: false };
writeOut(p, r.grid);
}
