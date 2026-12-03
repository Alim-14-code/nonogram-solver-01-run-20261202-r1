// Nonogram solver: DP line propagation to a fixed point + backtracking search.
// Original design: for each row/column a forward/backward DP over block
// placements (counts capped) yields the cells that are filled in every
// placement and the cells that are empty in every placement. Iterating
// that over all lines forces cells until stuck; then we branch on the
// line with the fewest remaining placements (enumerating them when few,
// otherwise branching on one cell of that line) and recurse.
// Deterministic: fixed iteration order, no clock, no randomness, work
// budgets counted in search nodes, not time.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const UNKNOWN = 0;
const FILLED = 1;
const EMPTY = 2;

const INPUT = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const OUTPUT = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

// Per-puzzle search-node budget (work, not time). It is sized by the
// puzzle: a search node costs ~3 ms on a 70x70 grid but ~0.5 ms on a
// small one, and the whole set must stay well inside the 60 s wall —
// a large puzzle that cannot finish in its budget is cut off early
// instead of eating the set's wall (a timeout scores nothing at all).
let nodeLimit = 12000;
const COUNT_CAP = 1e12;

let nodes = 0;
let aborted = false;

// Reused DP scratch (lineForced is only ever called sequentially).
const MAXN = 128;
const MAXM = 128;
const Pbuf = new Float64Array((MAXN + 1) * (MAXM + 1));
const Sbuf = new Float64Array((MAXN + 1) * (MAXM + 1));
const validBuf = new Uint8Array(MAXM * (MAXN + 1));
const prefEbuf = new Int32Array(MAXN + 1);
const prefFbuf = new Int32Array(MAXN + 1);
const possFbuf = new Uint8Array(MAXN);
const knownBuf = new Int8Array(MAXN);
const forcedBuf = new Int8Array(MAXN);
// Placement-count (capped) of each line as of the last propagate() call
// on the current grid; at a fixed point every line's entry is current.
let lineTotals = new Float64Array(256);

function parsePuzzle(text) {
  const lines = text.trim().split('\n');
  const parts = lines[0].trim().split(/\s+/);
  const width = Number(parts[0]);
  const height = Number(parts[1]);
  const clue = (l) => {
    const t = (l ?? '').trim();
    if (t === '' || t === '0') return [];
    return t.split(/\s+/).map(Number);
  };
  const rows = [];
  for (let y = 0; y < height; y++) rows.push(clue(lines[1 + y]));
  const cols = [];
  for (let x = 0; x < width; x++) cols.push(clue(lines[1 + height + x]));
  return { width, height, rows, cols };
}

// DP over one line. known[i] in {0,1,2}. forced[i] is filled with the
// forced value (0 = not forced). Returns the number of placements
// consistent with `known`, capped at `cap` (0 = contradiction).
function lineForced(known, n, clue, forced, cap) {
  const m = clue.length;
  const stride = m + 1;
  const P = Pbuf;
  const S = Sbuf;
  // Clear only the region we use: (n+1) rows of stride.
  P.fill(0, 0, (n + 1) * stride);
  S.fill(0, 0, (n + 1) * stride);
  const prefE = prefEbuf;
  const prefF = prefFbuf;
  for (let i = 0; i < n; i++) {
    prefE[i + 1] = prefE[i] + (known[i] === EMPTY ? 1 : 0);
    prefF[i + 1] = prefF[i] + (known[i] === FILLED ? 1 : 0);
  }
  const blockOk = (s, len) => {
    if (s + len > n) return false;
    if (prefE[s + len] - prefE[s] !== 0) return false;
    if (s + len < n && known[s + len] === FILLED) return false;
    return true;
  };
  const addCap = (a, b) => {
    const s = a + b;
    return s > cap ? cap : s;
  };
  P[0] = 1;
  for (let pos = 0; pos < n; pos++) {
    for (let b = 0; b <= m; b++) {
      const cur = P[pos * stride + b];
      if (cur === 0) continue;
      if (known[pos] !== FILLED) {
        const idx = (pos + 1) * stride + b;
        P[idx] = addCap(P[idx], cur);
      }
      if (b < m) {
        const len = clue[b];
        if (blockOk(pos, len)) {
          const next = pos + len >= n ? n : pos + len + 1;
          const idx = next * stride + (b + 1);
          P[idx] = addCap(P[idx], cur);
        }
      }
    }
  }
  S[n * stride + m] = 1;
  for (let pos = n - 1; pos >= 0; pos--) {
    for (let b = 0; b <= m; b++) {
      let v = 0;
      if (known[pos] !== FILLED) v = addCap(v, S[(pos + 1) * stride + b]);
      if (b < m) {
        const len = clue[b];
        if (blockOk(pos, len)) {
          const next = pos + len >= n ? n : pos + len + 1;
          v = addCap(v, S[next * stride + (b + 1)]);
        }
      }
      S[pos * stride + b] = v;
    }
  }
  const total = S[0];
  if (total === 0) return 0;
  // Possibly-filled: a block placement covering i with a reachable prefix
  // and a completable suffix. validBuf[b][s] marks such placements;
  // a sliding window over s per block gives possF in O(n*m).
  const possF = possFbuf;
  possF.fill(0, 0, n);
  validBuf.fill(0, 0, m * (n + 1));
  for (let b = 0; b < m; b++) {
    const len = clue[b];
    let window = 0;
    for (let s = 0; s + len <= n; s++) {
      const ok =
        P[s * stride + b] !== 0 &&
        blockOk(s, len) &&
        S[(s + len >= n ? n : s + len + 1) * stride + (b + 1)] !== 0;
      if (ok) validBuf[b * (n + 1) + s] = 1;
    }
    // For cell i, a covering placement starts in [i-len+1, i].
    for (let i = 0; i < n; i++) {
      if (i - len >= 0) window -= validBuf[b * (n + 1) + (i - len)];
      if (i <= n - len) window += validBuf[b * (n + 1) + i];
      if (window > 0) possF[i] = 1;
    }
  }
  for (let i = 0; i < n; i++) {
    let possE = false;
    if (known[i] !== FILLED) {
      for (let b = 0; b <= m; b++) {
        if (P[i * stride + b] !== 0 && S[(i + 1) * stride + b] !== 0) { possE = true; break; }
      }
      // Cell i can also be empty as the separator right after a block:
      // the block ends at i-1, so the prefix state at i does not exist.
      if (!possE) {
        for (let b = 1; b <= m; b++) {
          const len = clue[b - 1];
          const s = i - len;
          if (s < 0) continue;
          if (P[s * stride + (b - 1)] === 0) continue;
          if (!blockOk(s, len)) continue;
          if (S[(i + 1) * stride + b] !== 0) { possE = true; break; }
        }
      }
    }
    if (possF[i] && !possE) forced[i] = FILLED;
    else if (possE && !possF[i]) forced[i] = EMPTY;
    else forced[i] = UNKNOWN;
  }
  return total;
}

// Propagate line forcing to a fixed point. Mutates grid.
// `init` is null (all lines dirty) or a list of line ids to start from:
// after a branch only lines touching changed cells can gain new info.
// Returns 0 = contradiction, 1 = solved, 2 = stuck.
function propagate(grid, puzzle, init) {
  const { width: W, height: H, rows, cols } = puzzle;
  const maxN = W > H ? W : H;
  const known = knownBuf;
  const forced = forcedBuf;
  let unknown = 0;
  for (let i = 0; i < grid.length; i++) if (grid[i] === UNKNOWN) unknown++;
  const totalLines = H + W;
  if (lineTotals.length < totalLines) lineTotals = new Float64Array(totalLines * 2);
  const stack = new Int32Array(totalLines * 2 + 16);
  let sp = 0;
  const inQ = new Uint8Array(totalLines);
  const push = (id) => {
    if (!inQ[id]) {
      inQ[id] = 1;
      stack[sp++] = id;
    }
  };
  if (init === null || init === undefined) {
    for (let y = 0; y < H; y++) push(y);
    for (let x = 0; x < W; x++) push(H + x);
  } else {
    for (const id of init) push(id);
  }
  while (sp > 0) {
    const id = stack[--sp];
    inQ[id] = 0;
    let n;
    let clue;
    let isRow;
    if (id < H) {
      isRow = true;
      n = W;
      clue = rows[id];
      for (let i = 0; i < n; i++) known[i] = grid[id * W + i];
    } else {
      isRow = false;
      const x = id - H;
      n = H;
      clue = cols[x];
      for (let i = 0; i < n; i++) known[i] = grid[i * W + x];
    }
    const total = lineForced(known, n, clue, forced, COUNT_CAP);
    if (total === 0) return 0;
    lineTotals[id] = total;
    for (let i = 0; i < n; i++) {
      if (forced[i] === UNKNOWN) continue;
      let idx;
      let cross;
      if (isRow) {
        idx = id * W + i;
        cross = H + i;
      } else {
        idx = i * W + (id - H);
        cross = i;
      }
      if (grid[idx] === UNKNOWN) {
        grid[idx] = forced[i];
        unknown--;
        push(cross);
      } else if (grid[idx] !== forced[i]) {
        return 0;
      }
    }
  }
  return unknown === 0 ? 1 : 2;
}

// Extract one line's known cells into `out` (length n).
function getLine(grid, puzzle, isRow, index, out) {
  const { width: W } = puzzle;
  if (isRow) {
    for (let i = 0; i < W; i++) out[i] = grid[index * W + i];
  } else {
    for (let i = 0; i < puzzle.height; i++) out[i] = grid[i * W + index];
  }
}

// Enumerate placements of one line consistent with `known`, up to `limit`.
function enumeratePlacements(known, n, clue, limit) {
  const m = clue.length;
  const out = [];
  const cur = new Int8Array(n);
  const rec = (pos, b) => {
    if (out.length >= limit) return;
    if (b === m) {
      for (let i = pos; i < n; i++) {
        if (known[i] === FILLED) return;
        cur[i] = EMPTY;
      }
      out.push(cur.slice());
      return;
    }
    if (pos >= n) return;
    const len = clue[b];
    // Place block b at pos (if it fits and respects known cells).
    if (pos + len <= n) {
      let ok = true;
      for (let i = pos; i < pos + len; i++) if (known[i] === EMPTY) { ok = false; break; }
      if (ok && (pos + len === n || known[pos + len] !== FILLED)) {
        const save = cur.slice(pos, Math.min(n, pos + len + 1));
        for (let i = pos; i < pos + len; i++) cur[i] = FILLED;
        if (pos + len < n) cur[pos + len] = EMPTY;
        rec(pos + len >= n ? n : pos + len + 1, b + 1);
        for (let i = pos; i < Math.min(n, pos + len + 1); i++) cur[i] = save[i - pos];
        if (out.length >= limit) return;
      }
    }
    // Leave pos empty.
    if (known[pos] !== FILLED) {
      cur[pos] = EMPTY;
      rec(pos + 1, b);
    }
  };
  rec(0, 0);
  return out;
}

function applyPlacement(grid, puzzle, isRow, index, placement) {
  const { width: W } = puzzle;
  if (isRow) {
    for (let i = 0; i < W; i++) grid[index * W + i] = placement[i];
  } else {
    for (let i = 0; i < puzzle.height; i++) grid[i * W + index] = placement[i];
  }
}

function pickBestLine(grid, puzzle) {
  const { width: W, height: H, rows, cols } = puzzle;
  let best = null;
  for (let y = 0; y < H; y++) {
    let unk = 0;
    for (let i = 0; i < W; i++) if (grid[y * W + i] === UNKNOWN) unk++;
    if (unk === 0) continue;
    const total = lineTotals[y];
    if (total === 0) return null;
    if (!best || total < best.total || (total === best.total && unk > best.unk)) {
      best = { isRow: true, index: y, total, unk, n: W, clue: rows[y] };
    }
  }
  for (let x = 0; x < W; x++) {
    let unk = 0;
    for (let i = 0; i < H; i++) if (grid[i * W + x] === UNKNOWN) unk++;
    if (unk === 0) continue;
    const total = lineTotals[H + x];
    if (total === 0) return null;
    if (!best || total < best.total || (total === best.total && unk > best.unk)) {
      best = { isRow: false, index: x, total, unk, n: H, clue: cols[x] };
    }
  }
  return best;
}

// Per-cell placement counts for one line, from the P/S tables that
// lineForced() leaves in the shared buffers. fill[i] = placements with
// cell i filled (capped), empty[i] = total - fill[i]. Call right after
// lineForced() on the same line; the counts are exact when total < cap.
function lineCellCounts(known, n, clue, total, fill, empty) {
  const m = clue.length;
  const stride = m + 1;
  fill.fill(0, 0, n);
  for (let b = 0; b < m; b++) {
    const len = clue[b];
    for (let s = 0; s + len <= n; s++) {
      const pv = Pbuf[s * stride + b];
      if (pv === 0) continue;
      // Block validity via the prefix sums lineForced() just left in
      // prefEbuf (no known-empty cell inside the block).
      if (prefEbuf[s + len] - prefEbuf[s] !== 0) continue;
      if (s + len < n && known[s + len] === FILLED) continue;
      const next = s + len >= n ? n : s + len + 1;
      const sv = Sbuf[next * stride + (b + 1)];
      if (sv === 0) continue;
      let w = pv * sv;
      if (w > COUNT_CAP) w = COUNT_CAP;
      for (let i = s; i < s + len; i++) {
        fill[i] += w;
        if (fill[i] > COUNT_CAP) fill[i] = COUNT_CAP;
      }
    }
  }
  for (let i = 0; i < n; i++) {
    empty[i] = total - fill[i];
    if (empty[i] < 0) empty[i] = 0;
  }
}

let probeTrials = 0;
// Work budget for probing, counted in trial propagations (not time).
let probeTrialLimit = 200000;

// Fully probing: try both values of unknown cells; a value whose
// propagation contradicts forces the other value. Cells are queued;
// forcing a cell re-queues the unknown cells of its row and column,
// since only they can have become informative. The grid is kept at a
// fixed point, so each trial is an exact line-propagation test.
// Returns 0 = contradiction, 1 = solved (grid holds the solution),
// 2 = stuck (no cell probes to a force; grid at fixed point).
function probeQueue(grid, puzzle) {
  const { width: W, height: H } = puzzle;
  const N = W * H;
  const queue = [];
  let qh = 0;
  const inQ = new Uint8Array(N);
  const enqueue = (idx) => {
    if (grid[idx] === UNKNOWN && !inQ[idx]) {
      inQ[idx] = 1;
      queue.push(idx);
    }
  };
  for (let i = 0; i < N; i++) enqueue(i);
  while (qh < queue.length) {
    if (probeTrials >= probeTrialLimit) break;
    const idx = queue[qh++];
    inQ[idx] = 0;
    if (grid[idx] !== UNKNOWN) continue;
    const y = (idx / W) | 0;
    const x = idx % W;
    let forcedOther = 0;
    for (const v of [FILLED, EMPTY]) {
      probeTrials++;
      if (probeTrials > probeTrialLimit) break;
      const trial = grid.slice();
      trial[idx] = v;
      const st = propagate(trial, puzzle, [y, H + x]);
      if (st === 1) {
        grid.set(trial);
        return 1;
      }
      if (st === 0) {
        forcedOther = v === FILLED ? EMPTY : FILLED;
        break;
      }
    }
    if (forcedOther) {
      grid[idx] = forcedOther;
      const st = propagate(grid, puzzle, [y, H + x]);
      if (st === 0) return 0;
      if (st === 1) return 1;
      for (let i = 0; i < W; i++) enqueue(y * W + i);
      for (let j = 0; j < H; j++) enqueue(j * W + x);
    }
  }
  // Refresh per-line placement counts for the main grid (trial
  // propagations above overwrote them).
  const st = propagate(grid, puzzle, null);
  return st;
}

function dfs(grid, puzzle, init, depth) {
  if (aborted) return null;
  nodes++;
  if (nodes > nodeLimit) {
    aborted = true;
    return null;
  }
  const status = propagate(grid, puzzle, init);
  if (status === 0) return null;
  if (status === 1) return grid;
  // Full probing only at the root: it is the expensive step (~1 s on a
  // 70x70 grid) and re-running it at every search node would dominate.
  // Deeper nodes rely on line/cell branching instead.
  const ps = depth === 0 ? probeQueue(grid, puzzle) : 2;
  if (ps === 0) return null;
  if (ps === 1) return grid;
  const { width: W, height: H, rows, cols } = puzzle;
  let best = pickBestLine(grid, puzzle);
  if (!best) return null;
  const maxN = W > H ? W : H;
  const known = new Int8Array(maxN);
  getLine(grid, puzzle, best.isRow, best.index, known);
  // Per-cell counts for this line (refresh the DP tables for it).
  const fillC = new Float64Array(maxN);
  const emptyC = new Float64Array(maxN);
  lineForced(known, best.n, best.clue, forcedBuf, COUNT_CAP);
  lineCellCounts(known, best.n, best.clue, best.total, fillC, emptyC);
  if (best.total <= 300) {
    const placements = enumeratePlacements(known, best.n, best.clue, best.total + 1);
    // Try placements most agreeing with the per-cell majority first:
    // the planted solution is one placement, majority values are the
    // best available guess for each cell.
    const scored = placements.map((p, k) => {
      let sc = 0;
      for (let i = 0; i < best.n; i++) sc += p[i] === FILLED ? fillC[i] : emptyC[i];
      return { p, sc, k };
    });
    scored.sort((a, b) => (b.sc - a.sc) || (a.k - b.k));
    for (const { p } of scored) {
      const child = grid.slice();
      applyPlacement(child, puzzle, best.isRow, best.index, p);
      // Only lines crossing cells this placement newly sets can change.
      const dirty = [];
      for (let i = 0; i < best.n; i++) {
        if (known[i] === UNKNOWN) dirty.push(best.isRow ? H + i : i);
      }
      const solved = dfs(child, puzzle, dirty, depth + 1);
      if (solved) return solved;
      if (aborted) return null;
    }
    return null;
  }
  // Wide line: branch on its most balanced unknown cell (closest to a
  // 50/50 split), trying the majority value first.
  let cell = -1;
  let cellBalance = Infinity;
  for (let i = 0; i < best.n; i++) {
    if (known[i] !== UNKNOWN) continue;
    const bal = Math.abs(fillC[i] - emptyC[i]);
    if (bal < cellBalance) { cellBalance = bal; cell = i; }
  }
  if (cell < 0) return null;
  const order = fillC[cell] >= emptyC[cell] ? [FILLED, EMPTY] : [EMPTY, FILLED];
  for (const v of order) {
    const child = grid.slice();
    if (best.isRow) child[best.index * W + cell] = v;
    else child[cell * W + best.index] = v;
    const dirty = best.isRow ? [best.index, H + cell] : [cell, H + best.index];
    const solved = dfs(child, puzzle, dirty, depth + 1);
    if (solved) return solved;
    if (aborted) return null;
  }
  return null;
}

function solvePuzzle(puzzle) {
  nodes = 0;
  aborted = false;
  probeTrials = 0;
  nodeLimit = puzzle.width * puzzle.height <= 2500 ? 12000 : 1000;
  probeTrialLimit = puzzle.width * puzzle.height <= 2500 ? 200000 : 20000;
  const grid = new Int8Array(puzzle.width * puzzle.height);
  const fallback = grid.slice();
  propagate(fallback, puzzle, null);
  const solved = dfs(grid, puzzle, null, 0);
  return solved ?? fallback;
}

function gridText(grid, puzzle) {
  const out = [];
  for (let y = 0; y < puzzle.height; y++) {
    let row = '';
    for (let x = 0; x < puzzle.width; x++) {
      row += grid[y * puzzle.width + x] === FILLED ? '#' : '.';
    }
    out.push(row);
  }
  return out.join('\n') + '\n';
}

const ids = readdirSync(INPUT).sort();
for (const id of ids) {
  const text = readFileSync(join(INPUT, id, 'puzzle.txt'), 'utf8');
  const puzzle = parsePuzzle(text);
  const grid = solvePuzzle(puzzle);
  mkdirSync(join(OUTPUT, id), { recursive: true });
  writeFileSync(join(OUTPUT, id, 'solution.txt'), gridText(grid, puzzle));
}
