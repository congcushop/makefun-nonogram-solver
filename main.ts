// Nonogram solver entry for make.fun bounty "Build the best nonogram solver, 2 December 2026"
// (make.fun/bounty/nonogram-solver-01-run-20261202). Single file, no dependencies, no network,
// no clock: the search budget is counted in line solves, so two runs write identical bytes.
//
// Method: exact line solving by forward/backward DP over block placements, propagated to a
// fixed point, then depth-first search branching on the whole line with the fewest placements
// (a whole line fixed per branch, so propagation cascades). Falls back to single-cell
// branching when every line has too many placements to enumerate. Every puzzle always gets
// a valid-format answer grid, even if the search budget runs out (worth 0, but "answered").
//
// Input:  /input/<id>/puzzle.txt  (or $MAKEFUN_INPUT_DIR) — width height, row clues, col clues
// Output: /output/<id>/solution.txt (or $MAKEFUN_OUTPUT_DIR) — '#' filled, '.' empty, one row a line
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const UNKNOWN = 0;
const FILLED = 1;
const EMPTY = 2;

// ---------------------------------------------------------------- puzzle input
function readPuzzle(text) {
  const lines = text.trim().split('\n');
  const [width, height] = lines[0].split(' ').map(Number);
  const clue = (l) => (l.trim() === '0' ? [] : l.trim().split(/\s+/).map(Number));
  const rows = lines.slice(1, 1 + height).map(clue);
  const cols = lines.slice(1 + height, 1 + height + width).map(clue);
  return { width, height, rows, cols };
}

function gridText(puzzle, grid) {
  const out = [];
  for (let y = 0; y < puzzle.height; y++) {
    let row = '';
    for (let x = 0; x < puzzle.width; x++) row += grid[y * puzzle.width + x] === FILLED ? '#' : '.';
    out.push(row);
  }
  return out.join('\n') + '\n';
}

// ---------------------------------------------------------------- line solving
// Scratch buffers reused across every solveLine call: allocating six typed arrays per
// line solve was the main cost at ~1M line solves a run. Single-threaded, never re-entered.
const SCR = {
  emptyBefore: new Int32Array(0),
  filledBefore: new Int32Array(0),
  fwd: new Uint8Array(0),
  bwd: new Uint8Array(0),
  canEmpty: new Uint8Array(0),
  fillMark: new Int32Array(0),
};
function ensureScratch(L, k) {
  if (SCR.emptyBefore.length < L + 1) {
    SCR.emptyBefore = new Int32Array(L + 1);
    SCR.filledBefore = new Int32Array(L + 1);
    SCR.canEmpty = new Uint8Array(L);
    SCR.fillMark = new Int32Array(L + 1);
  }
  if (SCR.fwd.length < (k + 1) * (L + 1)) SCR.fwd = new Uint8Array((k + 1) * (L + 1));
  if (SCR.bwd.length < (k + 1) * (L + 2)) SCR.bwd = new Uint8Array((k + 1) * (L + 2));
}

// Exact line solve: `line` cells against `clue`. Writes every cell all placements agree on
// into `out`. Returns false when no placement fits (contradiction).
function solveLine(line, clue, out) {
  const L = line.length;
  const k = clue.length;
  ensureScratch(L, k);
  const emptyBefore = SCR.emptyBefore;
  const filledBefore = SCR.filledBefore;
  for (let i = 0; i < L; i++) {
    emptyBefore[i + 1] = emptyBefore[i] + (line[i] === EMPTY ? 1 : 0);
    filledBefore[i + 1] = filledBefore[i] + (line[i] === FILLED ? 1 : 0);
  }
  const noEmpty = (a, b) => emptyBefore[b] - emptyBefore[a] === 0;
  const noFilled = (a, b) => filledBefore[b] - filledBefore[a] === 0;
  // fwd[j][i]: blocks 0..j-1 fit in [0, i). bwd[j][i]: blocks j..k-1 fit in [i, L).
  // Reused buffers must read as fresh zeroes, so clear the regions this call uses.
  const W1 = L + 1;
  const fwd = SCR.fwd;
  fwd.fill(0, 0, (k + 1) * W1);
  for (let i = 0; i <= L; i++) fwd[i] = noFilled(0, i) ? 1 : 0;
  for (let j = 1; j <= k; j++) {
    const len = clue[j - 1];
    for (let i = 1; i <= L; i++) {
      let ok = fwd[j * W1 + i - 1] === 1 && line[i - 1] !== FILLED;
      const s = i - len;
      if (!ok && s >= 0 && noEmpty(s, i)) {
        if (j === 1) ok = fwd[s] === 1;
        else ok = s >= 1 && line[s - 1] !== FILLED && fwd[(j - 1) * W1 + s - 1] === 1;
      }
      fwd[j * W1 + i] = ok ? 1 : 0;
    }
  }
  if (fwd[k * W1 + L] !== 1) return false;
  const W2 = L + 2;
  const bwd = SCR.bwd;
  bwd.fill(0, 0, (k + 1) * W2);
  for (let i = 0; i <= L; i++) bwd[k * W2 + i] = noFilled(i, L) ? 1 : 0;
  for (let j = k - 1; j >= 0; j--) {
    const len = clue[j];
    for (let i = L - 1; i >= 0; i--) {
      let ok = line[i] !== FILLED && bwd[j * W2 + i + 1] === 1;
      const e = i + len;
      if (!ok && e <= L && noEmpty(i, e)) {
        if (j === k - 1) ok = bwd[k * W2 + e] === 1;
        else ok = e < L && line[e] !== FILLED && bwd[(j + 1) * W2 + e + 1] === 1;
      }
      bwd[j * W2 + i] = ok ? 1 : 0;
    }
  }
  const canEmpty = SCR.canEmpty;
  const fillMark = SCR.fillMark;
  canEmpty.fill(0, 0, L);
  fillMark.fill(0, 0, L + 1);
  for (let c = 0; c < L; c++) {
    if (line[c] === FILLED) continue;
    for (let j = 0; j <= k; j++) {
      if (fwd[j * W1 + c] === 1 && bwd[j * W2 + c + 1] === 1) {
        canEmpty[c] = 1;
        break;
      }
    }
  }
  for (let j = 0; j < k; j++) {
    const len = clue[j];
    for (let s = 0; s + len <= L; s++) {
      if (!noEmpty(s, s + len)) continue;
      const left = j === 0 ? fwd[s] === 1 : s >= 1 && line[s - 1] !== FILLED && fwd[j * W1 + s - 1] === 1;
      if (!left) continue;
      const e = s + len;
      const right = j === k - 1 ? bwd[k * W2 + e] === 1 : e < L && line[e] !== FILLED && bwd[(j + 1) * W2 + e + 1] === 1;
      if (!right) continue;
      fillMark[s]++;
      fillMark[e]--;
    }
  }
  let run = 0;
  for (let c = 0; c < L; c++) {
    run += fillMark[c];
    const f = run > 0;
    const e = canEmpty[c] === 1;
    if (!f && !e) return false;
    out[c] = f && e ? UNKNOWN : f ? FILLED : EMPTY;
  }
  return true;
}

// ---------------------------------------------------------------- propagation
// Line-solve every dirty line until nothing changes. Returns 'solved' | 'stuck' |
// 'contradiction' | 'budget'. `work` counts line solves (the deterministic budget
// unit). `dr`/`dc` name the dirty rows/columns; omitted means all of them. Dirty sets
// are the key efficiency trick (the kit's trial does the same): a trial that sets one
// cell only re-solves that cell's row and column, not the whole grid — after line
// solving alone leaves ~99% of cells unknown, full re-propagation per trial is what
// burns the budget.
function propagate(puzzle, grid, work, drIn, dcIn) {
  const { width: W, height: H, rows, cols } = puzzle;
  const rowDirty = drIn ? drIn.slice() : new Uint8Array(H).fill(1);
  const colDirty = dcIn ? dcIn.slice() : new Uint8Array(W).fill(1);
  const rowBuf = new Int8Array(W);
  const rowOut = new Int8Array(W);
  const colBuf = new Int8Array(H);
  const colOut = new Int8Array(H);
  for (let more = true; more; ) {
    more = false;
    for (let y = 0; y < H; y++) {
      if (!rowDirty[y]) continue;
      rowDirty[y] = 0;
      let unknown = 0;
      for (let x = 0; x < W; x++) {
        rowBuf[x] = grid[y * W + x];
        if (rowBuf[x] === UNKNOWN) unknown++;
      }
      if (unknown === 0) continue;
      if (++work.n > work.limit) return 'budget';
      if (!solveLine(rowBuf, rows[y], rowOut)) return 'contradiction';
      for (let x = 0; x < W; x++) {
        if (rowOut[x] !== rowBuf[x]) {
          grid[y * W + x] = rowOut[x];
          colDirty[x] = 1;
          more = true;
        }
      }
    }
    for (let x = 0; x < W; x++) {
      if (!colDirty[x]) continue;
      colDirty[x] = 0;
      let unknown = 0;
      for (let y = 0; y < H; y++) {
        colBuf[y] = grid[y * W + x];
        if (colBuf[y] === UNKNOWN) unknown++;
      }
      if (unknown === 0) continue;
      if (++work.n > work.limit) return 'budget';
      if (!solveLine(colBuf, cols[x], colOut)) return 'contradiction';
      for (let y = 0; y < H; y++) {
        if (colOut[y] !== colBuf[y]) {
          grid[y * W + x] = colOut[y];
          rowDirty[y] = 1;
          more = true;
        }
      }
    }
  }
  for (let i = 0; i < grid.length; i++) if (grid[i] === UNKNOWN) return 'stuck';
  return verify(puzzle, grid) ? 'solved' : 'contradiction';
}

// One trial: copy the grid, set one cell, propagate only its row and column.
function trial(puzzle, grid, cell, value, work) {
  const { width: W, height: H } = puzzle;
  const g = grid.slice();
  g[cell] = value;
  const dr = new Uint8Array(H);
  const dc = new Uint8Array(W);
  dr[(cell / W) | 0] = 1;
  dc[cell % W] = 1;
  const status = propagate(puzzle, g, work, dr, dc);
  return { grid: g, status };
}

function verify(puzzle, grid) {
  const { width: W, height: H, rows, cols } = puzzle;
  const clueOf = (cells) => {
    const out = [];
    let run = 0;
    for (const c of cells) {
      if (c === FILLED) run++;
      else if (run > 0) {
        out.push(run);
        run = 0;
      }
    }
    if (run > 0) out.push(run);
    return out;
  };
  const same = (a, b) => a.length === b.length && a.every((v, i) => v === b[i]);
  for (let y = 0; y < H; y++) {
    const cells = [];
    for (let x = 0; x < W; x++) cells.push(grid[y * W + x]);
    if (!same(clueOf(cells), rows[y])) return false;
  }
  for (let x = 0; x < W; x++) {
    const cells = [];
    for (let y = 0; y < H; y++) cells.push(grid[y * W + x]);
    if (!same(clueOf(cells), cols[x])) return false;
  }
  return true;
}

// ---------------------------------------------------------------- placements
// Enumerate a line's placements consistent with its known cells, stopping early
// (returns null) once more than `cap` exist. A placement is a list of [start, end)
// filled intervals, one per block.
function enumPlacements(line, clue, cap) {
  const L = line.length;
  const k = clue.length;
  const out = [];
  const cur = [];
  const rec = (j, pos) => {
    if (out.length > cap) return;
    if (j === k) {
      // trailing cells must hold no FILLED
      for (let i = pos; i < L; i++) if (line[i] === FILLED) return;
      out.push(cur.slice());
      return;
    }
    const len = clue[j];
    for (let s = pos; s + len <= L; s++) {
      // gap [pos, s) becomes empty: any FILLED in it can never be covered -> stop
      let gapFilled = false;
      for (let i = pos; i < s; i++) if (line[i] === FILLED) {
        gapFilled = true;
        break;
      }
      if (gapFilled) break;
      // block [s, s+len) must hold no EMPTY
      let ok = true;
      for (let i = s; i < s + len; i++) if (line[i] === EMPTY) {
        ok = false;
        break;
      }
      if (!ok) {
        if (line[s] === FILLED) break; // s is FILLED: a later start leaves it uncovered
        continue;
      }
      cur.push([s, s + len]);
      rec(j + 1, s + len + 1);
      cur.pop();
      if (out.length > cap) return;
      if (line[s] === FILLED) break; // s is FILLED: a later start leaves it uncovered
    }
  };
  rec(0, 0);
  return out.length > cap ? null : out;
}

// Pick the branching line: the row/column with the fewest placements (>1), capped.
// Every line with unknowns is enumerated (cap keeps wide lines cheap: enumeration stops
// as soon as it passes the cap). Returns {isRow, index, placements} or null when every
// line is forced or too wide to enumerate.
function pickBranch(puzzle, grid, cap) {
  const { width: W, height: H, rows, cols } = puzzle;
  let best = null;
  const consider = (isRow, idx, line, clue) => {
    let unknown = 0;
    for (const c of line) if (c === UNKNOWN) unknown++;
    if (unknown === 0) return;
    const placements = enumPlacements(line, clue, cap);
    if (!placements || placements.length <= 1) return;
    if (!best || placements.length < best.placements.length) {
      best = { isRow, index: idx, placements, unknown };
      if (placements.length === 2) return; // cannot do better than a binary split
    }
  };
  const rowBuf = new Int8Array(W);
  for (let y = 0; y < H; y++) {
    for (let x = 0; x < W; x++) rowBuf[x] = grid[y * W + x];
    consider(true, y, rowBuf, rows[y]);
    if (best && best.placements.length === 2) return best;
  }
  const colBuf = new Int8Array(H);
  for (let x = 0; x < W; x++) {
    for (let y = 0; y < H; y++) colBuf[y] = grid[y * W + x];
    consider(false, x, colBuf, cols[x]);
    if (best && best.placements.length === 2) return best;
  }
  return best;
}

// ---------------------------------------------------------------- full probing
// After propagation stalls, probe EVERY unknown cell both ways with propagation
// only: a value that contradicts forces the cell the other way (adopting the other
// trial's propagated grid), and any cell both trials agree on is forced too
// (consensus). This is the deduction line solving alone cannot make. Trials are
// cheap because each one re-solves only the probed cell's row and column (see
// trial()), which matters when ~99% of cells are still unknown after line solving.
function probeAll(puzzle, grid, work, drIn, dcIn) {
  for (let round = 0; round < 10; round++) {
    const status = propagate(puzzle, grid, work, drIn, dcIn);
    drIn = dcIn = undefined;
    if (status !== 'stuck') return status;
    let changed = false;
    for (let cell = 0; cell < grid.length; cell++) {
      if (grid[cell] !== UNKNOWN) continue;
      if (work.n > work.limit) return 'budget';
      const a = trial(puzzle, grid, cell, FILLED, work);
      if (a.status === 'solved') {
        grid.set(a.grid);
        return 'solved';
      }
      if (a.status === 'budget') return 'budget';
      const b = trial(puzzle, grid, cell, EMPTY, work);
      if (b.status === 'solved') {
        grid.set(b.grid);
        return 'solved';
      }
      if (b.status === 'budget') return 'budget';
      if (a.status === 'contradiction' && b.status === 'contradiction') return 'contradiction';
      if (a.status === 'contradiction') {
        grid.set(b.grid);
        changed = true;
        continue;
      }
      if (b.status === 'contradiction') {
        grid.set(a.grid);
        changed = true;
        continue;
      }
      // Consensus: cells both trials agree on are forced. Only re-propagate the
      // rows/columns of the cells this step forced (a round-level flag here would
      // re-solve the whole grid after every cell — that bug cost 8x the work).
      const dr = new Uint8Array(puzzle.height);
      const dc = new Uint8Array(puzzle.width);
      let cellChanged = false;
      for (let i = 0; i < grid.length; i++) {
        if (grid[i] === UNKNOWN && a.grid[i] !== UNKNOWN && a.grid[i] === b.grid[i]) {
          grid[i] = a.grid[i];
          dr[(i / puzzle.width) | 0] = 1;
          dc[i % puzzle.width] = 1;
          cellChanged = true;
        }
      }
      if (cellChanged) {
        changed = true;
        const st2 = propagate(puzzle, grid, work, dr, dc);
        if (st2 !== 'stuck') return st2;
      }
    }
    if (!changed) return 'stuck';
  }
  return propagate(puzzle, grid, work);
}

// ---------------------------------------------------------------- search
function dfs(puzzle, grid, work, dr, dc) {
  const status = probeAll(puzzle, grid, work, dr, dc);
  if (status === 'solved') return grid;
  if (status !== 'stuck') return null;
  const branch = pickBranch(puzzle, grid, 32);
  if (branch) {
    const { width: W, height: H } = puzzle;
    for (const placement of branch.placements) {
      if (work.n > work.limit) return null;
      const g = grid.slice();
      const dr2 = new Uint8Array(H);
      const dc2 = new Uint8Array(W);
      if (branch.isRow) {
        const y = branch.index;
        dr2[y] = 1;
        const orig = g.slice(y * W, (y + 1) * W);
        for (let x = 0; x < W; x++) g[y * W + x] = EMPTY;
        for (const [s, e] of placement) for (let x = s; x < e; x++) g[y * W + x] = FILLED;
        for (let x = 0; x < W; x++) if (g[y * W + x] !== orig[x]) dc2[x] = 1;
      } else {
        const x = branch.index;
        dc2[x] = 1;
        const orig = [];
        for (let y = 0; y < H; y++) orig.push(g[y * W + x]);
        for (let y = 0; y < H; y++) g[y * W + x] = EMPTY;
        for (const [s, e] of placement) for (let y = s; y < e; y++) g[y * W + x] = FILLED;
        for (let y = 0; y < H; y++) if (g[y * W + x] !== orig[y]) dr2[y] = 1;
      }
      const solved = dfs(puzzle, g, work, dr2, dc2);
      if (solved) return solved;
    }
    return null;
  }
  // Fallback: every line has too many placements — branch on one unknown cell.
  const { width: W } = puzzle;
  let cell = -1;
  outer: for (let y = 0; y < puzzle.height; y++) {
    for (let x = 0; x < W; x++) {
      if (grid[y * W + x] === UNKNOWN) {
        cell = y * W + x;
        break outer;
      }
    }
  }
  if (cell < 0) return null;
  for (const v of [FILLED, EMPTY]) {
    if (work.n > work.limit) return null;
    const g = grid.slice();
    g[cell] = v;
    const dr2 = new Uint8Array(puzzle.height);
    const dc2 = new Uint8Array(W);
    dr2[(cell / W) | 0] = 1;
    dc2[cell % W] = 1;
    const solved = dfs(puzzle, g, work, dr2, dc2);
    if (solved) return solved;
  }
  return null;
}

function solvePuzzle(puzzle, limit) {
  const work = { n: 0, limit };
  const grid = new Int8Array(puzzle.width * puzzle.height);
  const solved = dfs(puzzle, grid, work);
  return { grid: solved ?? grid, solved: !!solved, work: work.n };
}

// ---------------------------------------------------------------- driver
const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
const DEBUG = process.env.MF_DEBUG === '1';

const ids = readdirSync(I).sort();
const puzzles = ids.map((id) => ({
  id,
  puzzle: readPuzzle(readFileSync(join(I, id, 'puzzle.txt'), 'utf8')),
}));

// Pass 1: modest budget per puzzle, smallest first (cheap wins banked early).
// Pass 2: everything left goes to the puzzles still unsolved, biggest first.
const bySize = [...puzzles].sort((a, b) => a.puzzle.width * a.puzzle.height - b.puzzle.width * b.puzzle.height);
// Every puzzle starts with a valid (all-empty) answer, so it is always "answered"
// even if its search budget runs out.
const results = new Map();
for (const { id, puzzle } of puzzles) {
  results.set(id, { grid: new Int8Array(puzzle.width * puzzle.height), solved: false, work: 0 });
}
let spent = 0;
// 600k line solves ~ 22 s of CPU here; the sandbox allows 60 s wall on 1 CPU, so
// this leaves ~2.5x headroom. A run past the wall earns nothing on any puzzle, so
// the cap is enforced in pass 1 too (smallest puzzles first, so the solvable ones
// are never the ones trimmed).
const TOTAL_LIMIT = 600000;
for (const { id, puzzle } of bySize) {
  const cells = puzzle.width * puzzle.height;
  const remaining = TOTAL_LIMIT - spent;
  if (remaining <= 1000) break;
  const limit = Math.min(25000 + 35 * cells, remaining);
  const r = solvePuzzle(puzzle, limit);
  spent += r.work;
  results.set(id, r);
  if (DEBUG) console.error(`${id} pass1 solved=${r.solved} work=${r.work}`);
}
for (const { id, puzzle } of bySize) {
  const r = results.get(id);
  if (r.solved) continue;
  const remaining = TOTAL_LIMIT - spent;
  if (remaining <= 0) break;
  const r2 = solvePuzzle(puzzle, Math.min(remaining, 200000));
  spent += r2.work;
  results.set(id, r2.solved ? r2 : r);
  if (DEBUG) console.error(`${id} pass2 solved=${r2.solved} work=${r2.work}`);
}
for (const { id, puzzle } of puzzles) {
  const r = results.get(id);
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), gridText(puzzle, r.grid));
  if (DEBUG) console.error(`${id} final solved=${r.solved}`);
}
if (DEBUG) console.error(`total work=${spent}`);
