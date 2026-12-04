#!/usr/bin/env python3
# Submission copy of solve.py (identical content). The make.fun entry form
# expects the program as main.py (or main.ts) + LICENSE in a public repo.
"""Nonogram solver for the make.fun bounty "Build the best nonogram solver,
2 December 2026" ($150, deadline 4 Dec 2026 12:00 UTC).

Method
------
1. Exact line solving by forward/backward DP over block placements: for each
   row/column, a cell is forced iff it is filled in every feasible placement
   or empty in every feasible placement. Propagated to a fixed point with a
   dirty-line queue. (This is the "line solving alone" the bounty says cannot
   finish these puzzles, so it is only the first stage.)
2. Probing on the most-constrained line: try each unknown cell both ways with
   propagation; a contradiction forces the cell the other way.
3. Depth-first search branching on a whole line (the line with the fewest
   placements), falling back to single-cell branching when every line has too
   many placements to enumerate.
4. CP-SAT backend (optional, used when OR-Tools is importable): each row and
   column is encoded as a finite automaton over its block lengths and solved
   with Google's CP-SAT (single worker, fixed seed, so two runs agree). This
   is dramatically stronger than line-search on the 60x70 random puzzles,
   where line logic leaves ~99% of cells unknown. When OR-Tools is absent the
   pure-Python backend above is used instead.

Input format (from the public bounty description): puzzle.txt holds width and
height, then the block lengths of every row top to bottom, then of every
column left to right. One clue per line, space-separated ints; "0" (or an
empty line) means no blocks. JSON with width/height/rows/cols is also
accepted. Output is a grid of '#' (filled) / '.' (empty), one row per line.

Usage:
    python3 solve.py puzzle.txt [solution.txt]
    python3 solve.py --input-dir DIR --output-dir DIR   # batch: <id>/puzzle.txt
    # env vars MAKEFUN_INPUT_DIR / MAKEFUN_OUTPUT_DIR are honoured in batch mode
    python3 solve.py puzzle.txt --backend pure --time-limit 60
"""
import argparse
import json
import os
import sys
import time

UNKNOWN, EMPTY, FILLED = -1, 0, 1

# ---------------------------------------------------------------- input/output


def parse_puzzle(text):
    text = text.strip()
    if text.startswith("{"):
        d = json.loads(text)
        w = d.get("width") or d.get("w")
        h = d.get("height") or d.get("h")
        rows = [list(map(int, c)) for c in d["rows"]]
        cols = [list(map(int, c)) for c in d["cols"]]
        return w, h, rows, cols
    lines = [ln.strip() for ln in text.splitlines() if ln.strip() != "" or True]
    # drop fully empty lines except that an empty clue line means "no blocks";
    # we keep line positions by working on the raw lines instead.
    raw = text.splitlines()
    # first non-empty line: W H
    idx = 0
    while idx < len(raw) and not raw[idx].strip():
        idx += 1
    parts = raw[idx].strip().replace(",", " ").split()
    idx += 1
    if len(parts) == 1:
        w = h = int(parts[0])
    else:
        w, h = int(parts[0]), int(parts[1])
    clues = []
    while idx < len(raw) and len(clues) < h + w:
        ln = raw[idx].strip()
        idx += 1
        if ln == "" or ln == "0" or ln == "-":
            clues.append([])
        else:
            clues.append([int(t) for t in ln.replace(",", " ").split()])
    if len(clues) < h + w:
        raise ValueError(f"expected {h + w} clue lines, got {len(clues)}")
    return w, h, clues[:h], clues[h:h + w]


def clues_of(cells):
    out, run = [], 0
    for c in cells:
        if c == FILLED:
            run += 1
        elif run:
            out.append(run)
            run = 0
    if run:
        out.append(run)
    return out


def verify(w, h, rows, cols, grid):
    for y in range(h):
        if clues_of(grid[y]) != rows[y]:
            return False
    for x in range(w):
        if clues_of([grid[y][x] for y in range(h)]) != cols[x]:
            return False
    return True


def grid_text(grid):
    return "".join("".join("#" if c == FILLED else "." for c in row) + "\n"
                   for row in grid)


# ---------------------------------------------------------------- line solver
# line: tuple of -1/0/1. Returns (forced tuple, True) or (None, False) on
# contradiction. Cached: the same (line, clues) pair recurs constantly
# during propagation and search.
_line_cache = {}


def line_solve(line, clues):
    key = (line, tuple(clues))
    hit = _line_cache.get(key)
    if hit is not None:
        return hit
    res = _line_solve_uncached(line, clues)
    if len(_line_cache) > 300000:
        _line_cache.clear()
    _line_cache[key] = res
    return res


def _line_solve_uncached(line, clues):
    n, k = len(line), len(clues)
    # can[pos][b]: blocks b..k-1 can be completed starting at position pos.
    can = [[False] * (k + 1) for _ in range(n + 1)]
    # suffix: no FILLED in line[pos:]
    suf_ok = [True] * (n + 1)
    for pos in range(n - 1, -1, -1):
        suf_ok[pos] = suf_ok[pos + 1] and line[pos] != FILLED
    for pos in range(n, -1, -1):
        can[pos][k] = suf_ok[pos]
    for pos in range(n, -1, -1):
        for b in range(k - 1, -1, -1):
            v = False
            if pos < n and line[pos] != FILLED and can[pos + 1][b]:
                v = True
            if not v:
                c = clues[b]
                if pos + c <= n:
                    ok = True
                    for i in range(pos, pos + c):
                        if line[i] == EMPTY:
                            ok = False
                            break
                    if ok:
                        nxt = pos + c + 1 if pos + c < n else n
                        if (pos + c == n or line[pos + c] != FILLED) and can[nxt][b + 1]:
                            v = True
            can[pos][b] = v
    if not can[0][0]:
        return None, False
    # reach[pos][b]: state reachable from (0,0) by a feasible prefix.
    reach = [[False] * (k + 1) for _ in range(n + 1)]
    reach[0][0] = True
    for pos in range(n + 1):
        for b in range(k + 1):
            if not reach[pos][b] or not can[pos][b]:
                continue
            if pos < n and line[pos] != FILLED and can[pos + 1][b]:
                reach[pos + 1][b] = True
            if b < k:
                c = clues[b]
                if pos + c <= n:
                    ok = True
                    for i in range(pos, pos + c):
                        if line[i] == EMPTY:
                            ok = False
                            break
                    if ok:
                        nxt = pos + c + 1 if pos + c < n else n
                        if (pos + c == n or line[pos + c] != FILLED) and can[nxt][b + 1]:
                            reach[nxt][b + 1] = True
    forced = list(line)
    for i in range(n):
        if line[i] != UNKNOWN:
            continue
        filled_possible = False
        for b in range(k):
            c = clues[b]
            lo = max(0, i - c + 1)
            hi = min(i, n - c)
            for s in range(lo, hi + 1):
                if not reach[s][b]:
                    continue
                ok = True
                for j in range(s, s + c):
                    if line[j] == EMPTY:
                        ok = False
                        break
                if not ok:
                    continue
                nxt = s + c + 1 if s + c < n else n
                if (s + c == n or line[s + c] != FILLED) and can[nxt][b + 1]:
                    filled_possible = True
                    break
            if filled_possible:
                break
        empty_possible = False
        for b in range(k + 1):
            if reach[i][b] and can[i][b] and line[i] != FILLED and can[i + 1][b]:
                empty_possible = True
                break
        if not empty_possible:
            # cell i is the mandatory gap after a block ending at i
            for b in range(k):
                c = clues[b]
                s = i - c
                if s < 0 or not reach[s][b]:
                    continue
                ok = True
                for j in range(s, s + c):
                    if line[j] == EMPTY:
                        ok = False
                        break
                if ok and line[i] != FILLED and can[i + 1][b + 1]:
                    empty_possible = True
                    break
        if filled_possible and not empty_possible:
            forced[i] = FILLED
        elif empty_possible and not filled_possible:
            forced[i] = EMPTY
        elif not filled_possible and not empty_possible:
            return None, False
    return tuple(forced), True


def count_placements(line, clues, cap):
    """Number of feasible placements of `clues` on `line`, capped at cap+1."""
    n, k = len(line), len(clues)
    from functools import lru_cache

    @lru_cache(maxsize=None)
    def cnt(pos, b):
        if b == k:
            return 1 if all(line[i] != FILLED for i in range(pos, n)) else 0
        total = 0
        if pos < n and line[pos] != FILLED:
            total += cnt(pos + 1, b)
            if total > cap:
                return total
        c = clues[b]
        if pos + c <= n and all(line[i] != EMPTY for i in range(pos, pos + c)):
            nxt = pos + c + 1 if pos + c < n else n
            if pos + c == n or line[pos + c] != FILLED:
                total += cnt(nxt, b + 1)
        return total

    return cnt(0, 0)


def enum_placements(line, clues, cap):
    """All feasible placements (list of [(start,end),...]) or None if > cap."""
    n, k = len(line), len(clues)
    out, cur = [], []

    def rec(j, pos):
        if len(out) > cap:
            return
        if j == k:
            if any(line[i] == FILLED for i in range(pos, n)):
                return
            out.append(list(cur))
            return
        c = clues[j]
        for s in range(pos, n - c + 1):
            if any(line[i] == FILLED for i in range(pos, s)):
                break
            if any(line[i] == EMPTY for i in range(s, s + c)):
                if line[s] == FILLED:
                    break
                continue
            cur.append((s, s + c))
            rec(j + 1, s + c + 1)
            cur.pop()
            if len(out) > cap:
                return
            if line[s] == FILLED:
                break

    rec(0, 0)
    return None if len(out) > cap else out


# ---------------------------------------------------------------- propagation

class Budget:
    def __init__(self, line_limit, deadline):
        self.line_solves = 0
        self.line_limit = line_limit
        self.deadline = deadline

    def exceeded(self):
        return (self.line_solves > self.line_limit or
                (self.deadline is not None and time.monotonic() > self.deadline))


def propagate(w, h, rows, cols, grid, budget, dirty_rows=None, dirty_cols=None):
    """Line-solve dirty lines to a fixed point.
    Returns 'solved' | 'stuck' | 'contradiction' | 'budget'."""
    from collections import deque
    rq = deque(range(h)) if dirty_rows is None else deque(dirty_rows)
    cq = deque(range(w)) if dirty_cols is None else deque(dirty_cols)
    in_r, in_c = [False] * h, [False] * w
    for y in rq:
        in_r[y] = True
    for x in cq:
        in_c[x] = True
    while rq or cq:
        while rq:
            y = rq.popleft()
            in_r[y] = False
            line = tuple(grid[y])
            if UNKNOWN not in line:
                continue
            budget.line_solves += 1
            if budget.exceeded():
                return "budget"
            forced, ok = line_solve(line, rows[y])
            if not ok:
                return "contradiction"
            for x in range(w):
                if forced[x] != line[x]:
                    grid[y][x] = forced[x]
                    if not in_c[x]:
                        in_c[x] = True
                        cq.append(x)
        while cq:
            x = cq.popleft()
            in_c[x] = False
            line = tuple(grid[y][x] for y in range(h))
            if UNKNOWN not in line:
                continue
            budget.line_solves += 1
            if budget.exceeded():
                return "budget"
            forced, ok = line_solve(line, cols[x])
            if not ok:
                return "contradiction"
            for y in range(h):
                if forced[y] != line[y]:
                    grid[y][x] = forced[y]
                    if not in_r[y]:
                        in_r[y] = True
                        rq.append(y)
    for row in grid:
        if UNKNOWN in row:
            return "stuck"
    return "solved" if verify(w, h, rows, cols, grid) else "contradiction"


def line_solvable_only(w, h, rows, cols):
    """True iff line propagation alone (no search) finishes the puzzle."""
    grid = [[UNKNOWN] * w for _ in range(h)]
    budget = Budget(10 ** 9, None)
    return propagate(w, h, rows, cols, grid, budget) == "solved"


def _copy(grid):
    return [row[:] for row in grid]


def probe_line(w, h, rows, cols, grid, budget, is_row, idx):
    """Probe every unknown cell of one line both ways. Returns status after
    re-propagation, or 'changed' if cells were forced (caller re-propagates)."""
    if budget.exceeded():
        return "budget"
    line_cells = [(idx, x) for x in range(w)] if is_row else [(y, idx) for y in range(h)]
    changed_any = False
    for (y, x) in line_cells:
        if grid[y][x] != UNKNOWN or budget.exceeded():
            continue
        results = []
        for v in (FILLED, EMPTY):
            g = _copy(grid)
            g[y][x] = v
            st = propagate(w, h, rows, cols, g, budget, dirty_rows=[y], dirty_cols=[x])
            results.append((v, st, g))
            if budget.exceeded():
                return "budget"
        (v0, s0, g0), (v1, s1, g1) = results
        if s0 == "solved":
            grid[:] = g0
            return "solved"
        if s1 == "solved":
            grid[:] = g1
            return "solved"
        if s0 == "contradiction" and s1 == "contradiction":
            return "contradiction"
        if s0 == "contradiction":
            grid[:] = g1
            changed_any = True
            continue
        if s1 == "contradiction":
            grid[:] = g0
            changed_any = True
            continue
        # consensus: cells both trials agree on are forced
        for yy in range(h):
            for xx in range(w):
                if grid[yy][xx] == UNKNOWN and g0[yy][xx] != UNKNOWN and g0[yy][xx] == g1[yy][xx]:
                    grid[yy][xx] = g0[yy][xx]
                    changed_any = True
    return "changed" if changed_any else "stuck"

# ---------------------------------------------------------------- search (pure backend)


def _pick_branch(w, h, rows, cols, grid, budget, cap=2000):
    """Line with the fewest feasible placements (>1). Returns
    (is_row, idx, placements_or_None, count)."""
    best = None
    for y in range(h):
        line = tuple(grid[y])
        if UNKNOWN not in line:
            continue
        c = count_placements(line, rows[y], cap)
        if c > 1 and (best is None or c < best[3]):
            best = (True, y, None, c)
            if c == 2:
                break
    if best is None or best[3] != 2:
        for x in range(w):
            line = tuple(grid[y][x] for y in range(h))
            if UNKNOWN not in line:
                continue
            c = count_placements(line, cols[x], cap)
            if c > 1 and (best is None or c < best[3]):
                best = (False, x, None, c)
                if c == 2:
                    break
    if best is None:
        return None
    is_row, idx, _, c = best
    line = tuple(grid[idx]) if is_row else tuple(grid[y][idx] for y in range(h))
    clues = rows[idx] if is_row else cols[idx]
    placements = enum_placements(line, clues, cap) if c <= cap else None
    return is_row, idx, placements, c


def _dfs(w, h, rows, cols, grid, budget, depth=0):
    st = propagate(w, h, rows, cols, grid, budget)
    if st == "solved":
        return grid
    if st != "stuck":
        return None
    # Probe the most-constrained line a few times before branching: on random
    # puzzles this often forces cells that plain propagation cannot.
    branch = _pick_branch(w, h, rows, cols, grid, budget)
    if branch is None:
        return None
    is_row, idx, placements, _cnt = branch
    if placements is None:
        # Too many placements to enumerate: probe this line, then cell-branch.
        st2 = probe_line(w, h, rows, cols, grid, budget, is_row, idx)
        if st2 == "solved":
            return grid
        if st2 in ("contradiction", "budget"):
            return None
        if st2 == "changed":
            return _dfs(w, h, rows, cols, grid, budget, depth + 1)
        # fall through to cell branching on this line
        cells = ([(idx, x) for x in range(w) if grid[idx][x] == UNKNOWN] if is_row
                 else [(y, idx) for y in range(h) if grid[y][idx] == UNKNOWN])
        if not cells:
            return None
        y, x = cells[len(cells) // 2]
        for v in (FILLED, EMPTY):
            if budget.exceeded():
                return None
            g = _copy(grid)
            g[y][x] = v
            r = _dfs(w, h, rows, cols, g, budget, depth + 1)
            if r is not None:
                return r
        return None
    # Line branching: try each placement of the chosen line.
    for pl in placements:
        if budget.exceeded():
            return None
        g = _copy(grid)
        if is_row:
            for x in range(w):
                g[idx][x] = EMPTY
            for (s, e) in pl:
                for x in range(s, e):
                    g[idx][x] = FILLED
        else:
            for y in range(h):
                g[y][idx] = EMPTY
            for (s, e) in pl:
                for y in range(s, e):
                    g[y][idx] = FILLED
        r = _dfs(w, h, rows, cols, g, budget, depth + 1)
        if r is not None:
            return r
    return None


def solve_pure(w, h, rows, cols, time_limit=60.0, line_limit=2_000_000):
    grid = [[UNKNOWN] * w for _ in range(h)]
    deadline = time.monotonic() + time_limit if time_limit else None
    budget = Budget(line_limit, deadline)
    t0 = time.monotonic()
    sol = _dfs(w, h, rows, cols, grid, budget)
    dt = time.monotonic() - t0
    if sol is not None and verify(w, h, rows, cols, sol):
        return sol, True, dt, budget.line_solves
    return [[EMPTY] * w for _ in range(h)], False, dt, budget.line_solves


# ---------------------------------------------------------------- CP-SAT backend


def solve_cpsat(w, h, rows, cols, time_limit=30.0, seed=1):
    """Encode each line as a finite automaton over its block lengths and let
    CP-SAT find a satisfying grid. Deterministic: 1 worker, fixed seed."""
    try:
        from ortools.sat.python import cp_model
    except ImportError:
        return None, False, 0.0, False
    t0 = time.monotonic()
    model = cp_model.CpModel()
    x = [[model.NewBoolVar(f"c{y}_{xx}") for xx in range(w)] for y in range(h)]

    def add_line(cells, clues):
        k = len(clues)
        # state (b, t): b blocks completed-or-started, t cells placed in block b
        # (t == 0 means "in the gap before block b"). State ids:
        off = []
        s = 0
        for b in range(k):
            off.append(s)
            s += clues[b] + 1
        final_state = s  # (k, 0)
        total_states = s + 1

        def sid(b, t):
            return final_state if b == k else off[b] + t

        trans = []
        for b in range(k):
            c = clues[b]
            # gap before block b
            trans.append((sid(b, 0), 0, sid(b, 0)))
            trans.append((sid(b, 0), 1, sid(b, 1)))
            for t in range(1, c):
                trans.append((sid(b, t), 1, sid(b, t + 1)))
            # block complete: next cell must be a gap
            trans.append((sid(b, c), 0, sid(b + 1, 0)))
        trans.append((final_state, 0, final_state))
        finals = {final_state}
        if k:
            finals.add(sid(k - 1, clues[k - 1]))  # last block ends at line end
        model.AddAutomaton(cells, sid(0, 0), sorted(finals), trans)

    for y in range(h):
        add_line(x[y], rows[y])
    for xx in range(w):
        add_line([x[y][xx] for y in range(h)], cols[xx])
    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = float(time_limit)
    solver.parameters.num_search_workers = 1
    solver.parameters.random_seed = seed
    status = solver.Solve(model)
    dt = time.monotonic() - t0
    if status in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        grid = [[FILLED if solver.Value(x[y][xx]) else EMPTY for xx in range(w)]
                for y in range(h)]
        if verify(w, h, rows, cols, grid):
            return grid, True, dt, True
    return [[EMPTY] * w for _ in range(h)], False, dt, True


# ---------------------------------------------------------------- driver


def solve_one(w, h, rows, cols, backend="auto", time_limit=30.0):
    """Returns (grid, solved, seconds, info)."""
    if backend in ("auto", "cp_sat"):
        grid, ok, dt, available = solve_cpsat(w, h, rows, cols, time_limit)
        if ok:
            return grid, True, dt, "cp_sat"
        if backend == "cp_sat" or available:
            # CP-SAT ran and could not solve it in the limit. The pure
            # solver never solved a puzzle CP-SAT timed out on in testing,
            # so running it afterwards would only burn wall budget.
            return grid, False, dt, "cp_sat"
        # OR-Tools is not installed: fall back to the pure solver.
        grid, ok, dt2, work = solve_pure(w, h, rows, cols, time_limit)
        return grid, ok, dt + dt2, f"pure (no ortools, {work} line solves)"
    grid, ok, dt, work = solve_pure(w, h, rows, cols, time_limit)
    return grid, ok, dt, f"pure({work} line solves)"


def solve_file(in_path, out_path, backend, time_limit):
    with open(in_path) as f:
        w, h, rows, cols = parse_puzzle(f.read())
    grid, ok, dt, info = solve_one(w, h, rows, cols, backend, time_limit)
    if out_path:
        os.makedirs(os.path.dirname(os.path.abspath(out_path)), exist_ok=True)
        with open(out_path, "w") as f:
            f.write(grid_text(grid))
    else:
        sys.stdout.write(grid_text(grid))
    print(f"{in_path}: {w}x{h} solved={ok} {dt:.2f}s [{info}]", file=sys.stderr)
    return ok


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("puzzle", nargs="?", help="puzzle.txt to solve")
    ap.add_argument("output", nargs="?", help="solution.txt to write")
    ap.add_argument("--input-dir", help="batch input dir (<id>/puzzle.txt)")
    ap.add_argument("--output-dir", help="batch output dir (<id>/solution.txt)")
    ap.add_argument("--backend", choices=["auto", "cp_sat", "pure"], default="auto")
    ap.add_argument("--time-limit", type=float, default=30.0,
                    help="seconds per puzzle (default 30)")
    ap.add_argument("--total-time", type=float, default=None,
                    help="total seconds for a whole batch run; puzzles are "
                    "attempted smallest-first and the remaining budget is "
                    "shared, so cheap wins are banked before hard puzzles "
                    "eat the wall. Default: no total cap.")
    args = ap.parse_args(argv)
    in_dir = args.input_dir or os.environ.get("MAKEFUN_INPUT_DIR")
    out_dir = args.output_dir or os.environ.get("MAKEFUN_OUTPUT_DIR")
    if in_dir:
        out_dir = out_dir or "output"
        ids = sorted(os.listdir(in_dir))
        # smallest first: bank the cheap wins before the hard puzzles.
        def _cells(pid):
            with open(os.path.join(in_dir, pid, "puzzle.txt")) as f:
                w, h, _, _ = parse_puzzle(f.read())
            return w * h
        ids.sort(key=_cells)
        solved = 0
        remaining = args.total_time
        for pid in ids:
            ptxt = os.path.join(in_dir, pid, "puzzle.txt")
            if not os.path.isfile(ptxt):
                continue
            limit = args.time_limit
            if remaining is not None:
                if remaining <= 0.5:
                    # out of wall budget: still write a valid-format answer
                    with open(ptxt) as f:
                        w, h, _, _ = parse_puzzle(f.read())
                    os.makedirs(os.path.join(out_dir, pid), exist_ok=True)
                    with open(os.path.join(out_dir, pid, "solution.txt"), "w") as f:
                        f.write("".join("." * w + "\n" for _ in range(h)))
                    print(f"{ptxt}: skipped (total budget spent)", file=sys.stderr)
                    continue
                limit = min(limit, remaining)
            t0 = time.monotonic()
            ok = solve_file(ptxt, os.path.join(out_dir, pid, "solution.txt"),
                            args.backend, limit)
            if remaining is not None:
                remaining -= time.monotonic() - t0
            solved += 1 if ok else 0
        print(f"batch: {solved}/{len(ids)} solved", file=sys.stderr)
        return 0
    if not args.puzzle:
        ap.error("give a puzzle.txt, or --input-dir for batch mode")
    out = args.output
    if out is None:
        out = os.path.join(os.path.dirname(os.path.abspath(args.puzzle)), "solution.txt")
    ok = solve_file(args.puzzle, out, args.backend, args.time_limit)
    return 0 if ok else 0


if __name__ == "__main__":
    sys.exit(main())
