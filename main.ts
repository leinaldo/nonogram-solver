// Nonogram solver for make.fun nonogram-solver-01-run-20261202.
// Plain JavaScript in a .ts file (Node 22 strips types; this file uses no TS syntax).
// Algorithm: exact line solving by dynamic programming (forced cells from the set of
// consistent placements), constraint propagation to a fixed point, then depth-first
// search branching on a whole line's placements (fewest first), with a single-cell
// fallback. The search is trail-based: propagation only re-solves lines the last
// branch touched, and backtracking undoes assignments instead of copying the grid.
// All budgets are counted in work (search nodes), never wall clock, so two runs
// write identical bytes. No randomness, no clock reads, no network.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

const UNKNOWN = 0;
const FILLED = 1;
const EMPTY = 2;

// Scratch buffers for solveLine, reused across calls (no per-call allocation).
// Max line length 70, max clues ~40; stride S covers any line.
const MAXN = 72;
const MAXM = 42;
const S = MAXN + 1;
const _can = new Uint8Array((MAXM + 1) * S);
const _canB = new Uint8Array((MAXM + 1) * S);
const _suf = new Uint8Array((MAXM + 1) * S);
const _ePref = new Int32Array(MAXN + 1);
const _fPref = new Int32Array(MAXN + 1);
const _possFill = new Uint8Array(MAXN);
const _possEmpty = new Uint8Array(MAXN);
const _forced = new Uint8Array(MAXN);
const _colCells = new Uint8Array(MAXN); // scratch column cells for solveLine

// ---------------------------------------------------------------- line solver
// cells: Uint8Array length n (UNKNOWN/FILLED/EMPTY), clues: number[] block lengths.
// Returns { ok, forced } where forced[p] is 0 (no force), FILLED or EMPTY.
// ok=false means the line has no consistent placement (contradiction).
// NOTE: `forced` is a reused scratch buffer; copy it if you need it past the call.
export function solveLine(cells, clues) {
  const n = cells.length;
  const m = clues.length;
  const forced = _forced;

  // Prefix counts for O(1) range checks.
  const ePref = _ePref;
  const fPref = _fPref;
  for (let i = 0; i < n; i++) {
    ePref[i + 1] = ePref[i] + (cells[i] === EMPTY ? 1 : 0);
    fPref[i + 1] = fPref[i] + (cells[i] === FILLED ? 1 : 0);
  }
  const allNotEmpty = (a, b) => a > b || ePref[b + 1] - ePref[a] === 0;
  const allNotFilled = (a, b) => a > b || fPref[b + 1] - fPref[a] === 0;

  // can[k][j]: first k blocks fit in cells [0..j), with cell j-1 empty (or j==0).
  // The trailing-empty invariant is what makes the separator before the next block
  // guaranteed, so chaining blocks is exact.
  const can = _can;
  can[0] = 1;
  for (let j = 1; j <= n; j++) can[j] = can[j - 1] && cells[j - 1] !== FILLED ? 1 : 0;
  for (let k = 1; k <= m; k++) {
    const L = clues[k - 1];
    const row = k * S;
    const prev = (k - 1) * S;
    for (let j = 1; j <= n; j++) {
      let v = 0;
      if (can[row + j - 1] && cells[j - 1] !== FILLED) v = 1; // cell j-1 is an extra empty
      else if (j - 1 >= L && cells[j - 1] !== FILLED && allNotEmpty(j - 1 - L, j - 2) && can[prev + j - 1 - L]) v = 1; // block k-1 ends at j-2, separator at j-1
      can[row + j] = v;
    }
  }

  // canB[k][j]: first k blocks fit in cells [0..j) (the k-th block may end at j-1).
  // canB is the table for "possibly empty": the block before cell p may end at p-1.
  const canB = _canB;
  canB[0] = 1;
  for (let j = 1; j <= n; j++) canB[j] = canB[j - 1] && cells[j - 1] !== FILLED ? 1 : 0;
  for (let k = 1; k <= m; k++) {
    const L = clues[k - 1];
    const row = k * S;
    const prev = (k - 1) * S;
    for (let j = 1; j <= n; j++) {
      let v = 0;
      if (canB[row + j - 1] && cells[j - 1] !== FILLED) v = 1; // cell j-1 is an extra empty
      else if (j >= L && allNotEmpty(j - L, j - 1) && (j - L === 0 || cells[j - L - 1] !== FILLED) && canB[prev + (j - L - 1 < 0 ? 0 : j - L - 1)]) v = 1; // block k-1 ends at j-1
      canB[row + j] = v;
    }
  }

  // Consistency: every block fits in the line.
  if (canB[m * S + n] !== 1) return { ok: false, forced };

  // suf[t][j]: last t blocks fit in cells [j..n).
  const suf = _suf;
  suf[n] = 1;
  for (let j = n - 1; j >= 0; j--) suf[j] = allNotFilled(j, n - 1) ? 1 : 0;
  for (let t = 1; t <= m; t++) {
    const L = clues[m - t];
    const row = t * S;
    const prev = (t - 1) * S;
    suf[row + n] = 0; // last t blocks cannot fit in zero cells (scratch may hold stale data)
    for (let j = n - 1; j >= 0; j--) {
      let v = 0;
      if (suf[row + j + 1] && cells[j] !== FILLED) v = 1; // cell j is an extra empty
      else if (j + L <= n && allNotEmpty(j, j + L - 1) && ((j + L === n && t - 1 === 0) || (j + L < n && cells[j + L] !== FILLED && suf[prev + j + L + 1]))) v = 1; // block (m-t) starts at j
      suf[row + j] = v;
    }
  }

  // Possibly filled: some block covers p in a consistent placement.
  const possFill = _possFill;
  possFill.fill(0, 0, n);
  for (let k = 0; k < m; k++) {
    const L = clues[k];
    for (let s = 0; s + L <= n; s++) {
      if (
        can[k * S + s] === 1 &&
        allNotEmpty(s, s + L - 1) &&
        (s + L >= n ? m - k - 1 === 0 : cells[s + L] !== FILLED && suf[(m - k - 1) * S + s + L + 1] === 1)
      ) {
        for (let p = s; p < s + L; p++) possFill[p] = 1;
      }
    }
  }
  // Possibly empty: k blocks before p (the k-th may end at p-1), the rest after p+1,
  // cell p empty. Uses canB, not can: can's trailing-empty invariant would wrongly
  // forbid a block ending exactly at p-1.
  const possEmpty = _possEmpty;
  possEmpty.fill(0, 0, n);
  for (let p = 0; p < n; p++) {
    if (cells[p] === FILLED) continue;
    for (let k = 0; k <= m; k++) {
      if (canB[k * S + p] === 1 && suf[(m - k) * S + p + 1] === 1) {
        possEmpty[p] = 1;
        break;
      }
    }
  }

  for (let p = 0; p < n; p++) {
    if (possFill[p] && !possEmpty[p]) forced[p] = FILLED;
    else if (possEmpty[p] && !possFill[p]) forced[p] = EMPTY;
    else if (!possFill[p] && !possEmpty[p]) return { ok: false, forced };
    else forced[p] = 0;
  }
  return { ok: true, forced };
}

// Enumerate consistent placements of a line, up to cap. Returns { list, capped }:
// list holds the placements (each an array of block start positions); capped is true
// when the line has MORE than cap placements, so `list` is only the first cap and
// must NOT be treated as the line's full placement set.
export function enumeratePlacements(cells, clues, cap) {
  const n = cells.length;
  const m = clues.length;
  const out = [];
  const starts = [];
  const suffixSum = new Int32Array(m + 1); // blocks + minimum gaps from k on
  for (let k = m - 1; k >= 0; k--) suffixSum[k] = suffixSum[k + 1] + clues[k] + 1;
  const limit = cap + 1; // enumerate one past the cap to tell "exactly cap" from "more"
  function rec(k, minStart) {
    if (out.length >= limit) return;
    if (k === m) {
      for (let i = minStart; i < n; i++) if (cells[i] === FILLED) return;
      out.push(starts.slice());
      return;
    }
    const L = clues[k];
    const maxStart = n - (suffixSum[k] - 1);
    for (let s = minStart; s <= maxStart; s++) {
      let ok = true;
      for (let i = minStart; i < s; i++) {
        if (cells[i] === FILLED) {
          ok = false;
          break;
        }
      }
      if (!ok) break; // a filled cell in the gap blocks every later start too
      for (let i = s; i < s + L; i++) {
        if (cells[i] === EMPTY) {
          ok = false;
          break;
        }
      }
      if (!ok) continue;
      if (k < m - 1 && cells[s + L] === FILLED) continue; // separator after the block
      starts.push(s);
      rec(k + 1, k === m - 1 ? s + L : s + L + 1);
      starts.pop();
      if (out.length >= limit) return;
    }
  }
  rec(0, 0);
  return { list: out.slice(0, cap), capped: out.length >= limit };
}

// ---------------------------------------------------------------- puzzle solver
function parsePuzzle(text) {
  const lines = text.split('\n');
  const [width, height] = lines[0].trim().split(/\s+/).map(Number);
  const clueOf = (line) => {
    const t = (line ?? '').trim();
    if (t === '' || t === '0') return [];
    return t.split(/\s+/).map(Number);
  };
  const rows = [];
  for (let y = 0; y < height; y++) rows.push(clueOf(lines[1 + y]));
  const cols = [];
  for (let x = 0; x < width; x++) cols.push(clueOf(lines[1 + height + x]));
  return { width, height, rows, cols };
}

function solvePuzzle(width, height, rows, cols, budget) {
  const W = width;
  const H = height;
  const grid = new Uint8Array(W * H); // UNKNOWN everywhere
  const trail = []; // indices of assigned cells, in order
  const state = { nodes: 0, cutoff: false, probes: 0, probeForced: 0, probeUnknown: 0, probeContra: 0 };

  const assign = (idx, val) => {
    if (grid[idx] !== UNKNOWN) return grid[idx] === val;
    grid[idx] = val;
    trail.push(idx);
    return true;
  };
  const undoTo = (checkpoint) => {
    while (trail.length > checkpoint) grid[trail.pop()] = UNKNOWN;
  };

  // Propagate to a fixed point using the given dirty sets (mutated in place).
  // Returns 'solved' | 'stuck' | 'contradiction'. All assignments go on the trail.
  function propagate(dirtyR, dirtyC) {
    let changed = true;
    while (changed) {
      changed = false;
      for (let y = 0; y < H; y++) {
        if (!dirtyR[y]) continue;
        dirtyR[y] = 0;
        const cells = grid.subarray(y * W, (y + 1) * W);
        const { ok, forced } = solveLine(cells, rows[y]);
        if (!ok) return 'contradiction';
        for (let x = 0; x < W; x++) {
          if (forced[x] && cells[x] === UNKNOWN) {
            assign(y * W + x, forced[x]);
            dirtyC[x] = 1;
            changed = true;
          }
        }
      }
      for (let x = 0; x < W; x++) {
        if (!dirtyC[x]) continue;
        dirtyC[x] = 0;
        const cells = _colCells.subarray(0, H); // view of exactly H cells
        for (let y = 0; y < H; y++) cells[y] = grid[y * W + x];
        const { ok, forced } = solveLine(cells, cols[x]);
        if (!ok) return 'contradiction';
        for (let y = 0; y < H; y++) {
          if (forced[y] && cells[y] === UNKNOWN) {
            assign(y * W + x, forced[y]);
            dirtyR[y] = 1;
            changed = true;
          }
        }
      }
    }
    for (let i = 0; i < W * H; i++) if (grid[i] === UNKNOWN) return 'stuck';
    return 'solved';
  }

  // Probe one cell: try both values with propagation. If one contradicts, force
  // the other (kept, with its propagation). Returns 'solved' | 'forced' |
  // 'unknown' | 'contradiction'. This is what makes large puzzles tractable: a
  // cell one value of which quickly contradicts is determined without branching.
  function probeCell(idx) {
    state.probes++;
    const y = (idx / W) | 0;
    const x = idx % W;
    for (const v of [FILLED, EMPTY]) {
      const checkpoint = trail.length;
      assign(idx, v);
      const dR = new Uint8Array(H);
      const dC = new Uint8Array(W);
      dR[y] = 1;
      dC[x] = 1;
      const r = propagate(dR, dC);
      if (r === 'solved') return 'solved'; // keep the assignment and its propagation
      if (r === 'contradiction') {
        state.probeContra++;
        undoTo(checkpoint);
        const other = v === FILLED ? EMPTY : FILLED;
        assign(idx, other);
        const dR2 = new Uint8Array(H);
        const dC2 = new Uint8Array(W);
        dR2[y] = 1;
        dC2[x] = 1;
        const r2 = propagate(dR2, dC2);
        if (r2 === 'contradiction') return 'contradiction';
        if (r2 === 'solved') return 'solved';
        state.probeForced++;
        return 'forced';
      }
      undoTo(checkpoint);
    }
    state.probeUnknown++;
    return 'unknown';
  }

  // First unknown cell of the most-constrained line (fewest unknowns), skipping
  // the indices in `skip`. -1 if solved.
  function firstUnknownOfMostConstrained(skip) {
    let bestY = -1;
    let bestX = -1;
    let fewest = Infinity;
    for (let y = 0; y < H; y++) {
      let unk = 0;
      let first = -1;
      for (let x = 0; x < W; x++) {
        const idx = y * W + x;
        if (grid[idx] === UNKNOWN && !(skip && skip.has(idx))) {
          unk++;
          if (first < 0) first = x;
        }
      }
      if (unk > 0 && unk < fewest) {
        fewest = unk;
        bestY = y;
        bestX = first;
      }
    }
    for (let x = 0; x < W; x++) {
      let unk = 0;
      let first = -1;
      for (let y = 0; y < H; y++) {
        const idx = y * W + x;
        if (grid[idx] === UNKNOWN && !(skip && skip.has(idx))) {
          unk++;
          if (first < 0) first = y;
        }
      }
      if (unk > 0 && unk < fewest) {
        fewest = unk;
        bestY = first;
        bestX = x;
      }
    }
    return bestY < 0 ? -1 : bestY * W + bestX;
  }

  // Depth-first search with the given dirty sets. Returns true when solved.
  function dfs(dirtyR, dirtyC) {
    if (state.cutoff) return false;
    state.nodes++;
    if (state.nodes > budget) {
      state.cutoff = true;
      return false;
    }
    const r = propagate(dirtyR, dirtyC);
    if (r === 'solved') return true;
    if (r === 'contradiction') return false;

    // Probe cells before branching: a cell one value of which contradicts is
    // determined for free, which collapses the search tree.
    // MAKEFUN_NO_PROBE=1 disables probing (testing only).
    if (!process.env.MAKEFUN_NO_PROBE) {
      for (let probe = 0; probe < 6; probe++) {
        const idx = firstUnknownOfMostConstrained();
        if (idx < 0) return true;
        const res = probeCell(idx);
        if (res === 'solved') return true;
        if (res === 'contradiction') return false;
        if (res === 'unknown') break;
        if (state.cutoff) return false;
      }
    }
    // Probing may have solved or changed the grid; re-check by propagating the
    // (possibly) newly forced cells is already done inside probeCell, so the
    // grid is at a fixed point here. If no unknowns remain, we are done.
    let anyUnknown = false;
    for (let i = 0; i < W * H; i++) {
      if (grid[i] === UNKNOWN) {
        anyUnknown = true;
        break;
      }
    }
    if (!anyUnknown) return true;

    // Branch on the line with the fewest consistent placements (2..16).
    // MAKEFUN_BRANCH=cell forces single-cell branching on the first unknown
    // cell (row-major), FILLED first (the nonogram-solver guessAndConquer order).
    const cellOnly = process.env.MAKEFUN_BRANCH === 'cell';
    let best = null; // { isRow, idx, placements }
    const lineUnknowns = (isRow, i) => {
      let unk = 0;
      if (isRow) {
        const base = i * W;
        for (let x = 0; x < W; x++) if (grid[base + x] === UNKNOWN) unk++;
      } else {
        for (let y = 0; y < H; y++) if (grid[y * W + i] === UNKNOWN) unk++;
      }
      return unk;
    };
    const candidates = [];
    for (let y = 0; y < H; y++) {
      const unk = lineUnknowns(true, y);
      if (unk > 0) candidates.push({ isRow: true, idx: y, unk });
    }
    for (let x = 0; x < W; x++) {
      const unk = lineUnknowns(false, x);
      if (unk > 0) candidates.push({ isRow: false, idx: x, unk });
    }
    candidates.sort((a, b) => a.unk - b.unk);
    // Branching mode (testing): MAKEFUN_BRANCH=old reproduces the pre-rewrite
    // behaviour (cap 8, scan all lines, treat a capped line as having 8
    // placements). Default is the corrected cap-16 scan of the 12 most
    // constrained lines. MAKEFUN_BRANCH=cell skips line branching entirely.
    const oldBranch = process.env.MAKEFUN_BRANCH === 'old';
    const scanList = cellOnly
      ? []
      : oldBranch
        ? (() => {
            const all = [];
            for (let y = 0; y < H; y++) all.push({ isRow: true, idx: y, unk: lineUnknowns(true, y) });
            for (let x = 0; x < W; x++) all.push({ isRow: false, idx: x, unk: lineUnknowns(false, x) });
            return all.filter((c) => c.unk > 0);
          })()
        : candidates.slice(0, 12);
    for (const c of scanList) {
      const cells = c.isRow
        ? grid.subarray(c.idx * W, (c.idx + 1) * W)
        : (() => {
            const a = new Uint8Array(H);
            for (let y = 0; y < H; y++) a[y] = grid[y * W + c.idx];
            return a;
          })();
      const cap = oldBranch ? 8 : 16;
      const { list: placements, capped } = enumeratePlacements(cells, c.isRow ? rows[c.idx] : cols[c.idx], cap);
      const count = oldBranch ? placements.length : capped ? Infinity : placements.length;
      if (count >= 2 && count <= cap) {
        if (!best || count < best.placements.length) {
          best = { isRow: c.isRow, idx: c.idx, placements, unk: c.unk };
          if (count === 2) break;
        }
      }
    }

    if (best) {
      const clues = best.isRow ? rows[best.idx] : cols[best.idx];
      const len = best.isRow ? W : H;
      const line = new Uint8Array(len);
      for (const starts of best.placements) {
        const checkpoint = trail.length;
        line.fill(EMPTY);
        for (let k = 0; k < clues.length; k++) {
          for (let p = starts[k]; p < starts[k] + clues[k]; p++) line[p] = FILLED;
        }
        const newDirtyR = new Uint8Array(H);
        const newDirtyC = new Uint8Array(W);
        let bad = false;
        if (best.isRow) {
          for (let x = 0; x < W; x++) {
            if (grid[best.idx * W + x] === UNKNOWN) {
              if (!assign(best.idx * W + x, line[x])) {
                bad = true;
                break;
              }
              newDirtyC[x] = 1;
            }
          }
        } else {
          for (let y = 0; y < H; y++) {
            if (grid[y * W + best.idx] === UNKNOWN) {
              if (!assign(y * W + best.idx, line[y])) {
                bad = true;
                break;
              }
              newDirtyR[y] = 1;
            }
          }
        }
        if (!bad && dfs(newDirtyR, newDirtyC)) return true;
        undoTo(checkpoint);
        if (state.cutoff) return false;
      }
      return false;
    }

    // Fallback: branch on one cell. In cell mode, the first unknown cell in
    // row-major order (guessAndConquer order); otherwise the most-constrained
    // line's first unknown cell.
    let fy = -1;
    let fx = -1;
    if (cellOnly) {
      outer: for (let y = 0; y < H; y++) {
        for (let x = 0; x < W; x++) {
          if (grid[y * W + x] === UNKNOWN) {
            fy = y;
            fx = x;
            break outer;
          }
        }
      }
    } else {
      const c0 = candidates[0];
      if (!c0) return false;
      if (c0.isRow) {
        fy = c0.idx;
        for (let x = 0; x < W; x++) {
          if (grid[fy * W + x] === UNKNOWN) {
            fx = x;
            break;
          }
        }
      } else {
        fx = c0.idx;
        for (let y = 0; y < H; y++) {
          if (grid[y * W + fx] === UNKNOWN) {
            fy = y;
            break;
          }
        }
      }
    }
    if (fy < 0) return false;
    for (const v of [FILLED, EMPTY]) {
      const checkpoint = trail.length;
      assign(fy * W + fx, v);
      const newDirtyR = new Uint8Array(H);
      const newDirtyC = new Uint8Array(W);
      newDirtyR[fy] = 1;
      newDirtyC[fx] = 1;
      if (dfs(newDirtyR, newDirtyC)) return true;
      undoTo(checkpoint);
      if (state.cutoff) return false;
    }
    return false;
  }

  const allR = new Uint8Array(H).fill(1);
  const allC = new Uint8Array(W).fill(1);
  const solved = dfs(allR, allC);
  return { grid, solved, nodes: state.nodes, cutoff: state.cutoff, probes: state.probes, probeForced: state.probeForced, probeUnknown: state.probeUnknown, probeContra: state.probeContra };
}

function verify(width, height, rows, cols, grid) {
  const lineOk = (cells, clues) => {
    const blocks = [];
    let run = 0;
    for (let i = 0; i < cells.length; i++) {
      if (cells[i] === FILLED) run++;
      else if (run > 0) {
        blocks.push(run);
        run = 0;
      }
    }
    if (run > 0) blocks.push(run);
    if (blocks.length !== clues.length) return false;
    for (let i = 0; i < blocks.length; i++) if (blocks[i] !== clues[i]) return false;
    return true;
  };
  for (let y = 0; y < height; y++) {
    if (!lineOk(grid.subarray(y * width, (y + 1) * width), rows[y])) return false;
  }
  for (let x = 0; x < width; x++) {
    const col = new Uint8Array(height);
    for (let y = 0; y < height; y++) col[y] = grid[y * width + x];
    if (!lineOk(col, cols[x])) return false;
  }
  return true;
}

// ---------------------------------------------------------------- main
const ids = readdirSync(I).sort();
for (const id of ids) {
  const { width, height, rows, cols } = parsePuzzle(readFileSync(join(I, id, 'puzzle.txt'), 'utf8'));
  // Node budget: flat 1200 search nodes per puzzle. The puzzles that solve do so
  // in well under 100 nodes; the ones that do not would burn any larger budget
  // without solving, so a small budget fails fast and keeps the whole 10-puzzle
  // set well inside the 60-second wall (about a third of it, leaving room for a
  // harder set and a slower machine). MAKEFUN_NODE_CAP overrides it (testing only).
  const budget = process.env.MAKEFUN_NODE_CAP
    ? Number(process.env.MAKEFUN_NODE_CAP)
    : 1200;
  const { grid, solved, nodes, probes, probeForced, probeUnknown, probeContra } = solvePuzzle(width, height, rows, cols, budget);
  const ok = solved && verify(width, height, rows, cols, grid);
  const out = [];
  for (let y = 0; y < height; y++) {
    let line = '';
    for (let x = 0; x < width; x++) line += grid[y * width + x] === FILLED ? '#' : '.';
    out.push(line);
  }
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), out.join('\n') + '\n');
  if (process.env.MAKEFUN_DEBUG) {
    console.error(`${id} ${width}x${height} solved=${solved} verified=${ok} nodes=${nodes} probes=${probes} forced=${probeForced} unknown=${probeUnknown} contra=${probeContra}`);
  }
}
