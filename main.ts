// Nonogram solver — draft v2.
// One program, one run, ten puzzles. Reads /input/<id>/puzzle.txt, writes
// /output/<id>/solution.txt ('#' filled, '.' empty, one line per row).
// Method: exact line solving by forward/backward placement DP, propagation to
// a fixed point, then depth-first search that branches over the whole
// placement list of the most constrained line (fewest consistent placements),
// falling back to single-cell branching when every line is wide open.
// v2 changes vs v1: the full root probing round is gone (it was the dominant
// cost on i005/i006), and search propagation is incremental — a child node
// re-solves only the row/column its branch changed, never the whole grid —
// because at a fixed point only the lines touching a changed cell can move.
// The unknown-cell count is threaded through search instead of rescanned.
// v3 changes vs v2: v2's plain DFS thrashed on i005 (v1's probing had solved
// it in 7 nodes), so branching is now probing with intersection: at a node
// the most constrained line's placements (at most PROBE_MAX) are each
// propagated, the survivors are intersected — any cell every survivor agrees
// on is forced, whatever the line turns out to be — and the search then
// descends into the already-propagated survivors, so probing costs little
// over plain DFS. (v3 also fixed an intersection bug: cells all survivors
// leave UNKNOWN must not be counted as forced.)
// v4 changes vs v3: full cell probing is back, but only at the root and with
// seeded trial propagation (v3's incremental propagation makes each trial
// cost a handful of line solves instead of a whole grid), capped by a
// counted number of trials. v1 showed root cell probing collapses i005;
// the line probing alone does not.
// v5 changes vs v4: at a stuck node, up to four candidate lines are probed
// for forces before branching, not just the single most constrained one —
// a different line may still force cells when the best one yields nothing.
// v6 changes vs v5: cell probing runs up to 40 rounds (was 10) with a
// 150k-trial cap (was 30k). On i005 the forces compound and accelerate
// (round 8 jumps to 116 forces); stopping at 10 rounds cut the collapse
// off just before it finished, and the full 40 rounds solve i005 in ~4s.
// v7 changes vs v6: budget retuned for the 60s wall limit. i007-i010 do not
// collapse under probing (round 0 finds 1 force on i007, round 1 finds 0)
// and their DFS does not converge even with a 100M-unit budget, so the
// total budget is cut to 1.4M units with a 275k phase-1 cap per puzzle:
// i001-i006 still solve inside it (i005 needs 234k), every big puzzle gets
// an equal shot, and the whole run stays comfortably under 60s. Work is
// budgeted by counting line solves and probe trials, never by the wall
// clock, so two runs produce identical bytes.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const UNKNOWN = 0;
const FILLED = 1;
const EMPTY = 2;

// Total work budget for the whole set, in line-solve units. A puzzle that
// exhausts its share is answered with its best partial grid, and unsolved
// puzzles get a second pass over whatever budget is left.
const TOTAL_BUDGET = 1400000;
let workLeft = TOTAL_BUDGET;
let aborted = false;
// Unknown-cell count left by the most recent propagate() call.
let propUnknown = 0;
// Cell-probing trials used by the current puzzle (counted, deterministic).
let probeTrials = 0;
const PROBE_TRIAL_CAP = 150000;

// Scratch buffers reused by every line solve of one puzzle, so the hot loop
// allocates nothing.
function makeScratch(maxL, maxK) {
  return {
    fwd: new Uint8Array((maxK + 1) * (maxL + 1)),
    bwd: new Uint8Array((maxK + 1) * (maxL + 2)),
    cnt: new Int32Array((maxK + 1) * (maxL + 1)),
    prefE: new Int32Array(maxL + 1),
    prefF: new Int32Array(maxL + 1),
    canE: new Uint8Array(maxL),
    mark: new Int32Array(maxL + 1),
    line: new Int8Array(maxL),
    out: new Int8Array(maxL),
    // Dirty flags for propagate, reused across its (sequential, never
    // nested) calls. Sized maxL because both height and width are <= maxL.
    rowDirty: new Uint8Array(maxL),
    colDirty: new Uint8Array(maxL),
  };
}

function parsePuzzle(text) {
  const lines = text.trim().split('\n');
  const parts = lines[0].trim().split(/\s+/);
  const width = Number(parts[0]);
  const height = Number(parts[1]);
  const clue = (l) => (l.trim() === '0' ? [] : l.trim().split(/\s+/).map(Number));
  const rows = [];
  const cols = [];
  for (let y = 0; y < height; y++) rows.push(clue(lines[1 + y]));
  for (let x = 0; x < width; x++) cols.push(clue(lines[1 + height + x]));
  return { width, height, rows, cols };
}

// Solve one line exactly, reusing scratch buffers. `line` holds L cell values,
// `clue` its block lengths. Writes every cell all consistent placements agree
// on into `out` (UNKNOWN where placements disagree). Returns false on
// contradiction, true otherwise.
function solveLine(scr, line, L, clue, out) {
  const k = clue.length;
  workLeft--;
  if (workLeft <= 0) { aborted = true; return true; }
  const prefE = scr.prefE;
  const prefF = scr.prefF;
  const fwd = scr.fwd;
  const bwd = scr.bwd;
  prefE[0] = 0;
  prefF[0] = 0;
  for (let i = 0; i < L; i++) {
    prefE[i + 1] = prefE[i] + (line[i] === EMPTY ? 1 : 0);
    prefF[i + 1] = prefF[i] + (line[i] === FILLED ? 1 : 0);
  }
  // fwd[j][i]: first j blocks fit inside [0, i). Zero the region first: the
  // DP never writes fwd[j][0] for j >= 1 or bwd[j][L] for j < k, and stale
  // scratch would read as feasible there. Prefix checks are inlined (no
  // closures) because this is the hot loop.
  const W = L + 1;
  fwd.fill(0, 0, (k + 1) * W);
  for (let i = 0; i <= L; i++) fwd[i] = prefF[i] === 0 ? 1 : 0;
  for (let j = 1; j <= k; j++) {
    const len = clue[j - 1];
    const base = j * W;
    const prev = base - W;
    for (let i = 1; i <= L; i++) {
      let ok = 0;
      if (fwd[base + i - 1] === 1 && line[i - 1] !== FILLED) ok = 1;
      else {
        const s = i - len;
        if (s >= 0 && prefE[i] - prefE[s] === 0) {
          if (j === 1) { if (fwd[s] === 1) ok = 1; }
          else if (s >= 1 && line[s - 1] !== FILLED && fwd[prev + s - 1] === 1) ok = 1;
        }
      }
      fwd[base + i] = ok;
    }
  }
  if (fwd[k * W + L] !== 1) return false;
  // bwd[j][i]: blocks j..k-1 fit inside [i, L).
  const W2 = L + 2;
  bwd.fill(0, 0, (k + 1) * W2);
  for (let i = 0; i <= L; i++) bwd[k * W2 + i] = prefF[L] - prefF[i] === 0 ? 1 : 0;
  for (let j = k - 1; j >= 0; j--) {
    const len = clue[j];
    const base = j * W2;
    const next = base + W2;
    for (let i = L - 1; i >= 0; i--) {
      let ok = 0;
      if (line[i] !== FILLED && bwd[base + i + 1] === 1) ok = 1;
      else {
        const e = i + len;
        if (e <= L && prefE[e] - prefE[i] === 0) {
          if (j === k - 1) { if (bwd[k * W2 + e] === 1) ok = 1; }
          else if (e < L && line[e] !== FILLED && bwd[next + e + 1] === 1) ok = 1;
        }
      }
      bwd[base + i] = ok;
    }
  }
  // A cell can be empty when some split of the blocks leaves it out.
  const canE = scr.canE;
  for (let c = 0; c < L; c++) {
    canE[c] = 0;
    if (line[c] === FILLED) continue;
    for (let j = 0; j <= k; j++) {
      if (fwd[j * W + c] === 1 && bwd[j * W2 + c + 1] === 1) { canE[c] = 1; break; }
    }
  }
  // A cell can be filled when some block placement covers it.
  const mark = scr.mark;
  for (let c = 0; c <= L; c++) mark[c] = 0;
  for (let j = 0; j < k; j++) {
    const len = clue[j];
    const prev = j * W;
    const next = (j + 1) * W2;
    for (let s = 0; s + len <= L; s++) {
      if (prefE[s + len] - prefE[s] !== 0) continue;
      let left;
      if (j === 0) left = fwd[s] === 1;
      else left = s >= 1 && line[s - 1] !== FILLED && fwd[prev + s - 1] === 1;
      if (!left) continue;
      const e = s + len;
      let right;
      if (j === k - 1) right = bwd[k * W2 + e] === 1;
      else right = e < L && line[e] !== FILLED && bwd[next + e + 1] === 1;
      if (!right) continue;
      mark[s]++;
      mark[e]--;
    }
  }
  let run = 0;
  for (let c = 0; c < L; c++) {
    run += mark[c];
    const canFill = run > 0;
    const canEmpty = canE[c] === 1;
    if (line[c] !== UNKNOWN) {
      if (line[c] === FILLED && !canFill) return false;
      if (line[c] === EMPTY && !canEmpty) return false;
      out[c] = line[c];
      continue;
    }
    if (!canFill && !canEmpty) return false;
    if (canFill && !canEmpty) out[c] = FILLED;
    else if (canEmpty && !canFill) out[c] = EMPTY;
    else out[c] = UNKNOWN;
  }
  return true;
}

// Count the consistent placements of one line, capped at cap + 1 (a count
// above cap reads as "many"). Same DP as solveLine, but counting.
function countPlacements(scr, line, L, clue, cap) {
  const k = clue.length;
  workLeft--;
  if (workLeft <= 0) { aborted = true; return cap + 1; }
  const prefF = scr.prefF;
  const prefE = scr.prefE;
  prefF[0] = 0;
  prefE[0] = 0;
  for (let i = 0; i < L; i++) {
    prefF[i + 1] = prefF[i] + (line[i] === FILLED ? 1 : 0);
    prefE[i + 1] = prefE[i] + (line[i] === EMPTY ? 1 : 0);
  }
  const W = L + 1;
  const cnt = scr.cnt;
  const LIM = cap + 1;
  for (let i = 0; i <= L; i++) cnt[i] = prefF[i] === 0 ? 1 : 0;
  for (let j = 1; j <= k; j++) {
    const len = clue[j - 1];
    const base = j * W;
    const prev = base - W;
    for (let i = 0; i <= L; i++) {
      let v = 0;
      if (i > 0 && cnt[base + i - 1] > 0 && line[i - 1] !== FILLED) v += cnt[base + i - 1];
      const s = i - len;
      if (s >= 0 && prefE[i] - prefE[s] === 0) {
        if (j === 1) v += cnt[s];
        else if (s >= 1 && line[s - 1] !== FILLED) v += cnt[prev + s - 1];
      }
      cnt[base + i] = v > LIM ? LIM : v;
    }
  }
  return cnt[k * W + L];
}

// Enumerate the consistent placements of one line, at most cap of them, each
// a full Int8Array of the line (FILLED/EMPTY). Callers only use it when the
// count is small, so the truncated tail never matters.
function enumPlacements(scr, line, L, clue, cap) {
  const k = clue.length;
  const prefE = scr.prefE;
  const prefF = scr.prefF;
  for (let i = 0; i < L; i++) {
    prefE[i + 1] = prefE[i] + (line[i] === EMPTY ? 1 : 0);
    prefF[i + 1] = prefF[i] + (line[i] === FILLED ? 1 : 0);
  }
  const noEmpty = (a, b) => prefE[b] - prefE[a] === 0;
  const noFill = (a, b) => prefF[b] - prefF[a] === 0;
  // rem[j]: cells the blocks j..k-1 need at minimum, separators included.
  const rem = new Int32Array(k + 1);
  for (let j = k - 1; j >= 0; j--) rem[j] = rem[j + 1] + clue[j] + (j + 1 < k ? 1 : 0);
  const out = [];
  const cur = new Int8Array(L).fill(EMPTY);
  const place = (j, from) => {
    if (out.length >= cap) return;
    if (j === k) {
      // The trailing region starts at the cell right after the last block
      // (from - 1); that cell must be empty too, or the block would run on.
      if (noFill(Math.max(0, from - 1), L)) out.push(cur.slice());
      return;
    }
    const len = clue[j];
    const last = L - len - (j + 1 < k ? 1 : 0) - rem[j + 1];
    for (let s = from; s <= last; s++) {
      if (!noFill(from, s)) break;
      if (!noEmpty(s, s + len)) continue;
      // The separator cell after this block must be empty, not filled.
      if (j + 1 < k && line[s + len] === FILLED) continue;
      for (let c = s; c < s + len; c++) cur[c] = FILLED;
      place(j + 1, s + len + 1);
      for (let c = s; c < s + len; c++) cur[c] = EMPTY;
      if (out.length >= cap) return;
    }
  };
  place(0, 0);
  return out;
}

// Propagate line solving until nothing moves. Returns 'solved', 'stuck' or
// 'contradiction'. Mutates grid in place and leaves the remaining unknown
// count in propUnknown. With seedRows/seedCols given (arrays of line indices,
// null = every line), only those lines start dirty: sound when the grid was
// at a fixed point and only the seed lines' cells changed, which is exactly
// what a search branch does.
function propagate(puzzle, grid, scr, seedRows, seedCols, unknown) {
  const { width, height, rows, cols } = puzzle;
  const rowDirty = scr.rowDirty;
  const colDirty = scr.colDirty;
  rowDirty.fill(0, 0, height);
  colDirty.fill(0, 0, width);
  if (seedRows === null) {
    rowDirty.fill(1);
    colDirty.fill(1);
  } else {
    for (const y of seedRows) rowDirty[y] = 1;
    for (const x of seedCols) colDirty[x] = 1;
  }
  propUnknown = unknown;
  for (;;) {
    if (aborted) return 'stuck';
    let moved = false;
    for (let y = 0; y < height; y++) {
      if (!rowDirty[y]) continue;
      rowDirty[y] = 0;
      for (let x = 0; x < width; x++) scr.line[x] = grid[y * width + x];
      if (!solveLine(scr, scr.line, width, rows[y], scr.out)) return 'contradiction';
      for (let x = 0; x < width; x++) {
        if (scr.out[x] !== grid[y * width + x]) {
          if (grid[y * width + x] === UNKNOWN) propUnknown--;
          grid[y * width + x] = scr.out[x];
          colDirty[x] = 1;
          moved = true;
        }
      }
    }
    for (let x = 0; x < width; x++) {
      if (!colDirty[x]) continue;
      colDirty[x] = 0;
      for (let y = 0; y < height; y++) scr.line[y] = grid[y * width + x];
      if (!solveLine(scr, scr.line, height, cols[x], scr.out)) return 'contradiction';
      for (let y = 0; y < height; y++) {
        if (scr.out[y] !== grid[y * width + x]) {
          if (grid[y * width + x] === UNKNOWN) propUnknown--;
          grid[y * width + x] = scr.out[y];
          rowDirty[y] = 1;
          moved = true;
        }
      }
    }
    // Solved only after a full pass with no movement: a grid can become full
    // in the columns pass while some row it completed is still unchecked,
    // and that row may break its clue. Returning early would certify a
    // full-but-wrong grid as a solution.
    if (propUnknown === 0 && !moved) return 'solved';
    if (!moved) return 'stuck';
  }
}

// Choose the branching lines: among rows/columns with at most 32 unknown
// cells, the ones with the fewest consistent placements (at most 32
// counted), best first. Only the twelve lines with the fewest unknowns are
// counted, to keep the choice cheap. Returns { candidates, cell }: up to
// CANDIDATES lines with their enumerated placements, and a fallback single
// cell on the line with the fewest unknowns for when every line is wide
// open (no candidate). A count of 33 means "more than 32": such a line is
// never a candidate, or the enumerated list (capped at 32) would silently
// drop placements and prune the solution's path.
const CANDIDATES = 4;

function pickBranch(puzzle, grid, scr) {
  const { width, height, rows, cols } = puzzle;
  let fallback = -1;
  let fallbackUnk = Infinity;
  const shortlist = [];
  const consider = (isRow, idx, clue, len) => {
    let unk = 0;
    let first = -1;
    for (let c = 0; c < len; c++) {
      const v = isRow ? grid[idx * width + c] : grid[c * width + idx];
      if (v === UNKNOWN) { unk++; if (first < 0) first = c; }
    }
    if (unk === 0) return;
    if (unk < fallbackUnk) {
      fallbackUnk = unk;
      fallback = isRow ? idx * width + first : first * width + idx;
    }
    if (unk > 32) return;
    shortlist.push({ isRow, idx, clue, len, unk });
  };
  for (let y = 0; y < height; y++) consider(true, y, rows[y], width);
  for (let x = 0; x < width; x++) consider(false, x, cols[x], height);
  shortlist.sort((a, b) => a.unk - b.unk);
  const ranked = [];
  for (const cand of shortlist.slice(0, 12)) {
    if (aborted) break;
    for (let c = 0; c < cand.len; c++) {
      scr.line[c] = cand.isRow ? grid[cand.idx * width + c] : grid[c * width + cand.idx];
    }
    const n = countPlacements(scr, scr.line, cand.len, cand.clue, 32);
    if (aborted) break;
    if (n > 32) continue;
    ranked.push({ cand, n });
  }
  ranked.sort((a, b) => (a.n - b.n) || (a.cand.unk - b.cand.unk));
  const candidates = [];
  for (const { cand } of ranked.slice(0, CANDIDATES)) {
    for (let c = 0; c < cand.len; c++) {
      scr.line[c] = cand.isRow ? grid[cand.idx * width + c] : grid[c * width + cand.idx];
    }
    const placements = enumPlacements(scr, scr.line, cand.len, cand.clue, 32);
    candidates.push({ isRow: cand.isRow, idx: cand.idx, placements });
  }
  return { candidates, cell: fallback };
}

let searchNodes = 0;

// A line with this many placements or fewer is probed (every placement is
// propagated and the survivors intersected) instead of plainly branched on.
const PROBE_MAX = 12;

// Apply one enumerated placement to a copy of the grid. Returns the
// positions along the line whose cells changed (column indices for a row
// branch, row indices for a column branch). Placements always agree with
// the grid's known cells, so a changed cell was UNKNOWN.
function applyPlacement(puzzle, trial, branch, p) {
  const { width } = puzzle;
  const changed = [];
  if (branch.isRow) {
    for (let c = 0; c < p.length; c++) {
      if (trial[branch.idx * width + c] !== p[c]) {
        trial[branch.idx * width + c] = p[c];
        changed.push(c);
      }
    }
  } else {
    for (let c = 0; c < p.length; c++) {
      if (trial[c * width + branch.idx] !== p[c]) {
        trial[c * width + branch.idx] = p[c];
        changed.push(c);
      }
    }
  }
  return changed;
}

// Seed lines for propagating after a branch: the branch line itself plus
// the crossing lines of the cells it changed.
function branchSeeds(branch, changed) {
  return branch.isRow ? [[branch.idx], changed] : [changed, [branch.idx]];
}

// One cell-probing round set at the root: try every unknown cell both ways
// under seeded propagation. A value that contradicts is ruled out, so the
// cell is forced the other way. Learned fixes are collected and applied
// only at the round's end, so every trial starts from a fixed-point grid
// and seeded propagation stays sound. Rounds repeat while they keep fixing
// cells. Returns { status, unknown }: 'solved' (grid holds the solution),
// 'contradiction', or 'stuck'. The grid is left at a fixed point.
function probeCells(puzzle, grid, scr, unknown) {
  const { width } = puzzle;
  for (let round = 0; round < 40; round++) {
    if (aborted) return { status: 'stuck', unknown };
    const forces = [];
    for (let i = 0; i < grid.length; i++) {
      if (grid[i] !== UNKNOWN) continue;
      if (probeTrials >= PROBE_TRIAL_CAP) return { status: 'stuck', unknown };
      let fillOk = true;
      let emptyOk = true;
      for (const v of [FILLED, EMPTY]) {
        const trial = grid.slice();
        trial[i] = v;
        probeTrials++;
        const rr = propagate(puzzle, trial, scr, [Math.floor(i / width)], [i % width], unknown - 1);
        if (aborted) return { status: 'stuck', unknown };
        if (rr === 'solved') {
          grid.set(trial);
          return { status: 'solved', unknown: 0 };
        }
        if (rr === 'contradiction') {
          if (v === FILLED) fillOk = false; else emptyOk = false;
          break;
        }
      }
      if (!fillOk && !emptyOk) return { status: 'contradiction', unknown };
      if (!fillOk) forces.push([i, EMPTY]);
      else if (!emptyOk) forces.push([i, FILLED]);
    }
    if (forces.length === 0) return { status: 'stuck', unknown };
    const fRows = [];
    const fCols = [];
    for (const [i, v] of forces) {
      grid[i] = v;
      fRows.push(Math.floor(i / width));
      fCols.push(i % width);
    }
    unknown -= forces.length;
    const rr = propagate(puzzle, grid, scr, fRows, fCols, unknown);
    if (rr === 'solved') return { status: 'solved', unknown: 0 };
    if (rr === 'contradiction') return { status: 'contradiction', unknown };
    if (aborted) return { status: 'stuck', unknown };
    unknown = propUnknown;
  }
  return { status: 'stuck', unknown };
}

function search(puzzle, grid, scr, unknown, seedRows, seedCols, depth) {
  const { width } = puzzle;
  let cellProbed = false;
  outer: for (;;) {
    searchNodes++;
    const r = propagate(puzzle, grid, scr, seedRows, seedCols, unknown);
    if (r === 'solved') return grid;
    if (r === 'contradiction' || aborted) return null;
    unknown = propUnknown;
    if (depth === 0 && !cellProbed) {
      cellProbed = true;
      const pr = probeCells(puzzle, grid, scr, unknown);
      if (pr.status === 'solved') return grid;
      if (pr.status === 'contradiction' || aborted) return null;
      unknown = pr.unknown;
      // The grid is at a fixed point; the next pass starts clean.
      seedRows = [];
      seedCols = [];
      continue;
    }
    const branch = pickBranch(puzzle, grid, scr);
    if (aborted) return null;
    if (branch.candidates.length === 0) {
      // Every line is wide open: branch on a single cell.
      if (branch.cell < 0) return null;
      for (const v of [FILLED, EMPTY]) {
        const trial = grid.slice();
        trial[branch.cell] = v;
        const found = search(puzzle, trial, scr, unknown - 1, [Math.floor(branch.cell / width)], [branch.cell % width], depth + 1);
        if (found) return found;
        if (aborted) return null;
      }
      return null;
    }
    // Probe the candidate lines in order, best first. A candidate whose
    // placements all contradict kills this node; one with a single survivor
    // is adopted; one whose survivors agree on cells forces them. The
    // first candidate that yields no forces keeps its survivors for the
    // depth-first fallback below, and the next candidate is tried — a
    // different line may still force cells.
    let dfsSurvivors = null;
    let dfsBranch = null;
    for (const cand of branch.candidates) {
      if (cand.placements.length > PROBE_MAX) {
        if (!dfsBranch) dfsBranch = cand;
        continue;
      }
      // Probe every placement of this line: propagate each one, keep the
      // survivors, and intersect them — any cell every survivor agrees on
      // is forced at this node, whatever the line turns out to be.
      const survivors = [];
      for (const p of cand.placements) {
        const trial = grid.slice();
        const changed = applyPlacement(puzzle, trial, cand, p);
        const [sr, sc] = branchSeeds(cand, changed);
        const rr = propagate(puzzle, trial, scr, sr, sc, unknown - changed.length);
        if (aborted) return null;
        if (rr === 'solved') return trial;
        if (rr === 'contradiction') continue;
        survivors.push({ grid: trial, unknown: propUnknown });
      }
      if (survivors.length === 0) return null;
      if (survivors.length === 1) {
        // Only one placement survives: adopt it and keep going. It is
        // already propagated, so the next pass starts with no dirty lines.
        grid = survivors[0].grid;
        unknown = survivors[0].unknown;
        seedRows = [];
        seedCols = [];
        continue outer;
      }
      let forced = 0;
      const fRows = [];
      const fCols = [];
      for (let i = 0; i < grid.length; i++) {
        if (grid[i] !== UNKNOWN) continue;
        const v = survivors[0].grid[i];
        // All survivors agreeing the cell is still UNKNOWN forces nothing:
        // counting it would undercount the unknowns and certify a partial
        // grid as solved later.
        if (v === UNKNOWN) continue;
        let all = true;
        for (let s = 1; s < survivors.length; s++) {
          if (survivors[s].grid[i] !== v) { all = false; break; }
        }
        if (!all) continue;
        grid[i] = v;
        forced++;
        fRows.push(Math.floor(i / width));
        fCols.push(i % width);
      }
      if (forced > 0) {
        unknown -= forced;
        seedRows = fRows;
        seedCols = fCols;
        continue outer;
      }
      if (!dfsSurvivors) {
        dfsBranch = cand;
        dfsSurvivors = survivors;
      }
    }
    // No candidate forced anything: depth-first into the first probed
    // candidate's survivors (already propagated), or plainly over the
    // placements of a wide candidate.
    if (dfsSurvivors) {
      for (const s of dfsSurvivors) {
        const found = search(puzzle, s.grid, scr, s.unknown, [], [], depth + 1);
        if (found) return found;
        if (aborted) return null;
      }
      return null;
    }
    if (dfsBranch) {
      for (const p of dfsBranch.placements) {
        const trial = grid.slice();
        const changed = applyPlacement(puzzle, trial, dfsBranch, p);
        const [sr, sc] = branchSeeds(dfsBranch, changed);
        const found = search(puzzle, trial, scr, unknown - changed.length, sr, sc, depth + 1);
        if (found) return found;
        if (aborted) return null;
      }
      return null;
    }
    return null;
  }
}

function maxClueLen(puzzle) {
  let m = 0;
  for (const c of puzzle.rows) m = Math.max(m, c.length);
  for (const c of puzzle.cols) m = Math.max(m, c.length);
  return m;
}

function solvePuzzle(puzzle, cap) {
  const scr = makeScratch(Math.max(puzzle.width, puzzle.height), maxClueLen(puzzle));
  const grid = new Int8Array(puzzle.width * puzzle.height);
  workLeft = cap;
  aborted = false;
  searchNodes = 0;
  probeTrials = 0;
  const found = search(puzzle, grid, scr, puzzle.width * puzzle.height, null, null, 0);
  return { grid: found || grid, solved: !!found, used: cap - workLeft, nodes: searchNodes };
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

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
const ids = readdirSync(I).sort();
const jobs = ids.map((id) => ({
  id,
  puzzle: parsePuzzle(readFileSync(join(I, id, 'puzzle.txt'), 'utf8')),
}));
// Smallest first: the cheap puzzles bank budget for the big ones.
jobs.sort((a, b) => a.puzzle.width * a.puzzle.height - b.puzzle.width * b.puzzle.height);
const results = new Map();
let globalLeft = TOTAL_BUDGET;
// Phase 1: every puzzle gets up to 275k units.
// Phase 2: unsolved puzzles share whatever is left, smallest first.
for (let phase = 0; phase < 2; phase++) {
  for (const job of jobs) {
    const prev = results.get(job.id);
    if (prev && prev.solved) continue;
    const cap = phase === 0 ? Math.min(globalLeft, 275000) : globalLeft;
    const { grid, solved, used, nodes } = solvePuzzle(job.puzzle, cap);
    if (process.env.NONO_DEBUG) {
      process.stderr.write(`${job.id} phase${phase + 1} solved=${solved} used=${used} nodes=${nodes} globalLeft=${globalLeft - (cap - workLeft)}\n`);
    }
    globalLeft -= cap - workLeft;
    results.set(job.id, { puzzle: job.puzzle, grid, solved });
  }
}
for (const id of ids) {
  const { puzzle, grid } = results.get(id);
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), gridText(puzzle, grid));
}
