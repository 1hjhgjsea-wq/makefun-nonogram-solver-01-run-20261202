// Nonogram solver for make.fun "Build the best nonogram solver, 2 December 2026".
// Node 22, standard library only, erasable TypeScript (no enums, no parameter
// properties, no non-erasable syntax) so `node main.ts` runs it as-is.
//
// Method: exact line solving by dynamic programming (for every line, the set
// of placements consistent with the cells known so far; a cell is forced when
// every consistent placement agrees on it), propagated to a fixed point,
// plus deterministic depth-first search: branch on a cell of the line with
// the fewest consistent placements, filled first, and recurse. Every cut-off
// is a work count (line analyses), never the wall clock, so two runs on the
// same set write byte-identical answers.
//
// Input:  /input/<id>/puzzle.txt  (MAKEFUN_INPUT_DIR overrides /input)
//   line 1: "<width> <height>", then <height> row-clue lines, then <width>
//   column-clue lines; a clue line is space-separated block lengths, "0" for
//   an empty line.
// Output: /output/<id>/solution.txt (MAKEFUN_OUTPUT_DIR overrides /output),
//   one line per row, '#' filled, '.' empty, trailing newline. A puzzle the
//   search budget does not finish is still answered in the stated format
//   (unknown cells empty), so every instance is always answered.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const UNKNOWN = 0;
const FILLED = 1;
const EMPTY = 2;

// Total line analyses allowed for the whole set, and the per-puzzle share.
// A single analysis is one DP pass over one line, so these bound the work
// deterministically: the program never reads the clock, and a harder set
// simply stops searching earlier instead of timing out. The shares are
// sized by puzzle area: the small puzzles solve in a few hundred analyses,
// a medium one can take ~200,000, and the large ones resist this search
// even at 500,000, so they get a modest share rather than starving the
// rest. The sum of the shares (~880,000) keeps the worst case around 20 s
// on this machine, well inside the 60 s wall budget even on a slower
// grader.
const TOTAL_ANALYSIS_BUDGET = 1500000;
const SMALL_PUZZLE_BUDGET = 20000; // area <= 900 (up to 30x30)
const MEDIUM_PUZZLE_BUDGET = 300000; // area <= 2500 (up to 50x50)
const LARGE_PUZZLE_BUDGET = 50000; // anything bigger

// Placement counts above this are all "many" for the branch choice; the
// DP counters themselves are uncapped Float64 (a 70-cell line can have far
// more than a million placements, and capping them would corrupt the fill
// fractions lineFractions derives from them).
const PLACEMENT_CAP = 1000000;

interface Puzzle {
  width: number;
  height: number;
  rows: number[][];
  cols: number[][];
}

function parsePuzzle(text: string): Puzzle {
  const lines = text.trim().split('\n');
  const parts = lines[0]!.trim().split(/\s+/);
  const width = Number(parts[0]);
  const height = Number(parts[1]);
  const clue = (l: string | undefined): number[] => {
    const t = (l ?? '').trim();
    if (t === '' || t === '0') return [];
    return t.split(/\s+/).map(Number);
  };
  const rows: number[][] = [];
  for (let y = 0; y < height; y++) rows.push(clue(lines[1 + y]));
  const cols: number[][] = [];
  for (let x = 0; x < width; x++) cols.push(clue(lines[1 + height + x]));
  return { width, height, rows, cols };
}

// ---------------------------------------------------------------------------
// Line analysis. `vals` holds one line's cells (UNKNOWN/FILLED/EMPTY).
// Writes the forced value of every cell into `out` (UNKNOWN where the line
// does not force it) and returns the number of placements consistent with
// the known cells (0 = contradiction).
//
// DP: pref[i][j] = the first j blocks fit in the first i cells;
// suff[i][j] = blocks j.. fit in cells i...  A cell can be filled iff some
// block covers it with a feasible prefix (ending in a separator or the line
// start) and suffix; it can be empty iff some split leaves it empty. Block
// fits are tested in O(1) with a prefix sum over cells that cannot be
// filled, so one analysis costs O(n * k).
// ---------------------------------------------------------------------------
const pref = new Uint8Array(8192);
const suff = new Uint8Array(8192);
const cnt = new Float64Array(8192);
const cntS = new Float64Array(8192);
const noFillPref = new Int32Array(256);
const fillMark = new Int32Array(256);
const fillCount = new Float64Array(256);
// Exact (uncapped) placement total from the most recent analyzeLine call,
// for lineFractions.
let exactTotal = 0;

function analyzeLine(clues: number[], vals: Int8Array, n: number, out: Int8Array): number {
  const k = clues.length;
  const w = k + 1;
  const canF = (v: number): boolean => v !== EMPTY;
  const canE = (v: number): boolean => v !== FILLED;

  noFillPref[0] = 0;
  for (let i = 0; i < n; i++) noFillPref[i + 1] = noFillPref[i] + (vals[i] === EMPTY ? 1 : 0);
  const blockFits = (s: number, len: number): boolean => noFillPref[s + len]! - noFillPref[s]! === 0;

  // pref + placement counts
  pref[0] = 1;
  for (let j = 1; j <= k; j++) pref[j] = 0;
  cnt[0] = 1;
  for (let j = 1; j <= k; j++) cnt[j] = 0;
  for (let i = 1; i <= n; i++) {
    const base = i * w;
    const prev = (i - 1) * w;
    const e = canE(vals[i - 1]!);
    pref[base] = e && pref[prev] ? 1 : 0;
    cnt[base] = e ? cnt[prev] : 0;
    for (let j = 1; j <= k; j++) {
      let ok = 0;
      let c = 0;
      if (e && pref[prev + j]) {
        ok = 1;
        c += cnt[prev + j];
      }
      const len = clues[j - 1]!;
      if (i >= len && blockFits(i - len, len)) {
        if (i - len === 0) {
          if (j - 1 === 0) { ok = 1; c += 1; }
        } else if (canE(vals[i - len - 1]!) && pref[(i - len - 1) * w + (j - 1)]) {
          ok = 1;
          c += cnt[(i - len - 1) * w + (j - 1)];
        }
      }
      pref[base + j] = ok;
      cnt[base + j] = c;
    }
  }
  if (!pref[n * w + k]) return 0;

  // suff + suffix placement counts (cntS[i][j] = ways to place blocks j..
  // in cells i..n)
  suff[n * w + k] = 1;
  for (let j = 0; j < k; j++) suff[n * w + j] = 0;
  cntS[n * w + k] = 1;
  for (let j = 0; j < k; j++) cntS[n * w + j] = 0;
  for (let i = n - 1; i >= 0; i--) {
    const base = i * w;
    const next = (i + 1) * w;
    const e = canE(vals[i]!);
    suff[base + k] = e && suff[next + k] ? 1 : 0;
    cntS[base + k] = e ? cntS[next + k] : 0;
    for (let j = k - 1; j >= 0; j--) {
      let ok = 0;
      let c = 0;
      if (e && suff[next + j]) {
        ok = 1;
        c += cntS[next + j];
      }
      const len = clues[j]!;
      if (i + len <= n && blockFits(i, len)) {
        const end = i + len;
        if (end === n) {
          if (j + 1 === k) { ok = 1; c += 1; }
        } else if (canE(vals[end]!) && suff[(end + 1) * w + (j + 1)]) {
          ok = 1;
          c += cntS[(end + 1) * w + (j + 1)];
        }
      }
      suff[base + j] = ok;
      cntS[base + j] = c;
    }
  }

  // Cells a block can cover: for each block j and start s that fits with a
  // feasible prefix and suffix, mark its whole span.
  for (let i = 0; i <= n; i++) fillMark[i] = 0;
  for (let j = 0; j < k; j++) {
    const len = clues[j]!;
    for (let s = 0; s + len <= n; s++) {
      if (!blockFits(s, len)) continue;
      const preOk = s === 0 ? j === 0 : canE(vals[s - 1]!) && !!pref[(s - 1) * w + j];
      if (!preOk) continue;
      const end = s + len;
      const sufOk = end === n ? j + 1 === k : canE(vals[end]!) && !!suff[(end + 1) * w + (j + 1)];
      if (!sufOk) continue;
      fillMark[s]++;
      fillMark[end]--;
    }
  }
  let running = 0;
  for (let p = 0; p < n; p++) {
    running += fillMark[p]!;
    const canFill = running > 0;
    let canEmpty = false;
    if (canE(vals[p]!)) {
      for (let j = 0; j <= k; j++) {
        if (pref[p * w + j] && suff[(p + 1) * w + j]) { canEmpty = true; break; }
      }
    }
    if (!canFill && !canEmpty) return 0;
    out[p] = canFill && !canEmpty ? FILLED : !canFill && canEmpty ? EMPTY : UNKNOWN;
  }
  exactTotal = cnt[n * w + k]!;
  // Branch choice only needs "how many", capped; the exact total is kept
  // in exactTotal for lineFractions.
  return Math.min(exactTotal, PLACEMENT_CAP);
}

// Maximum placements of the branch line for whole-line branching. Above
// this, fall back to branching on a single cell of that line.
const PLACEMENT_BRANCH_CAP = 32;

// Enumerates every placement of one line consistent with its known cells,
// up to `cap`. Must be called immediately after analyzeLine on the same
// line: it reuses that call's pref/suff/noFillPref tables. Placements come
// out in deterministic leftmost-first order.
const enumCur = new Int8Array(256);
function enumeratePlacements(clues: number[], vals: Int8Array, n: number, cap: number): Int8Array[] {
  const k = clues.length;
  const w = k + 1;
  const results: Int8Array[] = [];
  for (let i = 0; i < n; i++) enumCur[i] = EMPTY;
  const rec = (j: number, pos: number): void => {
    if (results.length >= cap) return;
    if (j === k) {
      for (let t = pos; t < n; t++) if (vals[t] === FILLED) return;
      results.push(enumCur.slice(0, n));
      return;
    }
    const len = clues[j]!;
    for (let s = pos; s + len <= n; s++) {
      // Gap cells [pos, s) must be emptyable; a FILLED cell there rules out
      // this and every later start, since the gap only grows.
      let gapOk = true;
      for (let t = pos; t < s; t++) {
        if (vals[t] === FILLED) { gapOk = false; break; }
      }
      if (!gapOk) break;
      if (noFillPref[s + len]! - noFillPref[s]! !== 0) continue;
      const end = s + len;
      if (end < n && vals[end] === FILLED) continue;
      const sufOk = end === n ? j + 1 === k : !!suff[(end + 1) * w + (j + 1)];
      if (!sufOk) continue;
      for (let t = s; t < end; t++) enumCur[t] = FILLED;
      rec(j + 1, end + 1);
      for (let t = s; t < end; t++) enumCur[t] = EMPTY;
      if (results.length >= cap) return;
    }
  };
  rec(0, 0);
  return results;
}

// Fills `fracs[p]` with the fraction of the line's consistent placements
// that fill cell p (exact for this line alone; a heuristic guide for the
// joint puzzle). Must be called immediately after analyzeLine on the same
// line, reusing its DP tables and the exact placement total it recorded.
function lineFractions(clues: number[], vals: Int8Array, n: number, fracs: Float64Array): void {
  const total = exactTotal;
  const k = clues.length;
  const w = k + 1;
  const canE = (v: number): boolean => v !== FILLED;
  for (let i = 0; i <= n; i++) fillCount[i] = 0;
  for (let j = 0; j < k; j++) {
    const len = clues[j]!;
    for (let s = 0; s + len <= n; s++) {
      if (noFillPref[s + len]! - noFillPref[s]! !== 0) continue;
      const pre = s === 0 ? (j === 0 ? 1 : 0) : canE(vals[s - 1]!) ? cnt[(s - 1) * w + j] : 0;
      if (pre === 0) continue;
      const end = s + len;
      const suf = end === n ? (j + 1 === k ? 1 : 0) : canE(vals[end]!) ? cntS[(end + 1) * w + (j + 1)] : 0;
      if (suf === 0) continue;
      const ways = pre * suf;
      fillCount[s]! += ways;
      fillCount[end]! -= ways;
    }
  }
  let running = 0;
  for (let p = 0; p < n; p++) {
    running += fillCount[p]!;
    fracs[p] = total > 0 ? running / total : 0;
  }
}

const lineFracs = new Float64Array(256);

// ---------------------------------------------------------------------------
// Whole-grid propagation + search.
// ---------------------------------------------------------------------------
interface Solver {
  puzzle: Puzzle;
  grid: Int8Array;
  analyses: number;
  budgetLeft: number;
  exhausted: boolean;
  // Placement counts from each line's most recent analysis (an upper bound
  // on the true count once crossing lines learn more; a line counted at 1
  // has no unknown cells). Used only to pick the branch line.
  rowCounts: Float64Array;
  colCounts: Float64Array;
}

const lineVals = new Int8Array(256);
const lineOut = new Int8Array(256);

function readLine(s: Solver, isRow: boolean, idx: number): Int8Array {
  const { width, height } = s.puzzle;
  const n = isRow ? width : height;
  if (isRow) {
    for (let x = 0; x < width; x++) lineVals[x] = s.grid[idx * width + x]!;
  } else {
    for (let y = 0; y < height; y++) lineVals[y] = s.grid[y * width + idx]!;
  }
  return lineVals.subarray(0, n);
}

// Applies forced cells; marks the crossing lines of every changed cell in
// `dirty` (a Uint8Array over the other direction's lines). Returns true if
// any cell changed.
function writeLine(s: Solver, isRow: boolean, idx: number, out: Int8Array, n: number, dirty: Uint8Array): boolean {
  const { width } = s.puzzle;
  let changed = false;
  if (isRow) {
    for (let x = 0; x < n; x++) {
      const v = out[x]!;
      if (v !== UNKNOWN && s.grid[idx * width + x] === UNKNOWN) {
        s.grid[idx * width + x] = v;
        dirty[x] = 1;
        changed = true;
      }
    }
  } else {
    for (let y = 0; y < n; y++) {
      const v = out[y]!;
      if (v !== UNKNOWN && s.grid[y * width + idx] === UNKNOWN) {
        s.grid[y * width + idx] = v;
        dirty[y] = 1;
        changed = true;
      }
    }
  }
  return changed;
}

// Propagates line solving to a fixed point. Returns 'solved',
// 'contradiction', 'stuck', or 'exhausted' (work budget spent).
function propagate(s: Solver): string {
  const { width, height, rows, cols } = s.puzzle;
  const rowDirty = new Uint8Array(height).fill(1);
  const colDirty = new Uint8Array(width).fill(1);
  for (;;) {
    for (let y = 0; y < height; y++) {
      if (!rowDirty[y]) continue;
      rowDirty[y] = 0;
      if (s.budgetLeft <= 0) { s.exhausted = true; return 'exhausted'; }
      s.budgetLeft--;
      s.analyses++;
      const vals = readLine(s, true, y);
      const placements = analyzeLine(rows[y]!, vals, width, lineOut);
      if (placements === 0) return 'contradiction';
      s.rowCounts[y] = placements;
      writeLine(s, true, y, lineOut, width, colDirty);
    }
    for (let x = 0; x < width; x++) {
      if (!colDirty[x]) continue;
      colDirty[x] = 0;
      if (s.budgetLeft <= 0) { s.exhausted = true; return 'exhausted'; }
      s.budgetLeft--;
      s.analyses++;
      const vals = readLine(s, false, x);
      const placements = analyzeLine(cols[x]!, vals, height, lineOut);
      if (placements === 0) return 'contradiction';
      s.colCounts[x] = placements;
      writeLine(s, false, x, lineOut, height, rowDirty);
    }
    let stillDirty = false;
    for (let y = 0; y < height; y++) if (rowDirty[y]) { stillDirty = true; break; }
    if (!stillDirty) for (let x = 0; x < width; x++) if (colDirty[x]) { stillDirty = true; break; }
    if (!stillDirty) break;
  }
  for (let i = 0; i < s.grid.length; i++) if (s.grid[i] === UNKNOWN) return 'stuck';
  return 'solved';
}

function lineHasUnknown(s: Solver, isRow: boolean, idx: number): boolean {
  const { width, height } = s.puzzle;
  if (isRow) {
    for (let x = 0; x < width; x++) if (s.grid[idx * width + x] === UNKNOWN) return true;
  } else {
    for (let y = 0; y < height; y++) if (s.grid[y * width + idx] === UNKNOWN) return true;
  }
  return false;
}

// Depth-first search with propagation at every node. Returns the solved
// grid, or null when this branch contradicts or the budget is spent.
function search(s: Solver): Int8Array | null {
  const status = propagate(s);
  if (status === 'solved') return s.grid;
  if (status !== 'stuck') return null;

  const { width, height } = s.puzzle;
  // Branch on a cell of the most constrained line (fewest placements > 1,
  // from the counts propagation just recorded; rows win ties).
  let bestIsRow = true;
  let bestIdx = -1;
  let bestCount = Number.POSITIVE_INFINITY;
  for (let y = 0; y < height; y++) {
    if (!lineHasUnknown(s, true, y)) continue;
    const c = s.rowCounts[y]!;
    if (c > 1 && c < bestCount) { bestCount = c; bestIsRow = true; bestIdx = y; }
  }
  for (let x = 0; x < width; x++) {
    if (!lineHasUnknown(s, false, x)) continue;
    const c = s.colCounts[x]!;
    if (c > 1 && c < bestCount) { bestCount = c; bestIsRow = false; bestIdx = x; }
  }
  if (bestIdx < 0) return null; // stuck but no line reports >1 placements

  // Re-analyse the branch line so enumeratePlacements can reuse its DP
  // tables, then branch on the whole line when it has few placements: each
  // child fixes an entire line, so propagation cascades much further than
  // a single-cell guess. Otherwise fall back to one cell of that line.
  const branchClues = bestIsRow ? s.puzzle.rows[bestIdx]! : s.puzzle.cols[bestIdx]!;
  const branchN = bestIsRow ? width : height;
  if (s.budgetLeft <= 0) { s.exhausted = true; return null; }
  s.budgetLeft--;
  s.analyses++;
  const branchVals = readLine(s, bestIsRow, bestIdx);
  const freshCount = analyzeLine(branchClues, branchVals, branchN, lineOut);
  if (freshCount > 1 && freshCount <= PLACEMENT_BRANCH_CAP) {
    const placements = enumeratePlacements(branchClues, branchVals, branchN, PLACEMENT_BRANCH_CAP);
    for (const placement of placements) {
      const child: Solver = {
        puzzle: s.puzzle,
        grid: s.grid.slice(),
        analyses: s.analyses,
        budgetLeft: s.budgetLeft,
        exhausted: false,
        rowCounts: s.rowCounts.slice(),
        colCounts: s.colCounts.slice(),
      };
      if (bestIsRow) {
        for (let x = 0; x < width; x++) {
          if (child.grid[bestIdx * width + x] === UNKNOWN) child.grid[bestIdx * width + x] = placement[x]!;
        }
      } else {
        for (let y = 0; y < height; y++) {
          if (child.grid[y * width + bestIdx] === UNKNOWN) child.grid[y * width + bestIdx] = placement[y]!;
        }
      }
      const solved = search(child);
      s.analyses = child.analyses;
      s.budgetLeft = child.budgetLeft;
      if (solved) return solved;
      if (child.exhausted || s.exhausted) { s.exhausted = true; return null; }
    }
    return null;
  }

  // Fall back to one cell of the branch line: the unknown cell whose
  // fill fraction over the line's placements is farthest from a coin flip
  // (the most nearly decided cell), trying its majority value first.
  lineFractions(branchClues, branchVals, branchN, lineFracs);
  let cell = -1;
  let cellValue = FILLED;
  let bestExtreme = -1;
  if (bestIsRow) {
    for (let x = 0; x < width; x++) {
      if (s.grid[bestIdx * width + x] !== UNKNOWN) continue;
      const f = lineFracs[x]!;
      const extreme = f >= 0.5 ? f : 1 - f;
      if (extreme > bestExtreme) {
        bestExtreme = extreme;
        cell = bestIdx * width + x;
        cellValue = f >= 0.5 ? FILLED : EMPTY;
      }
    }
  } else {
    for (let y = 0; y < height; y++) {
      if (s.grid[y * width + bestIdx] !== UNKNOWN) continue;
      const f = lineFracs[y]!;
      const extreme = f >= 0.5 ? f : 1 - f;
      if (extreme > bestExtreme) {
        bestExtreme = extreme;
        cell = y * width + bestIdx;
        cellValue = f >= 0.5 ? FILLED : EMPTY;
      }
    }
  }
  if (cell < 0) return null;

  // Majority value first, then the other one.
  for (const value of [cellValue, cellValue === FILLED ? EMPTY : FILLED]) {
    const child: Solver = {
      puzzle: s.puzzle,
      grid: s.grid.slice(),
      analyses: s.analyses,
      budgetLeft: s.budgetLeft,
      exhausted: false,
      rowCounts: s.rowCounts.slice(),
      colCounts: s.colCounts.slice(),
    };
    child.grid[cell] = value;
    const solved = search(child);
    s.analyses = child.analyses;
    s.budgetLeft = child.budgetLeft;
    if (solved) return solved;
    if (child.exhausted || s.exhausted) { s.exhausted = true; return null; }
  }
  return null;
}

function solvePuzzle(puzzle: Puzzle, budgetLeft: number): { grid: Int8Array; solved: boolean; analyses: number } {
  const area = puzzle.width * puzzle.height;
  const share = area <= 900 ? SMALL_PUZZLE_BUDGET : area <= 2500 ? MEDIUM_PUZZLE_BUDGET : LARGE_PUZZLE_BUDGET;
  const s: Solver = {
    puzzle,
    grid: new Int8Array(puzzle.width * puzzle.height),
    analyses: 0,
    budgetLeft: Math.min(budgetLeft, share),
    exhausted: false,
    rowCounts: new Float64Array(puzzle.height).fill(Number.POSITIVE_INFINITY),
    colCounts: new Float64Array(puzzle.width).fill(Number.POSITIVE_INFINITY),
  };
  const solved = search(s);
  if (solved) return { grid: solved, solved: true, analyses: s.analyses };
  return { grid: s.grid, solved: false, analyses: s.analyses };
}

function gridText(puzzle: Puzzle, grid: Int8Array): string {
  const out: string[] = [];
  for (let y = 0; y < puzzle.height; y++) {
    let row = '';
    for (let x = 0; x < puzzle.width; x++) row += grid[y * puzzle.width + x] === FILLED ? '#' : '.';
    out.push(row);
  }
  return out.join('\n') + '\n';
}

function main(): void {
  const inputDir = process.env.MAKEFUN_INPUT_DIR ?? '/input';
  const outputDir = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
  // Smallest first, so the puzzles this search reliably solves are never
  // starved by a large one; ties break by id, so the order is fixed.
  const ids = readdirSync(inputDir).sort();
  const puzzles = ids.map((id) => ({
    id,
    puzzle: parsePuzzle(readFileSync(join(inputDir, id, 'puzzle.txt'), 'utf8')),
  }));
  puzzles.sort((a, b) => a.puzzle.width * a.puzzle.height - b.puzzle.width * b.puzzle.height || (a.id < b.id ? -1 : 1));
  let budgetLeft = TOTAL_ANALYSIS_BUDGET;
  for (const { id, puzzle } of puzzles) {
    const { grid, analyses } = solvePuzzle(puzzle, budgetLeft);
    budgetLeft -= analyses;
    if (budgetLeft < 0) budgetLeft = 0;
    mkdirSync(join(outputDir, id), { recursive: true });
    writeFileSync(join(outputDir, id, 'solution.txt'), gridText(puzzle, grid));
  }
}

main();
