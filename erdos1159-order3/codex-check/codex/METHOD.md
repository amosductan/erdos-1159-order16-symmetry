# Deciding the invariant set problem

## Running the programs

Run from this folder with the supplied Python 3.11 environment. The search uses NumPy for fixed-size arrays and the installed Numba compiler for a serial integer loop. There is no SAT solver. The checker uses only the Python standard library.

```powershell
python decide.py sources/instances/inst01.txt
python check_yes.py sources/instances/inst01.txt
python selftest.py
```

The second command reads the latest matching result. It also accepts a second argument containing a JSON array of point numbers or a JSON result object. It checks distinctness, range, the image under the given permutation, and all 273 raw lines. Failure gives a nonzero exit code.

To process the remaining inputs sequentially, skipping instances already present in the results file, run this in PowerShell.

```powershell
$done = @()
if (Test-Path -LiteralPath results.jsonl) {
    $done = @(Get-Content -LiteralPath results.jsonl | ConvertFrom-Json | ForEach-Object { $_.instance })
}
foreach ($file in Get-ChildItem -Path sources/instances/inst*.txt | Sort-Object Name) {
    if ($file.BaseName -in $done) { continue }
    python decide.py $file.FullName
    if ($LASTEXITCODE -ne 0) { break }
}
```

Each invocation uses one process and one search thread. Different instances may run concurrently. Each writes its own temporary log, replaces its final log on success, and appends a single JSON record under a file lock. Run only one copy of a given instance at once. After an interruption, rerun the same command from the beginning. A stale temporary log is overwritten. Repeating a completed instance appends another result. Elapsed seconds include imports and first-case compilation, up to publication of the case log. Node counts include each attempted orbit addition, even one that immediately yields a contradiction or a witness.

## Reduction and explicit cases

The cycles of g have size one or three. An invariant set is exactly a union of cycles. Give each orbit a column, ordered by size and then by its sorted point tuple. Replace each point on a line with its column number and sort the 17 numbers **with multiplicities**. In this row the weight of a column is the number of times it occurs. The row sum over selected columns is the original intersection size. Only identical rows are merged. This keeps every distinct constraint, even if two different rows have the same support.

Sort rows by number of distinct columns, breaking ties lexicographically by the full 17 numbers. Split on the first row. Each file in `cases/instNN.txt` contains JSON lines. The header gives the zero-based index among the 273 original lines, the raw line, and every orbit touching it, in column order. A reader can regenerate the orbit of any point p by taking the distinct elements of (p, g(p), g(g(p))).

For each position in that list there is one case. It includes the indicated orbit and excludes exactly the preceding orbits on the list. Later orbits remain possible. Since the line must be hit, **every solution has exactly one first selected orbit on it**. This establishes disjoint coverage without any symmetry assumptions beyond invariance under g.

* `EXHAUSTED` means the search returned from the entire case with no solution.
* `WITNESS` records the actual point set. This suffices to decide YES.
* `SKIPPED_AFTER_YES` identifies each remaining case for which no search was needed.

For NO, every case must be exhausted. The logs specify reproducible subproblems and deterministic node counts. Checking coverage alone does not verify exhaustion. To reproduce it, run the search on those cases. There is no time cutoff, random choice, learned state across cases, or branch budget.

## Exhaustion inside a case

Start with all columns available except the earlier root choices. Force the case's included column as the first addition. At every subsequent step keep the selected columns on a path, the row sums implicitly, and the available columns. Remove selected columns, choices excluded by the branch order, and columns that would immediately give a sum greater than four. The last removal is safe because every weight is nonnegative. Descendants can never make such an addition feasible again.

If every sum is positive, the current selection already works. All sums are at most four by construction. Set all remaining columns to zero. Otherwise consider all zero-sum rows. If any has no available column of positive weight, the row cannot be covered in this branch. Backtrack. In all other cases use the zero-sum row with fewest available covering columns, breaking ties by row order. This choice affects only speed.

Branch on the first selected available column covering this row, in increasing column order, exactly as in the outer split. In the stack implementation, trying a candidate removes it from the parent's remaining siblings and its available mask. The child adds that candidate to its path and inherits the reduced mask, along with its own new capacity exclusions. Thus later siblings exclude the candidate while the child's other exclusions do not leak back into the parent. Each feasible completion belongs to one child, since a zero-sum row must still be hit. Every child selects a new column, so the tree is finite. By induction on the remaining columns, an exhausted node admits no completion. The empty stack is the only way the kernel returns failure. Exhaustion of all root cases therefore proves NO.

## Bit masks and the upper bound

There are at most 128 columns and 128 distinct rows in the supported representation. Larger inputs raise an error. Each mask uses two unsigned 64-bit words. The two words are processed independently, then their exclusions are combined. The search stack has 129 frames of ten words. No tree of visited nodes is retained.

For the new column, let M, D, T mark rows where its weight is at least one, two, three respectively. Let U mark rows with sum zero, V those with sum at least two, and W those with sum at least three, all before the addition. For rows touched by the addition, the following masks express the new thresholds. A complement is used only in conjunction with a mask of real rows.

```text
X = (W & M) | (V & D) | (~U & T)    new sum >= 4
Y = (V & M) | (~U & D) | T          new sum >= 3
Z = (~U & M) | D                    new sum >= 2
```

These are all ways to meet the thresholds with increments of one, two or three. Update U to U & ~M, V to V | Z and W to W | Y. Untouched rows keep their old state. For each row in X forbid every column of weight at least one there. For Y forbid weights at least two and for Z forbid weights at least three. These are exactly the weights that would exceed the remaining capacity. Rows already processed retain their exclusions. The `special` masks skip unions known to be empty because a row contains no weight as large as the specified threshold. Initially all sums are zero and a single weight is at most three. This establishes the capacity invariant from the first addition onward.

## Checks

`python selftest.py` compares the compiled search with exhaustive subset enumeration on small deterministic weighted matrices, including high column IDs and rows spanning both words. It also checks the latest case logs against the raw split lines, their include/exclude lists, totals, and any witnesses. It does not repeat the large NO searches. Run without Python's `-O` flag so the test assertions are active.
