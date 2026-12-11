import Bdd.Parser

/-!
# Semantic tests for the DDDMP parser

Each semantic test parses a file in `test/valid/` and compares the resulting BDD with the Boolean
function that the file describes, worked out by hand, on all inputs. The files in `test/invalid/`
should be rejected. Run with `lake test` from the repository root.
-/

/-- The number of input variables (`.nvars`) of all test files. -/
abbrev numVars := 6

/--
The function described by `test/valid/1.bdd`. The support variables are `.ids 1 3 4`,
the root is node 4, and the nodes are:
- node 2 = `x4`,
- node 3 = `x3 ? ⊤ : node 2` = `x3 ∨ x4`,
- node 4 = `x1 ? node 3 : node 2`.
-/
def bdd1 (I : Vector Bool numVars) : Bool := if I[1] then I[3] || I[4] else I[4]

/--
The function described by `test/valid/2.bdd`. The support variables are `.ids 0 1 2 3`,
the root is node 7, and the nodes are:
- node 2 = `x3`,
- node 3 = `x2 ? node 2 : ⊤`,
- node 4 = `x2 ? ⊤ : node 2`,
- node 5 = `x1 ? node 3 : ¬node 4`,
- node 6 = `x1 ? ⊤ : ¬node 2`,
- node 7 = `x0 ? node 5 : node 6`.
-/
def bdd2 (I : Vector Bool numVars) : Bool :=
  let node2 := I[3]
  let node3 := if I[2] then node2 else true
  let node4 := if I[2] then true else node2
  let node5 := if I[1] then node3 else !node4
  let node6 := if I[1] then true else !node2
  if I[0] then node5 else node6

/-- A test file, together with the function it should denote. -/
structure SemanticTest where
  path : System.FilePath
  expected : Vector Bool numVars → Bool

def semanticTests : List SemanticTest := [

  ⟨"test/valid/1.bdd", bdd1⟩,
  -- `.rootids -4`: the root is the complement of node 4.
  ⟨"test/valid/1-negated-root.bdd", fun I ↦ !bdd1 I⟩,
  -- A comment,  and a tab in the header.
  ⟨"test/valid/1-comment.bdd", bdd1⟩,
  -- Complemented else-edges to non-terminal nodes (`5 1 1 3 -4` and `6 1 1 1 -2`).
  ⟨"test/valid/2.bdd", bdd2⟩,
  -- Constant BDDs: one node, no support variables, empty `.ids` and `.permids` lines.
  ⟨"test/valid/const-true.bdd", fun _ ↦ true⟩,
  ⟨"test/valid/const-false.bdd", fun _ ↦ false⟩
]

/--
Files that the parser should reject. Each file is a valid file with a single change, so that it is
invalid for the reason given in the comment.
-/
def invalidFiles : List System.FilePath := [
  -- The first node is not the terminal node `1 T 1 0 0`.
  "test/invalid/not-terminal.bdd",
  -- The file ends in the header, before `.nodes`.
  "test/invalid/truncated-header.bdd",
  -- The file ends after node 3 of 4.
  "test/invalid/truncated-nodes.bdd",
  -- The file ends after the last node, without `.end`.
  "test/invalid/missing-end.bdd",
  -- There is a node after the last node.
  "test/invalid/extra-node.bdd",
  -- `.ids` (and `.permids`) are not sorted. Reading the node variables as positions in `.ids`
]

/-- All `2 ^ numVars` inputs. -/
def allInputs : List (Vector Bool numVars) :=
  (List.range (2 ^ numVars)).map fun k ↦ Vector.ofFn fun i ↦ (k >>> i.val) % 2 == 1

/-- Run a semantic test, returning an error message if it fails. -/
def SemanticTest.run (t : SemanticTest) : IO (Option String) := do
  let s ← IO.FS.readFile t.path
  match BddParser.parseBdd s with
  | .ok B =>
    if h : B.nvars ≤ numVars then
      let wrong := allInputs.filter fun I ↦ B[I] != t.expected I
      if wrong.isEmpty then
        return none
      else
        return some s!"{wrong.length} of {allInputs.length} inputs give the wrong value, \
          e.g. {wrong.head!.toList}"
    else
      return some s!"expected at most {numVars} variables, but the BDD has {B.nvars}"
  | .error e =>
    return some s!"parsing failed: {e}"

/-- Check that parsing a file fails, returning an error message if it does not. -/
def runInvalid (path : System.FilePath) : IO (Option String) := do
  let s ← IO.FS.readFile path
  match BddParser.parseBdd s with
  | .ok _ => return some "parsing succeeded, but the file is invalid"
  | .error _ => return none

def main : IO UInt32 := do
  let semantic ← semanticTests.mapM fun t ↦ (t.path, ·) <$> t.run
  let invalid ← invalidFiles.mapM fun path ↦ (path, ·) <$> runInvalid path
  let results := semantic ++ invalid
  let mut failures := 0
  for (path, result) in results do
    match result with
    | none => IO.println s!"ok    {path}"
    | some msg =>
      IO.println s!"FAIL  {path}: {msg}"
      failures := failures + 1
  IO.println s!"{results.length - failures} passed, {failures} failed"
  return if failures = 0 then 0 else 1
