module

public import Bdd.BDD

import Mathlib.Data.String.Defs
public import ParseIt
import all Bdd.BDD

open ParseIt

def Pointer.compl {m} : Pointer (2 * m) → Pointer (2 * m)
  | terminal b => terminal (not b)
  | node i =>
    if h : i.val % 2 = 0 then
      node ⟨i + 1, by omega⟩
    else
      node ⟨i - 1, by omega⟩

def Node.compl {n m} (N : Node n (2 * m)) : Node n (2 * m) :=
  ⟨N.var, N.low.compl, N.high.compl⟩

/-- A sound but incomplete test to check whether a `Bdd` is ordered. -/
def Bdd.isOrdered {n m} (B : Bdd n m) : Bool :=
  B.heap.all fun N =>  N.var.val < N.low.toVar B.heap ∧ N.var.val < N.high.toVar B.heap

lemma Bdd.ordered_of_isOrdered {n m} {B : Bdd n m} (h1 : B.isOrdered) : B.Ordered := by
  simp only [isOrdered, Bool.decide_and, Vector.all_eq_true, Bool.and_eq_true,
    decide_eq_true_eq] at h1
  rw [ordered_iff']
  rintro p q hp ⟨⟩
  case low => simp_all [Fin.lt_def, Pointer.toVar_node]
  case high => simp_all [Fin.lt_def, Pointer.toVar_node]

namespace BddParser

/-- The errors that can occur while parsing a BDD in the DDDMP format. -/
public inductive ParserError where
  /-- A keyword is not followed by the expected number of values. -/
  | wrongNumberOfValues (expectedNumber : ℕ) (found : ℕ)
  /-- The file is not in text mode (`.mode A`). -/
  | unsupportedMode (mode : Char)
  /-- The file does not contain exactly one root. -/
  | unsupportedRoots
  /-- A node id is not a non-zero integer between `-numNodes` and `numNodes`. -/
  | invalidNodeId (numNodes : ℕ) (found : String)
  /-- The BDD is not ordered. -/
  | notOrdered
  /-- An unexpected character was found at the given position while parsing the string `s`. -/
  | parseUnexpected (s : String.Slice) (pos : String.Pos.Raw)
  /-- Add an error message to the error `e`. -/
  | addMessage (e : ParserError) (msg : String)

public instance : ParseIt.Error ParserError ParseIt.CharIterator Char where
  unexpected it _ := .parseUnexpected it.internalState.slice it.internalState.pos.offset
  addMessage e _ m := .addMessage e m

/-- Line number, column, and text of the line that contains position `pos`. -/
def lineInfo (s : String.Slice) (pos : String.Pos.Raw) : Nat × Nat × String :=
  let pos := s.pos! pos
  -- lines before `pos` in reverse order
  -- TODO : there is currently a bug in `revSplit`, check whether it has been fixed.
  -- https://github.com/leanprover/lean4/issues/16305
  let before := (s.sliceTo pos).revSplit '\n'
  -- lines after `pos`
  let after := (s.sliceFrom pos).split '\n'
  let lineNo := before.length
  -- first part of the current line
  let pre := before.first?.getD ""
  let col := pre.positions.length
  -- last part of the current line
  let post := after.first?.getD ""
  (lineNo, col, pre.toString ++ post.toString)

public def ParserError.format : ParserError → Std.Format
  | .wrongNumberOfValues expectedNumber found =>
    s!"Expected {expectedNumber} values, but found {found} values."
  | .unsupportedMode mode =>
    s!"Only text mode (.mode A) is supported, but found .mode {mode}."
  | .unsupportedRoots => "Currently only bdds with exactly one root are supported."
  | .invalidNodeId numNodes found =>
    s!"Expected a non-zero integer between -{numNodes} and {numNodes}, but got {found}."
  | .notOrdered =>
    "The given bdd is not ordered. Note that the parser requires variable ordering \
    to match the variable ids, and .permids is currently ignored."
  | .parseUnexpected s pos =>
    let ⟨k, offset, line⟩ := lineInfo s pos
    f!"Unexpected character on line {k}:\n{line}\n{String.replicate offset ' '}^\n"
  | .addMessage e msg => msg ++ .indentD e.format

public instance : ToString ParserError where
  toString e := e.format.pretty

public abbrev Parser := ParseIt.Parser ParserError ParseIt.CharIterator Char

/--
A pointer (or node-id) in the DDDMP-file is a non-zero integer between `-numNodes` and `numNodes`.
-/
structure DddmpPointer (numNodes : ℕ) where
  val : ℕ
  neZero : val ≠ 0
  isLe : val ≤ numNodes
  isPos : Bool

/--
The DDDMP format supports complemented edges, but the library does not. The nodes in the
DDDMP format follow a 1-based numbering, whereas the library uses a 0-based numbering.
In addition the DDDMP-format has a node for `⊤`, but the library does not. Therefore, each
original non-terminal node `n` is mapped to `2 * (n - 2)` and its negation `-n` is mapped
to `2 * (n - 2) + 1`.
-/
def DddmpPointer.toPointer {numNodes} (node : DddmpPointer numNodes) :
    Pointer (2 * (numNodes - 1)) :=
  if h : node.val = 1 then
    .terminal node.isPos
  else if node.isPos then
    .node ⟨2 * node.val - 4, by grind only [node.isLe, node.neZero]⟩
  else
    .node ⟨2 * node.val - 3, by grind only [node.isLe, node.neZero]⟩

def parseHorizontalWhitespace : Parser Char :=
  withErrorMessage "expected a whitespace character" <|
    tokenFilter fun c => c == ' ' || c == '\t'

/-- Parse zero or more whitespace characters and ignore the results. -/
def dropWhitespace : Parser Unit :=
  dropMany parseHorizontalWhitespace

/-- Parse one or more whitespace characters and ignore the results. -/
def dropWhitespace1 : Parser Unit :=
  dropMany1 parseHorizontalWhitespace

def dropComments : Parser Unit :=
  dropMany <| (token '#' *> dropUntil Char.eol anyToken) <|> Char.eol

def parseFin (n : ℕ) : Parser (Fin n) := do
  let i ← Char.ASCII.parseNat
  if h : i < n then
    return ⟨i, h⟩
  else
    throwUnexpectedWithMessage none s!"Expected a natural number less than {n}."

def parsePos : Parser { n // 0 < n } := do
  let i ← Char.ASCII.parseNat
  if h : 0 < i then
    return ⟨i, h⟩
  else
    throwUnexpectedWithMessage none s!"Expected a positive natural number."

/--
Parse a non-empty sequence of non-whitespace characters until encountering whitespace,
and return the parsed string.
-/
def parseWord : Parser String := do
  let p := tokenFilter (! ·.isWhitespace)
  foldl String.push (String.singleton (← p)) p

def parseVector {α} (m : ℕ) (p : Parser α) : Parser (Vector α m) := do
  let as ← sepBy dropWhitespace1 p
  if h : as.size = m then
    return ⟨as, h⟩
  else
    throw <| .wrongNumberOfValues m as.size

def parseOption {α} (p : Parser α) : Parser (Option α) :=
  some <$> p <|> return none

def parseDddmpPointer (numNodes : ℕ) : Parser (DddmpPointer numNodes) := do
  let x ← Char.ASCII.parseInt
  let val := x.natAbs
  if h : val ≠ 0 ∧ val ≤ numNodes then
    return ⟨val, h.1, h.2, 0 < x⟩
  else
    throw <| .invalidNodeId numNodes (toString x)

/--
The header of a DDDMP file. The format has no written specification; the fields follow the
reader `DddmpBddReadHeader` (`dddmp/dddmpLoad.c`) and the writer `DddmpCuddBddArrayStore`
(`dddmp/dddmpStoreBdd.c`) of the CUDD library.

The optional field `.auxids` is not stored, as it doesn't seem to have a fixed meaning outside the
CUDD library.

The fields `.ver`, `.varinfo`, `.dd`, `.suppvarnames`, `.orderedvarnames`, `.permids` and
`.rootnames` are stored, but currently not used.
-/
structure Header where
  /-- `.ver`, e.g. `DDDMP-2.0`. -/
  version : Option String
  /--
  `.varinfo`: the extra information in each node line. Depending on the value the node lines look as
  follows:
  - `0-3` : `<id> <extra> <var> <high> <low>`, where extra is the variable index (varinfo `0`),
    the level (varinfo `1`), the auxid (varinfo `2`) or the name (varinfo `3`).
  - `4` : `<id> <var> <high> <low>`
  Defaults to `0` when absent, as in CUDD. -/
  varinfo : Fin 5
  /-- `.dd`: the name of the decision diagram. -/
  ddName : Option String
  /-- `.nnodes`: the number of nodes, including the terminal node. -/
  numNodes : { n : Nat // 0 < n }
  /-- `.nvars`: the total number of variables of the BDD manager. -/
  numVars : ℕ
  /-- `.nsuppvars`: the number of variables the BDD actually depends on. -/
  numSuppVars : ℕ
  /-- `.suppvarnames`: the names of the support variables, in the same order as `ids`. -/
  suppVarNames : Option (Vector String numSuppVars)
  /-- `.orderedvarnames`: the names of all variables, ordered by level. -/
  orderedVarNames : Option (Vector String numVars)
  /-- `.ids`: the variable indices of the support variables, in increasing order. -/
  ids : Vector (Fin numVars) numSuppVars
  /-- `.permids`: the level (position in the variable order) of each support variable. -/
  permIds : Vector (Fin numVars) numSuppVars
  /-- `.nroots`: the number of roots. -/
  numRoots : ℕ
  /-- `.rootnames`: the names of the roots. -/
  rootNames : Option (Vector String numRoots)
  /-- `.rootids`: the node of each root; a negative id denotes a complemented root. -/
  rootIds : Vector (DddmpPointer numNodes) numRoots

def parseMandatoryField {α} (key : String) (p : Parser α) : Parser α :=
    withErrorMessage s!"Parsing the mandatory header field {key}" do
  dropComments
  Char.string key *> dropWhitespace *> p <* dropWhitespace <* Char.eol

def parseOptionalField {α} (key : String) (p : Parser α) : Parser (Option α) :=
    withErrorMessage s!"Parsing the optional header field {key}" do
  dropComments
  match ← parseOption (Char.string key) with
    | none => return none
    | some _ => some <$> (dropWhitespace *> p <* dropWhitespace <* Char.eol)

def parseHeader : Parser Header := do
  let version ← parseOptionalField ".ver" parseWord
  /- `.mode`: `A` for text, `B` for binary. -/
  let mode ← parseMandatoryField ".mode" <| Char.ASCII.alpha
  if mode != 'A' then throw <| .unsupportedMode mode
  let varInfo := (← parseOptionalField ".varinfo" (parseFin 5)).getD 0
  let ddName ← parseOptionalField ".dd" parseWord
  let numNodes ← parseMandatoryField ".nnodes" parsePos
  let numVars ← parseMandatoryField ".nvars" Char.ASCII.parseNat
  let numSuppVars ← parseMandatoryField ".nsuppvars" Char.ASCII.parseNat
  let suppVarNames ← parseOptionalField ".suppvarnames" <| parseVector numSuppVars parseWord
  let orderedVarNames ← parseOptionalField ".orderedvarnames" <| parseVector numVars parseWord
  let ids ← parseMandatoryField ".ids" <| parseVector numSuppVars <| parseFin numVars
  let permids ← parseMandatoryField ".permids" <| parseVector numSuppVars <| parseFin numVars
  let _ ← parseOptionalField ".auxids" <| parseVector numSuppVars <| Char.ASCII.parseInt
  let numRoots ← parseMandatoryField ".nroots" Char.ASCII.parseNat
  let rootNames ← parseOptionalField ".rootnames" <| parseVector numRoots parseWord
  let rootIds ← parseMandatoryField ".rootids" <| parseVector numRoots (parseDddmpPointer numNodes)
  return ⟨version, varInfo, ddName, numNodes, numVars, numSuppVars, suppVarNames,
    orderedVarNames, ids, permids, numRoots, rootNames, rootIds⟩

/--
The DDDMP format makes a distinction between variables and support variables. For each bdd,
the support variables are the variables actually occurring in the (internal representation of) the
bdd (listed in `header.ids`). When representing the nodes in the DDDMP file, the support variables
are used, where each of the support variables is identified by its position in `header.ids`.

The order of the variables in the `Bdd` is given by `header.permIds`. In this library the names and
the order coincide, and correctness of this function relies on `header.ids = header.permIds`.
-/
def parseVar (header : Header) : Parser (Fin header.numVars) :=
  return header.ids[← parseFin header.numSuppVars]

/--
Read the node with the given id. Each node is expected to be on a separate line in the following
format `<id> <var-extrainfo> <var-index> <index-high> <index-low>`,
where `<var-extrainfo>` is dropped if `header.varinfo` is `4`.
-/
def parseNode (header : Header) (id : ℕ) :
    Parser (Node header.numVars (2 * (header.numNodes - 1))) := do
  dropComments
  Char.string (toString id) *> dropWhitespace1
  if header.varinfo ≠ 4 then parseWord *> dropWhitespace1
  let var ← parseVar header <* dropWhitespace1
  let high ← parseDddmpPointer header.numNodes <* dropWhitespace1
  let low ← parseDddmpPointer header.numNodes <* dropWhitespace <* Char.eol
  return ⟨var, low.toPointer, high.toPointer⟩

/--
The DDDMP library uses a node for representing `⊤`. In contrast, in this bdd library there is
no separate node for `⊤`, instead `Pointer` stores references to `⊤` and `⊥`.
In the current implementation, the DDDMP library lists the BDD nodes using a post-order
strategy, in such a way that a node is never listed before its Then/Else children.
This implies that the first node is always `⊤`, which is checked here to ensure that the
further parsing is correct.
-/
def checkTopNode (header : Header) : Parser Unit :=
  withErrorMessage "The first node should represent ⊤." do
    dropComments
    Char.string "1" *> dropWhitespace1
    if header.varinfo ≠ 4 then Char.string "T" *> dropWhitespace1
    Char.string "1" *> dropWhitespace1
    Char.string "0" *> dropWhitespace1
    Char.string "0" *> dropWhitespace <* Char.eol

def parseRawBdd : Parser ((n m : ℕ) × Bdd n m) := do
  let header ← parseHeader
  if h1 : header.rootIds.size ≠ 1 then
    throw .unsupportedRoots
  else
    parseMandatoryField ".nodes" <| return ()
    checkTopNode header
    let pos_nodes ← (Vector.range' 2 (header.numNodes - 1)).mapM (parseNode header)
    Char.string ".end" *> dropWhitespace <* (drop 1 Char.eol <|> endOfInput)
    let root := header.rootIds[0]
    let nodes := (pos_nodes.flatMap fun N ↦ #v[N, N.compl]).cast (by omega)
    return ⟨header.numVars, 2 * (header.numNodes - 1), Bdd.mk nodes root.toPointer⟩

/-- Bdd parser for the DDDMP-format. Ignores lines after `.end`. -/
public def parseBdd' : Parser BDD := do
  let ⟨n, m, B⟩ ← parseRawBdd
  if h1 : B.isOrdered then
    let O : OBdd n m := ⟨B, B.ordered_of_isOrdered h1⟩
    let ⟨⟨s, O'⟩, h, _⟩ := Reduce.oreduce O
    return ⟨n, s, O', h⟩
  else
    throw .notOrdered

/-- Parse a bdd from the DDDMP-format. Lines after `.end` are ignored. -/
public def parseBdd (s : String.Slice) : Except ParserError BDD := do
  parseBdd'.parseSlice s

/-- Parse a bdd-file in the DDDMP-format. -/
public def parseBddFile (path : System.FilePath) : IO BDD := do
  let s ← IO.FS.readFile path
  match (parseBdd' <* endOfInput).parseString s with
  | .ok B => return B
  | .error e => throw <| IO.userError <| toString e

end BddParser
