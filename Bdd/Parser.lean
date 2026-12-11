module

public import Bdd.BDD

import Mathlib.Data.String.Defs
import ParseIt
import all Bdd.BDD
import Bdd.Reduce

open ParseIt

def Option.toExcept {α ε} (a? : Option α) (e : ε) : Except ε α :=
  match a? with
  | none => .error e
  | some a => .ok a

def String.Slice.toPos? (s : String.Slice) : Option { n : ℕ // 0 < n } := do
  let i ← s.toNat?
  if h : 0 < i then some ⟨i, h⟩ else none

def String.Slice.toFin? (n : ℕ) (s : String.Slice)  : Option (Fin n) := do
  let i ← s.toNat?
  if h : i < n then return ⟨i, h⟩ else none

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
  /-- A keyword occurs more than once in the header. -/
  | duplicateKeyword (key : String)
  /-- A mandatory keyword does not occur in the header. -/
  | missingKeyword (key : String)
  /-- The value following a keyword is invalid. -/
  | invalidValue (key expected found : String)
  /-- The value following a keyword does not have the expected number of words. -/
  | wrongNumberOfValues (key : String) (expectedNumber : ℕ) (expected : String) (found : ℕ)
  /-- The file contains ADDs (`.add`), which are not supported. -/
  | unsupportedAdd
  /-- The file is not in text mode (`.mode A`). -/
  | unsupportedMode (mode : Char)
  /-- The variable indices in `.ids` are not strictly increasing. -/
  | unsortedIds
  /-- The file does not contain exactly one root. -/
  | unsupportedRoots
  /-- The first node is not the terminal node. -/
  | invalidTerminalNode
  /-- A node line does not have the expected form. -/
  | invalidNodeLine (id : ℕ)
  /-- A node id is not a non-zero integer between `-numNodes` and `numNodes`. -/
  | invalidNodeId (numNodes : ℕ) (found : String)
  /-- A variable is not a natural number smaller than the number of support variables. -/
  | invalidVariable (numSuppVars : ℕ) (found : String)
  /-- The file ends while `expected` is still to be read. -/
  | unexpectedEndOfFile (expected : String)
  /-- The line after the last node is not `.end`. -/
  | missingEnd (found : String)
  /-- The BDD is not ordered. -/
  | notOrdered
  /-- An unexpected character was found at the given position while parsing the string `s`. -/
  | parseUnexpected (s : String.Slice) (pos : String.Pos.Raw)
  /-- Add an error message to the error `e`. -/
  | addMessage (e : ParserError) (msg : String)

instance : ParseIt.Error ParserError ParseIt.CharIterator Char where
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
  | .duplicateKeyword key => s!"The keyword {key} occurs more than once in the header."
  | .missingKeyword key => s!"The header does not contain the mandatory keyword {key}."
  | .invalidValue key expected found =>
    s!"{key} should be followed by {expected}, but found {found.quote}."
  | .wrongNumberOfValues key expectedNumber expected found =>
    s!"{key} should be followed by {expectedNumber} {expected}, but found {found} values."
  | .unsupportedAdd => "ADDs (.add) are not supported."
  | .unsupportedMode mode =>
    s!"Only text mode (.mode A) is supported, but found .mode {mode}."
  | .unsortedIds => ".ids should list the variable indices in strictly increasing order."
  | .unsupportedRoots => "Currently only bdds with exactly one root are supported."
  | .invalidTerminalNode => "The first node should represent ⊤, \
      and the line is expected to be of the form \"1 ⊤ 1 0 0\""
  | .invalidNodeLine id =>
    s!"Expected \"{id} [<var-extrainfo>] <var-index> <index-high> <index-low>\""
  | .invalidNodeId numNodes found =>
    s!"Expected a non-zero integer between -{numNodes} and {numNodes}, but got {found}."
  | .invalidVariable numSuppVars found =>
    s!"Expected a natural number less than {numSuppVars}, but got {found}."
  | .unexpectedEndOfFile expected => s!"The file ended unexpectedly, expected {expected}."
  | .missingEnd found => s!"Expected \".end\" after the last node, but found {found.quote}."
  | .notOrdered =>
    "The given bdd is not ordered. Note that the parser requires variable ordering \
    to match the variable ids, and .permids is currently ignored."
  | .parseUnexpected s pos =>
    let ⟨k, offset, line⟩ := lineInfo s pos
    f!"Unexpect character on line {k}:\n{line}\n{String.replicate offset ' '}^\n"
  | .addMessage e msg => msg ++ .indentD e.format

public instance : ToString ParserError where
  toString e := e.format.pretty

abbrev Parser := ParseIt.Parser ParserError ParseIt.CharIterator Char

/--
A pointer (or node-id) in the DDDMP-file is a non-zero integer between `-numNodes` and `numNodes`.
-/
structure DddmpPointer (numNodes : ℕ) where
  val : ℕ
  neZero : val ≠ 0
  isLe : val ≤ numNodes
  isPos : Bool

def DddmpPointer.ofInt? (numNodes : ℕ) (x : ℤ) : Except ParserError (DddmpPointer numNodes) := do
  let val := x.natAbs
  if h : val ≠ 0 ∧ val ≤ numNodes then
    return ⟨val, h.1, h.2, 0 < x⟩
  else
    throw <| .invalidNodeId numNodes (toString x)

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

/-- Parse zero or more whitespace characters and ignore the results. -/
def dropWhitespace : Parser Unit :=
  dropMany (Char.space <|> Char.tab)

def parseFin (n : ℕ) : Parser (Fin n) := do
  let i ← Char.ASCII.parseNat
  if h : i < n then
    return ⟨i, h⟩
  else
    throwUnexpectedWithMessage none s!"Expected a natural number less then {n}."

def parsePos : Parser { n // 0 < n } := do
  let i ← Char.ASCII.parseNat
  if h : 0 < i then
    return ⟨i, h⟩
  else
    throwUnexpectedWithMessage none s!"Expected a positive natural number."

/-- Parse character until encountering whitespace, and return the parsed string. -/
def parseWord : Parser String :=
  let stop := lookAhead <| drop 1 (Char.ASCII.whitespace <|> Char.ASCII.lf) <|> endOfInput
  Prod.fst <$> foldlUntil String.push "" stop anyToken

def parseVector {α} (m : ℕ) (p : Parser α) : Parser (Vector α m) := do
  let as ← takeMany (p <* dropWhitespace)
  if h : as.size = m then
    return ⟨as, h⟩
  else
    throw <| .wrongNumberOfValues sorry m sorry as.size

def parseOption {α} (p : Parser α) : Parser (Option α) :=
  some <$> p <|> return none

def parseLine : Parser String :=
  Prod.fst <$> foldlUntil String.push "" (lookAhead Char.eol) anyToken

def dropComment : Parser Unit :=
  token '#' *> dropUntil Char.eol anyToken *> return

def parseDddmpPointer (numNodes : ℕ) : Parser (DddmpPointer numNodes) := do
  let x ← Char.ASCII.parseInt
  liftExcept <| DddmpPointer.ofInt? numNodes x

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

partial def parseMandatoryField {α} (key : String) (p : Parser α) : Parser α :=
  dropComment *> parseMandatoryField key p <|>
  Char.string key *> dropWhitespace *> p <* dropWhitespace <* Char.eol

partial def parseOptionalField {α} (key : String) (p : Parser α) : Parser (Option α) :=
  dropComment *> parseOptionalField key p <|>
  parseOption (Char.string key *> dropWhitespace *> p <* dropWhitespace <* Char.eol)

/-
  .ver .add .bdd .mode  .varinfo  .dd  .nnodes  .nvars  .nsuppvars                                                                 │                                No changes this session
  .suppvarnames  .orderedvarnames  .ids  .permids  .auxids                                                                │
  .nroots  .rootids  .rootnames  .nodes … .end
-/

def parseHeader : Parser Header := do
  let version ← parseOptionalField ".ver" parseWord
  let add ← parseOptionalField ".add" <| pure ()
  if add.isSome then throw .unsupportedAdd
  let _ ← parseOptionalField ".bdd" <| pure ()
  /- `.mode`: `A` for text, `B` for binary. -/
  let mode ← parseMandatoryField ".mode" <| Char.ASCII.alpha
  if mode != 'A' then throw <| .unsupportedMode mode
  let varInfo := (← parseOptionalField ".varinfo" (parseFin 5)).getD 0
  let ddName ← parseOptionalField ".dd" parseLine
  let numNodes ← parseMandatoryField ".nnodes" parsePos
  let numVars ← parseMandatoryField ".nvars" Char.ASCII.parseNat
  let numSuppVars ← parseMandatoryField ".nsuppvars" Char.ASCII.parseNat
  let suppVarNames ← parseOptionalField ".suppvarnames" <| parseVector numSuppVars parseWord
  let orderedVarNames ← parseOptionalField ".orderedvarnames" <| parseVector numVars parseWord
  let ids ← parseMandatoryField ".ids" <| parseVector numSuppVars <| parseFin numVars
  let permids ← parseMandatoryField ".permids" <| parseVector numSuppVars <| parseFin numVars
  let _ ← parseOptionalField ".auxids" <| parseVector numSuppVars <| parseFin numVars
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
Parse the line containing the node with the given id, and return the variable index, the
high index and the low index.
-/
def parseNodeLine (header : Header) (id : ℕ) : Parser (Fin header.numVars × ℤ × ℤ) := do
  Char.string (toString id) *> dropWhitespace
  if header.varinfo ≠ 4 then parseWord *> dropWhitespace
  let var ← parseVar header <* dropWhitespace
  let high ← Char.ASCII.parseInt <* dropWhitespace
  let low ← Char.ASCII.parseInt <* dropWhitespace <* Char.eol
  return ⟨var, high, low⟩

/--
The DDDMP library uses a node for representing `⊤`. In contrast, in this bdd library there is
no separate node for `⊤`, instead `Pointer` stores references to `⊤` and `⊥`.
In the current implementation, the DDDMP library lists the BDD nodes using a post-order
strategy, in such a way that a node is never listed before its Then/Else children.
This implies that the first node is always `⊤`, which is checked here to ensure that the
further parsing is correct.
-/
def checkTopNode (header : Header) : Parser Unit := do
  let ⟨var, high, low⟩ ← parseNodeLine header 1
  if var.val ≠ 1 || high ≠ 0 || low ≠ 0 then
    throw <| .invalidTerminalNode

/--
Read the node with the given id. Each node is expected to be on a separate line in the following
format `<id> <var-extrainfo> <var-index> <index-high> <index-low>`,
where `<var-extrainfo>` is optional.

Currently `.varinfo` is ignored.
-/
def parseNode (header : Header) (id : ℕ) :
    Parser (Node header.numVars (2 * (header.numNodes - 1))) := do
  let ⟨var, high, low⟩ ← parseNodeLine header id
  let high ← liftExcept <| DddmpPointer.ofInt? header.numNodes high
  let low ← liftExcept <| DddmpPointer.ofInt? header.numNodes low
  return ⟨var, low.toPointer, high.toPointer⟩

def parseBdd' : Parser ((n m : ℕ) × Bdd n m) := do
  let header ← parseHeader
  if h1 : header.rootIds.size ≠ 1 then
    throw .unsupportedRoots
  else
    parseMandatoryField ".nodes" <| return ()
    checkTopNode header
    let pos_nodes ← (Vector.range' 2 (header.numNodes - 1)).mapM (parseNode header)
    Char.string ".end" *> dropWhitespace
    let root := header.rootIds[0]
    let nodes := (pos_nodes.flatMap fun N ↦ #v[N, N.compl]).cast (by omega)
    return ⟨header.numVars, 2 * (header.numNodes - 1), Bdd.mk nodes root.toPointer⟩

public def parseBdd (s : String.Slice) : Except ParserError BDD := do
  let ⟨n, m, B⟩ ← parseBdd'.parseSlice s
  if h1 : B.isOrdered then
    let O : OBdd n m := ⟨B, B.ordered_of_isOrdered h1⟩
    let ⟨⟨s, O'⟩, h, _⟩ := Reduce.oreduce O
    return ⟨n, s, O', h⟩
  else
    throw .notOrdered

end BddParser
