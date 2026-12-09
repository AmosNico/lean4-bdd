module

import Mathlib.Algebra.Group.Nat.Even

public import Bdd.BDD
import all Bdd.BDD
import Bdd.Reduce

/-- The errors that can occur while parsing a BDD in the DDDMP format. -/
inductive ParserError where
  /-- A line differs from what was expected. -/
  | unexpectedLine (expected found : String)
  /-- A header line contains only a keyword, without a value. -/
  | missingValue (line : String)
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
  | unsupportedMode (mode : String)
  /-- The variable order differs from the order of the variable indices. -/
  | unsupportedPermutation
  /-- The first node is not the terminal node. -/
  | invalidTerminalNode
  /-- A node line does not have the expected form. -/
  | invalidNodeLine (id : ℕ)
  /-- A field of a node line is invalid. -/
  | invalidNodeField (field : String)
  /-- A node id is not a non-zero integer between `-numNodes` and `numNodes`. -/
  | invalidNodeId (numNodes : ℕ) (found : String)
  /-- A variable is not a natural number smaller than the number of support variables. -/
  | invalidVariable (numSuppVars : ℕ) (found : String)
  /-- The file does not contain exactly one root. -/
  | expectedSingleRoot
  /-- The BDD is not ordered. -/
  | notOrdered

instance : ToString ParserError where
  toString
    | .unexpectedLine expected found =>
      s!"Expected {expected}, but found {found} while parsing the BDD."
    | .missingValue line => s!"Expected a keyword followed by a value, but found {line.quote}."
    | .duplicateKeyword key => s!"The keyword {key} occurs more than once in the header."
    | .missingKeyword key => s!"The header does not contain the mandatory keyword {key}."
    | .invalidValue key expected found =>
      s!"{key} should be followed by {expected}, but found {found.quote}."
    | .wrongNumberOfValues key expectedNumber expected found =>
      s!"{key} should be followed by {expectedNumber} {expected}, but found {found} values."
    | .unsupportedAdd => "ADDs (.add) are not supported."
    | .unsupportedMode mode =>
      s!"Only text mode (.mode A) is supported, but found .mode {mode}."
    | .unsupportedPermutation => "Permutations of variables are currently not supported."
    | .invalidTerminalNode => "The first node should represent ⊤, \
        and the line is expected to be of the form \"1 ⊤ <var> 0 0\""
    | .invalidNodeLine id =>
      s!"Expected \"{id} <var-extrainfo> <var-index> <index-high> <index-low>\""
    | .invalidNodeField field => s!"The {field} is not valid."
    | .invalidNodeId numNodes found =>
      s!"Expected a non-zero integer between -{numNodes} and {numNodes}, but got {found}."
    | .invalidVariable numSuppVars found =>
      s!"Expected a natural number less than {numSuppVars}, but got {found}."
    | .expectedSingleRoot => "Expected a single root node."
    | .notOrdered => "The given bdd is not ordered"

def throwParserError {α} (e : ParserError) : IO α :=
  throw <| IO.userError <| toString e

def checkLine (h : IO.FS.Handle) (s : String) : IO Unit := do
  let line ← h.getLine
  if line.trimAscii == s then
    return
  else
    throwParserError <| .unexpectedLine s.quote s!"{line.quote} {(← h.readToEnd).quote}"

def readNamedLine (h : IO.FS.Handle) (name : String) : IO (List String.Slice) := do
  let line ← h.getLine
  let line := line.trimAscii
  let x :: xs := (line.split " ").toList
    | throwParserError <| .unexpectedLine s!"{name.quote} followed by something" line.copy.quote
  if x == name then
    return xs
  else
    throwParserError <| .unexpectedLine name.quote x.copy.quote

def String.toFin? (n : ℕ) (s : String) : Option (Fin n) := do
  let i ← s.toNat?
  if h : i < n then some ⟨i, h⟩ else none

def String.Slice.toPos? (s : String.Slice) : Option { n : ℕ // 0 < n } := do
  let i ← s.toNat?
  if h : 0 < i then some ⟨i, h⟩ else none

def String.Slice.toFin? (n : ℕ) (s : String.Slice)  : Option (Fin n) := do
  let i ← s.toNat?
  if h : i < n then return ⟨i, h⟩ else none

structure DddmpPointer (numNodes : ℕ) where
  val : ℕ
  neZero : val ≠ 0
  isLe : val ≤ numNodes
  isPos : Bool

def parseDddmpPointer (s : String.Slice) (numNodes : ℕ) :
    Except ParserError (DddmpPointer numNodes) := do
  let some x := s.toInt?
    | throw <| .invalidNodeId numNodes s.copy
  let val := x.natAbs
  if h : val ≠ 0 ∧ val ≤ numNodes then
    return ⟨val, h.1, h.2, 0 < x⟩
  else
    throw <| .invalidNodeId numNodes s.copy

/--
The DDDMP format supports complemented edges, but the library does not. The nodes in the
DDDMP format follow a 0-based numbering, whereas the libray uses a 0-based numbering.
In addition the DDDMP-format has a node for `⊤`, but the libray does not. Therefore, each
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

abbrev Header' := Std.HashMap String.Slice String.Slice

partial def parseHeader' (h : IO.FS.Handle) (header : Header') : IO Header' := do
  let line ← h.getLine
  let line := line.trimAscii
  match line.find? " " with
  | some pos =>
    let name := line.sliceTo pos
    if name ∈ header then
      throwParserError <| .duplicateKeyword name.copy
    else
      let value := (line.sliceFrom pos).trimAsciiStart
      parseHeader' h (header.insert name value)
  | none =>
    if line == ".nodes" then
      return header
    else
      throwParserError <| .missingValue line.copy

/-- Split a header value into its whitespace-separated words. -/
def splitWords (s : String.Slice) :=
  s.split Char.isWhitespace |>.filter (!String.Slice.isEmpty ·)

/-- The value of a mandatory header keyword. -/
def Header'.get (header : Header') (key : String) : Except ParserError String.Slice := do
  let some value := header[key.toSlice]?
    | throw <| .missingKeyword key
  return value

/-- Parse the value of an optional header keyword, if it is present. -/
def Header'.getOptional (header : Header') (key : String) : (Option String.Slice) :=
  header[key.toSlice]?

def Option.toExcept {α ε} (a? : Option α) (e : ε) : Except ε α :=
  match a? with
  | none => .error e
  | some a => .ok a

def parseNatValue (key : String) (value : String.Slice) : Except ParserError ℕ :=
  value.toNat?.toExcept <| .invalidValue key "a natural number" value.copy

def parseFinValue n (key : String) (value : String.Slice) : Except ParserError (Fin n) := do
  (value.toFin? n).toExcept <| .invalidValue key s!"a natural number less then {n}" value.copy

def parsePosValue (key : String) (value : String.Slice) : Except ParserError { n // 0 < n } := do
  value.toPos?.toExcept <| .invalidValue key "a positive number" value.copy

def parseIntValue (key : String) (value : String.Slice) : Except ParserError ℤ :=
  value.toInt?.toExcept <| .invalidValue key "an integer" value.copy

/-- Parse a value consisting of `m` words, each of which is parsed using `parse`. -/
def parseVector {α} (key : String) (m : ℕ) (parse : String.Slice → Except ParserError α)
    (expected : String) (value : String.Slice) : Except ParserError (Vector α m) := do
  let .ok as := (splitWords value).toArray.mapM parse
    | throw <| .invalidValue key expected value.copy
  if h : as.size = m then
    return ⟨as, h⟩
  else
    throw <| .wrongNumberOfValues key m expected as.size

/--
A root id refers to a node (numbered `1` to `numNodes`), where a negative id denotes the complement
of that node.
-/
def parseRootIdValue (numNodes : ℕ) (key : String) (value : String.Slice) : Except ParserError ℤ := do
  let e := ParserError.invalidValue key s!"a non-zero integer between -{numNodes} and {numNodes}"
    value.copy
  let i ← value.toInt?.toExcept e
  if i ≠ 0 ∧ i.natAbs ≤ numNodes then return i else throw e

/--
The header of a DDDMP file. The format has no written specification; the fields follow the
reader `DddmpBddReadHeader` (`dddmp/dddmpLoad.c`) and the writer `DddmpCuddBddArrayStore`
(`dddmp/dddmpStoreBdd.c`) of the CUDD library.

The optional field `auxids` is not stored, as it doesn't seem to have a fixed meaning outside the
CUDD library.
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

def Header'.toHeader (header : Header') : Except ParserError Header := do
  let version := header.getOptional ".ver" |>.map String.Slice.copy
  if header.contains ".add".toSlice then
    throw .unsupportedAdd
  /- `.mode`: `A` for text, `B` for binary. -/
  let mode ← header.get ".mode"
  if mode != "A" then
    throw <| .unsupportedMode mode.copy
  let varInfo ← parseFinValue 5 ".varinfo" (header.getOptional ".varinfo" |>.getD "0")
  let ddName := header.getOptional ".dd" |>.map String.Slice.copy
  let numNodes ← parsePosValue ".nnodes" (← header.get ".nnodes")
  let numVars ← parseNatValue ".nvars" (← header.get ".nvars")
  let numSuppVars ← parseNatValue ".nsuppvars" (← header.get ".nsuppvars")
  let suppVarNames ← header.getOptional ".suppvarnames" |>.mapM
    (parseVector ".suppvarnames" numSuppVars (.ok ·.copy) "variable names")
  let orderedVarNames ← header.getOptional ".orderedvarnames" |>.mapM
    (parseVector ".orderedvarnames" numVars (.ok ·.copy) "variable names")
  let ids ← parseVector ".ids" numSuppVars (parseFinValue numVars ".ids")
    s!"natural numbers smaller than {numVars}" (← header.get ".ids")
  let permids ← parseVector ".permids" numSuppVars (parseFinValue numVars ".permids")
    s!"natural numbers smaller than {numVars}" (← header.get ".permids")
  let numRoots ← parseNatValue ".nroots" (← header.get ".nroots")
  let rootNames ← header.getOptional ".rootnames" |>.mapM
    (parseVector ".rootnames" numRoots (.ok ·.copy) "root names")
  let rootIds ← parseVector ".rootids" numRoots (parseDddmpPointer · numNodes)
    s!"non-zero integers between -{numNodes.val} and {numNodes.val}" (← header.get ".rootids")
  return ⟨version, varInfo, ddName, numNodes, numVars, numSuppVars, suppVarNames,
    orderedVarNames, ids, permids, numRoots, rootNames, rootIds⟩

def parseHeader (h : IO.FS.Handle) : IO Header := do
  match (← parseHeader' h ∅).toHeader with
  | .ok header => return header
  | .error e => throwParserError e

/--
Parse the line containing the node with the given id, and return the variable index, the
high index and the low index.

Currently the information from `.varinfo` is ignored.
-/
def parseNodeLine (h : IO.FS.Handle) (id : ℕ) :
    IO (String.Slice × String.Slice × String.Slice) := do
  let line ← h.getLine
  let words := (splitWords line).toList
  match words with
  | [id', _, var, high, low]
  | [id', var, high, low] =>
    if id' != toString id then
      throwParserError <| .invalidNodeLine id
    else
      return (var, high, low)
  | _ => throwParserError (.invalidNodeLine id)

/--
The DDDMP library uses a node for representing `⊤`. In contrast, in this bdd library there is
no separate node for `⊤`, instead `Pointer` stores references to `⊤` and `⊥`.
In the current implementation, the DDDMP library the BDD nodes are listed using a post-order
strategy, in such a way that a node is never listed before its Then/Else children. This seems
to imply that the first node is always `⊤`, which is checked here to ensure that the further parsing
is correct.
-/
def checkTopNode (h : IO.FS.Handle) : IO Unit :=
  parseNodeLine h 0 *> return

/--
The DDDMP format makes a distiction between variables and support variables. For each bdd,
the support variables are the variables actually occuring in the (internal representation of) the
bdd (listed in `header.ids`). When representing the nodes in the DDDMP file, the support varibles
are used, where each of the support variables is identified by its position in `header.ids`.
-/
def String.Slice.toVar? (header : Header) (s : String.Slice) :
    Except ParserError (Fin header.numVars) := do
  let some i := s.toFin? header.numSuppVars
    | throw <| .invalidVariable header.numSuppVars s.copy
  return header.ids[i]

def toNode? (header : Header) (expectedId : ℕ) (id var high low : String.Slice) :
    Except ParserError (Node header.numVars (2 * (header.numNodes - 1))) := do
  if id != toString expectedId then throw <| .invalidNodeLine expectedId
  let var ← var.toVar? header
  let high ← parseDddmpPointer high header.numNodes
  let low ← parseDddmpPointer low header.numNodes
  return Node.mk var low.toPointer high.toPointer

/--
Read the node with the given id. Each node is expected to be on a separate line in the following
format `<id> <var-extrainfo> <var-index> <index-high> <index-low>`,
where `<var-extrainfo>` is optional.

Currently `.varinfo` is ignored.
-/
def parseNode (h : IO.FS.Handle) (header : Header) (id : ℕ) :
    IO (Node header.numVars (2 * (header.numNodes - 1))) := do
  let line ← h.getLine
  let words := (splitWords line).toList
  match words with
  | [id', _, var, high, low]
  | [id', var, high, low] =>
    match toNode? header id id' var high low with
    | .ok node => return node
    | .error e => throwParserError e
  | _ => throwParserError (.invalidNodeLine id)

def Pointer.compl {m} : Pointer (2 * m) → Pointer (2 * m)
  | terminal b => terminal (not b)
  | node i =>
    if h : Even i.val then
      node ⟨i + 1, by grind only [= Nat.even_iff]⟩
    else
      node ⟨i - 1, by omega⟩

def Node.compl {n m} (N : Node n (2 * m)) : Node n (2 * m) :=
  ⟨N.var, N.low.compl, N.high.compl⟩

def parseBdd (h : IO.FS.Handle) : IO ((n m : ℕ) × Bdd n m) := do
  let header ← parseHeader h
  if header.ids ≠ header.permIds then
    throwParserError .unsupportedPermutation
  checkTopNode h
  let pos_nodes ← (Vector.range' 2 (header.numNodes - 1)).mapM (parseNode h header ·)
  checkLine h ".end"
  if h : header.rootIds.size ≠ 1 then
    throwParserError .expectedSingleRoot
  else
    let root := header.rootIds[0]
    let nodes := (pos_nodes.flatMap fun N ↦ #v[N, N.compl]).cast (by omega)
    return ⟨header.numVars, 2 * (header.numNodes - 1), Bdd.mk nodes root.toPointer⟩

/-- An incomplete test to check whether a `Bdd` is ordered. -/
def Bdd.isOrdered {n m} (B : Bdd n m) : Bool :=
  B.heap.all fun N =>  N.var.val < N.low.toVar B.heap ∧ N.var.val < N.high.toVar B.heap

lemma Bdd.Orderd_of_isOrderd {n m} {B : Bdd n m} (h1 : B.isOrdered) : B.Ordered := by
  simp only [isOrdered, Bool.decide_and, Vector.all_eq_true, Bool.and_eq_true,
    decide_eq_true_eq] at h1
  rw [ordered_iff']
  rintro p q hp ⟨⟩
  case low => simp_all [Fin.lt_def, Pointer.toVar_node]
  case high => simp_all [Fin.lt_def, Pointer.toVar_node]

public def parseBDD' (h : IO.FS.Handle) : IO BDD := do
  let ⟨n, m, B⟩ ← parseBdd h
  if h : B.isOrdered then
    let O : OBdd n m := ⟨B, B.Orderd_of_isOrderd h⟩
    let ⟨⟨s, O'⟩, h, _⟩ := Reduce.oreduce O
    return ⟨n, s, O', h⟩
  else throwParserError .notOrdered

public def parseBDD (path : System.FilePath) : IO BDD := do
  IO.FS.Handle.mk path IO.FS.Mode.read >>= parseBDD'
