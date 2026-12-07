# Binary Decision Diagrams in Lean 4

This repository is a fork of [eshelyaron/lean4-bdd](https://github.com/eshelyaron/lean4-bdd). It
contains an implementation and formalization of Binary Decision Diagrams (BDDs) in Lean 4.

This fork is currently ahead of `eshelyaron/lean4-bdd`, but the goal is to upstream all changes.
The `main` branch reflects the current state of this fork. It is rebased onto
`eshelyaron/lean4-bdd` whenever changes are upstreamed.

### Changes compared to upstream

- **Newer Lean version:** updated from Lean/Mathlib v4.30.0 to v4.36.0.
- **Module system:** the library uses Lean modules. Most internal definitions (such as `RawPointer`, `RawNode`, `Pointer` and `Edge`) are no longer exposed.
- **Evaluation through `GetElem`:** `BDD.denotation` is replaced by a `GetElem` instance. 
  A BDD `B` is evaluated on `I : Vector Bool n` as `B[I]`. The bound `B.nvars ≤ n` is usually proved automatically with the `bdd_nvars` simp set. The `*_denotation` lemmas are renamed to
  `getElem_*`, for example `BDD.getElem_and`.
- **Variable dependence:** a new `BDD.DependsOn` comes with a lemma for every operation (`and_dependsOn`, `restrict_dependsOn`, `bforall_dependsOn`, ...). `Nary.DependsOn` is simplified, and `Nary.IndependentOf` and `Nary.Dependency` are removed.
- **Refactored internals and proofs:** Computations are
  separated from their correctness proofs, many proofs are shortened, and unused definitions have moved to `Bdd/Unused.lean`.
- **Parser for DDDMP-format**: Added a parser for reading `.bdd` files in the DDDMP-format.

## Usage

To use this library in your project, add something like the following
to your `lakefile.toml` file:

```toml
[[require]]
name = "bdd"
git = "https://github.com/AmosNico/lean4-bdd"
# Use a version tag rather than a branch: `main` may be rebased.
rev = "v4.36.0"
```

Then import the library with `import Bdd` in your Lean file.

The main API lives in the `BDD` namespace. It defines the `BDD` type, along with functions such as `const`, `var`, `and`, `or`, `xor`, `imp`, `not`, `restrict`, `bforall`, `bexists` and `relabel`, which let you construct BDDs.

You can evaluate a BDD `B` on an input `I : Vector Bool n` with `B[I]`, where `n ≥ B.nvars`. The library also provides lemmas for reasoning about evaluating BDDs. For example, `BDD.getElem_and` characterizes evaluation of BDDs constructed using `BDD.and`, and `BDD.and_dependsOn` says which variables the evaluation depends on.

To check whether two BDDs represent the same function, use
`BDD.instDecidableSemanticEquiv`. To check whether a BDD depends on a
given input variable, use `BDD.instDecidableDependsOn`. To find
solutions, use `BDD.choice` or `BDD.find`. To count them, use
`BDD.count`.

Online documentation is available at: https://amosnico.github.io/lean4-bdd/Bdd/BDD.html
(documentation for the upstream version: https://eshelyaron.com/man/lean4-bdd/Bdd/BDD.html).

## Example Application - SAT Solver

The file `SatSolver.lean` in the repository implements a BDD-based SAT
solver.  To build it, run `lake build SatSolver`.  Then execute it:

```sh
$ .lake/build/bin/SatSolver <number-of-variables> <input-file>
```

For example:

```sh
$ .lake/build/bin/SatSolver 40 /path/to/input/file/in/DIMACS/format
SAT
```

## Inter-file dependencies

![Dependency graph](./dependencies.svg)
