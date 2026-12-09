module

import Bdd.Parser

public def main (args : List String) : IO UInt32 := do
  match args with
  | [fs] =>
    try
      let B ← parseBDD fs
      IO.println B.nvars
      return 0
    catch e =>
      (← IO.getStderr).putStrLn s!"Error reading file {fs}: {e}"
      return 1
  | _ =>
    IO.println "Usage: ./BddParser <input-file>"
    return 2
