module

import Bdd.Parser

public def main (args : List String) : IO UInt32 := do
  match args with
  | [fs] =>
    try
      match ← parseBddFile fs with
      | .ok B =>
        IO.println B.nvars
        return 0
      | .error e =>
        (← IO.getStderr).putStrLn s!"Error while parsing the file {fs}: {e}"
        return 1
    catch e =>
      (← IO.getStderr).putStrLn s!"Error while reading file {fs}: {e}"
      return 2
  | _ =>
    IO.println "Usage: ./BddParser <input-file>"
    return 3
