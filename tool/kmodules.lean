/-
kmodules.lean -- which module, and which olean file, declares each named constant (Smith, Kiln; TRIAGE).

  lake env lean --run kmodules.lean --names FILE --out FILE --import MOD [--import MOD ...]

Run inside a built lake project (cwd = the project), under its own toolchain, like kexport.lean.
Imports the named modules (no extensions run), then for each line of --names (one constant name per line)
writes  name TAB module TAB olean-path  where the olean path is `findOLean module` against the same search
path importModules used (`-` when the name is not in the environment). Header lines start with H.
A separate file from kexport.lean on purpose: adding it changes no tool sha that --resume pins.
-/
import Lean
open Lean

def main (args : List String) : IO UInt32 := do
  let mut names? : Option String := none
  let mut out? : Option String := none
  let mut imports : Array Name := #[]
  let mut rest := args
  while !rest.isEmpty do
    match rest with
    | "--names" :: f :: t => names? := some f; rest := t
    | "--out" :: f :: t => out? := some f; rest := t
    | "--import" :: m :: t => imports := imports.push m.toName; rest := t
    | a :: _ => IO.eprintln s!"unknown argument {a}"; return 2
    | [] => rest := []
  let some namesF := names? | IO.eprintln "--names required"; return 2
  let some outF := out? | IO.eprintln "--out required"; return 2
  initSearchPath (← findSysroot)
  let env ← importModules (imports.map fun m => { module := m }) {} (level := .private)
  let h ← IO.FS.Handle.mk outF .write
  h.putStrLn s!"H\tlean_githash\t{Lean.githash}"
  for p in (← searchPathRef.get) do h.putStrLn s!"H\tsearch_path\t{p}"
  let mut cache : Std.HashMap Name String := {}
  -- `String.toName` misreads numeric and escaped components (`_private.M.0.x`, `«a.b»`); such names are
  -- looked up by their printed form, the form kexport writes, through a map built once on first miss.
  let mut byStr : Option (Std.HashMap String Name) := none
  for line in (← IO.FS.lines namesF) do
    let s := line.trimAscii.toString
    if s.isEmpty then continue
    let mut n := s.toName
    if !env.contains n then
      if byStr.isNone then
        byStr := some (env.constants.fold (fun (m : Std.HashMap String Name) k _ => m.insert k.toString k) {})
      if let some k := byStr.get!.get? s then n := k
    match env.getModuleIdxFor? n with
    | some i =>
      let m := env.header.moduleNames[i.toNat]!
      let path ← match cache.get? m with
        | some p => pure p
        | none => do
          let p := (← findOLean m).toString
          cache := cache.insert m p
          pure p
      h.putStrLn s!"{s}\t{m}\t{path}"
    | none =>
      h.putStrLn s!"{s}\t{if env.contains n then "(current module)" else "-"}\t-"
  return 0
