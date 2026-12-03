/-
kexport.lean -- kernel-declaration exporter for kcompare (Smith, Kiln; TRIAGE).

Run inside a built lake project, under that project's own toolchain:
  lake env lean --run kexport.lean --out FILE --import MOD [--import MOD ...] --root NAME [--root NAME ...]
                                   [--shadow DIR] [--no-proof-refs]

What it does, and nothing else:
* Imports the named modules (all olean parts at OLeanLevel.private, passed explicitly and printed as H import_level; no extensions run).
* Starts from each --root constant and walks KERNEL declarations, never source text and never pp:
  - every constant appearing in a type;
  - every constant in a definition's or opaque's value (instance and implicit arguments are ordinary
    application arguments in a kernel Expr, so they are walked like any other argument);
  - for an inductive: its `all` block, its constructors and its recursor `<I>.rec`;
  - for a constructor: its inductive; for a recursor: its `all` block, each rule's constructor and rhs;
  - the structure named in every `Expr.proj`.
  A theorem's VALUE is never walked (proof-irrelevant); constants it mentions that the walk never
  reaches are printed once each as `Q` lines (proof-only), not compared.
* Writes a node table: every distinct level and expression once, children before parents, so the
  driver (kcompare.py) can take a Merkle sha256 of each constant. Binder NAMES are erased (the kernel
  binds by de Bruijn index; a hygienic name carries a module path and a macro counter, so alpha-
  equivalent constants would read as differing: Architect AMENDMENT 11e) and mdata is dropped. Binder
  INFO (d default, i implicit, s strict implicit, I inst implicit), universe levels (each
  constant's universe params renamed #0, #1, .. by position: Sage #81609 item 2; real names on U
  lines), the level-param count, literals (strings as UTF-8 hex) and every constant name are written. The dedup map is keyed by
  `Expr.equal`, which distinguishes binder names and info, so the output never depends on which of two
  terms was met first; `Expr.hash` is only that map's bucket key, never an identity or an output.

Line format (tab separated):
  H key value                      header, printed from inside Lean
  L id z | s l | m l l | i l l | p name | MVAR
  E id b k | S l | c name l,l,.. | a f x | l bi ty body | P bi ty body | t nondep ty val body | n nat | x hex
       | j struct idx e | FVAR | MVAR
  K kind name lps ty val extra     kind in defn thm opaque axiom quot induct ctor rec; val is - if none;
                                   lps is #<count>: universe params are renamed #0,#1,.. by position
  U name p1,p2,..                  the constant's real universe-param names (not hashed)
  R recname ctor nfields rhs       one per recursor rule, in order
  X name                           reached but not in the environment
  Q name                           proof-only
  W walked n                       count of K lines, also recomputed by the driver
-/
import Lean
open Lean

namespace KExport

/-- Dedup key: `Expr.equal` distinguishes binder names and binder info (`==` on Expr is `Expr.eqv`,
which does not). -/
structure EKey where
  e : Expr

instance : BEq EKey := ⟨fun a b => a.e.equal b.e⟩
instance : Hashable EKey := ⟨fun a => a.e.hash⟩

def biStr : BinderInfo → String
  | .default => "d" | .implicit => "i" | .strictImplicit => "s" | .instImplicit => "I"

structure St where
  eids  : Std.HashMap EKey Nat := {}
  lids  : Std.HashMap Level Nat := {}
  next  : Nat := 0
  seen  : Std.HashSet Name := {}
  queue : Array Name := #[]
  proof : Std.HashSet Name := {}
  walked : Nat := 0

abbrev M := ReaderT IO.FS.Handle (StateT St IO)

def esc (s : String) : String :=
  s.map fun c => if c == '\t' || c == '\n' || c == '\r' then '?' else c

def nm (n : Name) : String := esc (n.toString (escape := false))

def hexDigit (n : Nat) : Char :=
  if n < 10 then Char.ofNat (48 + n) else Char.ofNat (87 + n)

def hexStr (s : String) : String :=
  s.toUTF8.foldl (fun acc b => (acc.push (hexDigit (b.toNat / 16))).push (hexDigit (b.toNat % 16))) ""

def emit (s : String) : M Unit := do (← read).putStrLn s

def fresh : M Nat := modifyGet fun st => (st.next, { st with next := st.next + 1 })

def want (n : Name) : M Unit := do
  let st ← get
  unless st.seen.contains n do
    set { st with seen := st.seen.insert n, queue := st.queue.push n }

partial def lvl (l : Level) : M Nat := do
  if let some i := (← get).lids[l]? then return i
  let body : String ← match l with
    | .zero => pure "z"
    | .succ a => do pure s!"s\t{← lvl a}"
    | .max a b => do pure s!"m\t{← lvl a}\t{← lvl b}"
    | .imax a b => do pure s!"i\t{← lvl a}\t{← lvl b}"
    | .param p => pure s!"p\t{nm p}"
    | .mvar _ => pure "MVAR"
  let i ← fresh
  emit s!"L\t{i}\t{body}"
  modify fun st => { st with lids := st.lids.insert l i }
  return i

partial def ser (e : Expr) : M Nat := do
  if let .mdata _ b := e then return (← ser b)
  if let some i := (← get).eids[EKey.mk e]? then return i
  let body : String ← match e with
    | .bvar k => pure s!"b\t{k}"
    | .fvar _ => pure "FVAR"
    | .mvar _ => pure "MVAR"
    | .sort l => do pure s!"S\t{← lvl l}"
    | .const c ls => do
        want c
        let ids ← ls.mapM lvl
        pure s!"c\t{nm c}\t{",".intercalate (ids.map toString)}"
    | .app f a => do pure s!"a\t{← ser f}\t{← ser a}"
    | .lam _ t b bi => do pure s!"l\t{biStr bi}\t{← ser t}\t{← ser b}"
    | .forallE _ t b bi => do pure s!"P\t{biStr bi}\t{← ser t}\t{← ser b}"
    | .letE _ t v b nd => do pure s!"t\t{if nd then "1" else "0"}\t{← ser t}\t{← ser v}\t{← ser b}"
    | .lit (.natVal n) => pure s!"n\t{n}"
    | .lit (.strVal s) => pure s!"x\t{hexStr s}"
    | .mdata _ _ => pure "MDATA"
    | .proj s i b => do
        want s
        pure s!"j\t{nm s}\t{i}\t{← ser b}"
  let i ← fresh
  emit s!"E\t{i}\t{body}"
  modify fun st => { st with eids := st.eids.insert (EKey.mk e) i }
  return i

/-- Constants mentioned in a proof term (one level: the term itself, not the proofs of what it names). -/
partial def refsGo (e : Expr) : StateM (Std.HashSet Expr × Std.HashSet Name) Unit := do
  if (← get).1.contains e then return
  modify fun (v, s) => (v.insert e, s)
  match e with
  | .const c _ => modify fun (v, s) => (v, s.insert c)
  | .proj s _ b => do modify (fun (v, ns) => (v, ns.insert s)); refsGo b
  | .app f a => do refsGo f; refsGo a
  | .lam _ t b _ => do refsGo t; refsGo b
  | .forallE _ t b _ => do refsGo t; refsGo b
  | .letE _ t v b _ => do refsGo t; refsGo v; refsGo b
  | .mdata _ b => refsGo b
  | _ => pure ()

def names (ns : List Name) : String := ",".intercalate (ns.map nm)

def bstr (b : Bool) : String := if b then "1" else "0"

def doConst (env : Environment) (proofRefs : Bool) (n : Name) : M Unit := do
  let some ci := env.find? n | emit s!"X\t{nm n}"
  modify fun st => { st with walked := st.walked + 1 }
  -- Universe parameters by POSITION (Sage #81609 item 2): the kernel instantiates them by index in
  -- levelParams, so u -> v throughout is alpha-equivalent. Each constant's params are renamed #0, #1, ...
  -- before serializing; the hashed field is their count; the real names go on a U line, never hashed.
  let cps := ci.levelParams
  let canon : List Level := (List.range cps.length).map fun i => Level.param (Name.mkSimple s!"#{i}")
  let cz : Expr → Expr := fun e => e.instantiateLevelParams cps canon
  emit s!"U\t{nm n}\t{names cps}"
  let lps := s!"#{cps.length}"
  let ty ← ser (cz ci.type)
  let k := s!"{nm n}\t{lps}\t{ty}"
  match ci with
  | .defnInfo v => do
      let val ← ser (cz v.value)
      let sf := match v.safety with
        | .unsafe => "unsafe" | .safe => "safe" | .partial => "partial"
      emit s!"K\tdefn\t{k}\t{val}\t{sf}"
  | .thmInfo v => do
      emit s!"K\tthm\t{k}\t-\t-"
      if proofRefs then
        let ((), (_, rs)) := (refsGo v.value).run ({}, {})
        modify fun st => { st with proof := rs.fold (fun acc r => acc.insert r) st.proof }
  | .opaqueInfo v => do
      let val ← ser (cz v.value)
      emit s!"K\topaque\t{k}\t{val}\t{bstr v.isUnsafe}"
  | .axiomInfo v => emit s!"K\taxiom\t{k}\t-\t{bstr v.isUnsafe}"
  | .quotInfo v => do
      let qk := match v.kind with
        | .type => "type" | .ctor => "ctor" | .lift => "lift" | .ind => "ind"
      emit s!"K\tquot\t{k}\t-\t{qk}"
  | .inductInfo v => do
      for c in v.all do want c
      for c in v.ctors do want c
      let r := Name.str n "rec"
      if env.contains r then want r
      emit s!"K\tinduct\t{k}\t-\tp={v.numParams};i={v.numIndices};all={names v.all};ctors={names v.ctors};rec={bstr v.isRec};unsafe={bstr v.isUnsafe};refl={bstr v.isReflexive}"
  | .ctorInfo v => do
      want v.induct
      emit s!"K\tctor\t{k}\t-\tinduct={nm v.induct};cidx={v.cidx};p={v.numParams};f={v.numFields};unsafe={bstr v.isUnsafe}"
  | .recInfo v => do
      for c in v.all do want c
      emit s!"K\trec\t{k}\t-\tall={names v.all};p={v.numParams};i={v.numIndices};mot={v.numMotives};min={v.numMinors};k={bstr v.k};unsafe={bstr v.isUnsafe}"
      for r in v.rules do
        want r.ctor
        let rhs ← ser (cz r.rhs)
        emit s!"R\t{nm n}\t{nm r.ctor}\t{r.nfields}\t{rhs}"

partial def drain (env : Environment) (proofRefs : Bool) : M Unit := do
  let st ← get
  if st.queue.isEmpty then return
  set { st with queue := #[] }
  for n in st.queue do doConst env proofRefs n
  drain env proofRefs

end KExport

open KExport in
def main (args : List String) : IO UInt32 := do
  let mut imports : Array Name := #[]
  let mut roots : Array Name := #[]
  let mut out : Option String := none
  let mut shadow : List System.FilePath := []
  let mut proofRefs := true
  let mut rest := args
  while !rest.isEmpty do
    match rest with
    | "--import" :: m :: t => imports := imports.push m.toName; rest := t
    | "--root" :: r :: t => roots := roots.push r.toName; rest := t
    | "--out" :: o :: t => out := some o; rest := t
    | "--shadow" :: d :: t => shadow := shadow ++ [System.FilePath.mk d]; rest := t
    | "--no-proof-refs" :: t => proofRefs := false; rest := t
    | a :: _ => IO.eprintln s!"kexport: unknown or incomplete argument {a}"; return 2
    | [] => rest := []
  let some outPath := out | IO.eprintln "kexport: --out FILE is required"; return 2
  if imports.isEmpty || roots.isEmpty then
    IO.eprintln "kexport: at least one --import and one --root are required"; return 2
  -- The search path: any --shadow dirs FIRST, then LEAN_PATH (set by `lake env`), then the sysroot.
  initSearchPath (← findSysroot) shadow
  let h ← IO.FS.Handle.mk outPath .write
  let hdr (k v : String) := h.putStrLn s!"H\t{k}\t{esc v}"
  hdr "format" "kexport-1"
  hdr "lean_githash" Lean.githash
  hdr "lean_version" Lean.versionString
  for p in (← searchPathRef.get) do hdr "search_path" p.toString
  for m in imports do
    hdr "import" s!"{m} {(← findOLean m).toString}"
  -- Every package's checked-out commit, read from inside this process (not from the manifest's claim).
  let manifest : System.FilePath := "lake-manifest.json"
  if ← manifest.pathExists then
    let txt ← IO.FS.readFile manifest
    hdr "lake_manifest_sha_input_bytes" (toString txt.utf8ByteSize)
    match Json.parse txt with
    | .ok j =>
      if let .ok pkgs := j.getObjValAs? (Array Json) "packages" then
        for p in pkgs do
          let nm := (p.getObjValAs? String "name").toOption.getD "?"
          let rev := (p.getObjValAs? String "rev").toOption.getD "?"
          let dir : System.FilePath := (".lake" : System.FilePath) / "packages" / nm
          let head ← try
              let o ← IO.Process.output { cmd := "git", args := #["-C", dir.toString, "rev-parse", "HEAD"] }
              pure (if o.exitCode == 0 then o.stdout.trimAscii.toString else s!"git-exit-{o.exitCode}")
            catch _ => pure "git-unavailable"
          hdr "package" s!"{nm} manifest_rev={rev} checked_out={head}"
    | .error e => hdr "lake_manifest_error" e
  else hdr "lake_manifest" "absent"
  -- Passed explicitly and printed from the value passed (Sage #81609 item 1): private loads every body.
  let lvl := OLeanLevel.private
  hdr "import_level" s!"{repr lvl}"
  let env ← importModules (imports.map fun m => { module := m }) {} (level := lvl)
  for r in roots do
    hdr "root" r.toString
    match env.find? r with
    | none => hdr "root_missing" r.toString
    | some ci =>
      let ty := ci.type
      let head := match ty.getAppFn with
        | .const c _ => c.toString
        | _ => "(not a constant)"
      -- The cheap-route test: is the root's type syntactically one constant with no arguments?
      let isConst := match ty with
        | .const _ _ => true
        | _ => false
      hdr "root_kind" (match ci with
        | .thmInfo _ => "thm" | .defnInfo _ => "defn" | .axiomInfo _ => "axiom" | .opaqueInfo _ => "opaque"
        | .inductInfo _ => "induct" | .ctorInfo _ => "ctor" | .recInfo _ => "rec" | .quotInfo _ => "quot")
      hdr "root_type_head" head
      hdr "root_type_is_bare_const" (if isConst then "1" else "0")
      if let some m := env.getModuleIdxFor? r then
        hdr "root_module" (env.header.moduleNames[m.toNat]!).toString
  let ((), st) ← (do
      for r in roots do want r
      drain env proofRefs : M Unit).run h |>.run {}
  let mut q := 0
  for r in st.proof.toList do
    unless st.seen.contains r do
      h.putStrLn s!"Q\t{nm r}"; q := q + 1
  h.putStrLn s!"W\twalked\t{st.walked}"
  h.putStrLn s!"W\tnodes\t{st.next}"
  h.putStrLn s!"W\tproof_only\t{q}"
  h.flush
  IO.println s!"kexport: walked {st.walked} constants, {st.next} nodes, {q} proof-only, out {outPath}"
  return 0
