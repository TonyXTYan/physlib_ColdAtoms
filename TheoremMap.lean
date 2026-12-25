/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lean

/-!
Writes which declaration of a library uses which, read from the compiled library.

    lake env lean --run TheoremMap.lean REPO_DIR OUT_PREFIX

makes `OUT_PREFIX-nodes.tsv`, `OUT_PREFIX-edges.tsv` and `OUT_PREFIX-fork.tsv`. Run it through
`make_theorem_map.py`, which does all four libraries, checks the result and counts it.

The nodes are chosen by the filter of `scripts/AgentDocs.lean`, so they are those of
`docs/declarations.tsv`. README.md beside this file says how the edges are made.
-/

open Lean Meta System

/-- The Lean libraries whose names may stand at the end of an edge, besides the library itself. -/
def ownRoots : List Name :=
  [`PhyslibQuantumOptics, `PhyslibQuantumMechanics, `PhysLibRelativity, `PhyslibColdAtoms]
def forkRoots : List Name := [`Physlib, `PhyslibAlpha, `QuantumInfo]

/-! ### The same choice of declarations as scripts/AgentDocs.lean -/

def libraryName (dir : FilePath) : IO Name := do
  let lines := (← IO.FS.lines (dir / "lakefile.toml")).toList
  let rec go : List String → Option String
    | [] => none
    | l :: ls => if l.trimAscii.toString == "[[lean_lib]]" then
        ls.findSome? fun l => match l.splitOn "\"" with
          | [k, v, _] => if k.startsWith "name" then some v else none
          | _ => none
      else go ls
  match go lines with
  | some n => return n.toName
  | none => throw <| IO.userError "no [[lean_lib]] with a name in lakefile.toml"

def slashes (m : Name) : String := "/".intercalate (m.components.map (·.toString (escape := false)))

def wanted (env : Environment) (c : ConstantInfo) : MetaM Bool := do
  let n := c.name
  if n.isInternalDetail || isPrivateName n then return false
  if (declRangeExt.find? env n).isNone then return false
  if isAuxRecursor env n || isNoConfusion env n || (← isMatcher n) then return false
  if env.isProjectionFn n then return false
  match c with
  | .ctorInfo _ | .recInfo _ | .quotInfo _ => return false
  | _ => return true

def kindOf (env : Environment) (c : ConstantInfo) : MetaM String := do
  if ← isInstance c.name then return "instance"
  match c with
  | .thmInfo _ => return "theorem"
  | .axiomInfo _ => return "axiom"
  | .opaqueInfo _ => return "opaque"
  | .inductInfo _ =>
    if isClass env c.name then return "class"
    return if isStructure env c.name then "structure" else "inductive"
  | .defnInfo d => return if d.hints.isAbbrev then "abbrev" else "def"
  | _ => return "constant"

/-- The declarations of module `idx` that are shown to a reader, in the order of the source. -/
def shownIn (src : System.SearchPath) (idx : Nat) : MetaM (Array (Name × String)) := do
  let env ← getEnv
  let m := env.header.moduleNames[idx]!
  let some file ← SearchPath.findModuleWithExt src "lean" m | throwError "no source for {m}"
  let lines ← IO.FS.lines file
  let mut out := #[]
  for n in env.header.moduleData[idx]!.constNames do
    let some c := env.find? n | continue
    unless ← wanted env c do continue
    let some r := declRangeExt.find? env n | continue
    -- instances made by `deriving` have no text of their own
    unless c matches .thmInfo _ do
      if (lines[r.range.pos.line - 1]?.getD "").trimAscii.startsWith "deriving" then continue
    out := out.push (r.range.pos.line, n, ← kindOf env c)
  out := out.qsort fun a b => a.1 < b.1 || (a.1 == b.1 && a.2.1.toString < b.2.1.toString)
  return out.map fun x => x.2

/-! ### Edges -/

inductive Where | proof | definition | statement
  deriving BEq, Hashable, Inhabited

def Where.toString : Where → String
  | .proof => "proof" | .definition => "definition" | .statement => "statement"

def Where.rank : Where → Nat
  | .proof => 0 | .definition => 1 | .statement => 2

/-- Constants of an expression, and the structures of its primitive projections. -/
partial def constsOf (e : Expr) : Array Name := Id.run do
  let mut out := e.getUsedConstants
  let (_, st) := (go e).run ({}, {})
  for n in st.2.toList do unless out.contains n do out := out.push n
  return out
where
  go (e : Expr) : StateM (Std.HashSet Expr × NameSet) Unit := do
    match e with
    | .bvar _ | .fvar _ | .mvar _ | .sort _ | .const .. | .lit _ => return
    | _ =>
    if (← get).1.contains e then return
    modify fun (s, p) => (s.insert e, p)
    match e with
    | .app f a => go f; go a
    | .lam _ t b _ | .forallE _ t b _ => go t; go b
    | .letE _ t v b _ => go t; go v; go b
    | .mdata _ b => go b
    | .proj s _ b => modify (fun (x, p) => (x, p.insert s)); go b
    | _ => return

structure Ctx where
  env : Environment
  /-- `true` for modules of the four libraries and of the fork -/
  ours : Std.HashSet Nat
  shown : NameSet

/-- What a constant stands for: itself or another constant to count instead, nothing (declared
elsewhere), or a hidden helper to look into. -/
inductive Target | count (n : Name) | drop | look (n : Name)
  deriving Inhabited

/-- Suffixes of what Lean makes for a definition when it is first needed: its equations, congruence and
induction principles. Such a helper counts as the definition. -/
def isPartOfDef (s : String) : Bool :=
  let numbered (p : String) := s.startsWith p && (s.drop p.length).toString.all Char.isDigit
  numbered "eq_" || numbered "hcongr_" ||
    ["eq_def", "eq_unfold", "congr_simp", "induct", "induct_unfolding", "mutual_induct", "fun_cases",
      "fun_cases_unfolding", "partial_correctness", "fixpoint_induct"].contains s

partial def resolve (ctx : Ctx) (n : Name) : Target := Id.run do
  let env := ctx.env
  if ctx.shown.contains n then return .count n
  let some i := env.getModuleIdxFor? n | return .drop
  -- a constructor, a recursor or a projection counts as its type
  match env.find? n with
  | some (.ctorInfo c) => return resolve ctx c.induct
  | some (.recInfo r) => return resolve ctx r.getMajorInduct
  | some _ => pure ()
  | none => return .drop
  if let some s := env.getProjectionStructureName? n then return resolve ctx s
  let isType (p : Name) := env.find? p matches some (.inductInfo _)
  if let .str p s := n then
    -- made with a type, like `casesOn`, `noConfusion` and `mk.injEq`
    unless (Name.mkSimple s).isInternalDetail || (declRangeExt.find? env n).isSome && !isAuxRecursor env n do
      if isType p then return resolve ctx p
      if let some (.ctorInfo c) := env.find? p then return resolve ctx c.induct
    if isPartOfDef s && env.contains p then return resolve ctx p
  unless ctx.ours.contains i.toNat do return .drop
  return .look n

/-- The parts of a constant that can hold uses, each with where a use in it is counted. -/
def partsOf (env : Environment) (n : Name) : Array (Expr × Where) := Id.run do
  let some c := env.find? n | return #[]
  let mut out := #[(c.type, .statement)]
  match c with
  | .inductInfo d =>
    for k in d.ctors do
      if let some k := env.find? k then out := out.push (k.type, .definition)
    if isStructure env n then
      for f in getStructureFields env n do
        if let some k := (getDefaultFnForField? env n f).bind env.find? then
          if let some v := k.value? then out := out.push (v, .definition)
  | .thmInfo d => out := out.push (d.value, .proof)
  | .defnInfo d => out := out.push (d.value, .definition)
  | .opaqueInfo d => out := out.push (d.value, .definition)
  | _ => pure ()
  return out

/-- Uses inside a hidden helper, each with `true` when it is behind a proof. A helper that `simp` made
from a lemma counts as that lemma, not as everything its statement mentions. -/
def insideHidden (env : Environment) (n : Name) : Array Name := Id.run do
  let all := (partsOf env n).flatMap fun (e, _) => constsOf e
  if let .str _ s := n then
    if s.startsWith "_simp" then
      if let some v := (env.find? n).bind (·.value? (allowOpaque := true)) then
        let thms := (constsOf v).filter fun k => env.find? k matches some (.thmInfo _)
        let thms := thms.filter fun k =>
          ![``of_eq_true, ``eq_true, ``eq_false, ``eq_false', ``propext].contains k
        unless thms.isEmpty do return thms
  return all

abbrev Uses := Std.HashMap Name Where

structure Walk where
  seen : Std.HashSet (Name × Where) := {}
  uses : Uses := {}
  /-- `_proof_` lemmas of other shown declarations, with their owner -/
  borrowed : Array (Name × Name) := #[]

/-- The shown declaration that a `_proof_` lemma was made for. -/
def ownerOfProof? (ctx : Ctx) (h : Name) : Option Name :=
  match h with
  | .str p s => if s.startsWith "_proof" && ctx.shown.contains p then some p else none
  | _ => none

partial def follow (ctx : Ctx) (me n : Name) (w : Where) (borrowed := false) : StateM Walk Unit := do
  match resolve ctx n with
  | .drop => return
  | .count k =>
    modify fun s => { s with uses := s.uses.alter k fun
      | some w' => some (if w'.rank < w.rank then w else w')
      | none => some w }
  | .look h =>
    unless borrowed do
      if let some p := ownerOfProof? ctx h then
        if p != me then
          modify fun s => { s with borrowed := s.borrowed.push (p, h) }
          return
    if (← get).seen.contains (h, w) then return
    modify fun s => { s with seen := s.seen.insert (h, w) }
    -- behind a hidden proof everything is a proof; a hidden definition is read in place
    let w := if ctx.env.find? h matches some (.thmInfo _) then .proof else w
    for k in insideHidden ctx.env h do follow ctx me k w

/-- A `_proof_` lemma of another declaration `p` gets into `n` in two ways. If `n` also uses `p`, it came
along with the body of `p` and counts as `p`, which has its own edges. Otherwise Lean reused the lemma
because it proves the same statement, and it is looked into. -/
partial def settle (ctx : Ctx) (me : Name) : StateM Walk Unit := do
  let b := (← get).borrowed
  if b.isEmpty then return
  modify fun s => { s with borrowed := #[] }
  for (p, h) in b do
    unless (← get).uses.contains p do follow ctx me h .proof (borrowed := true)
  settle ctx me

def usesOf (ctx : Ctx) (n : Name) : Uses := Id.run do
  let ((), s) := (go n).run {}
  return s.uses.erase n
where
  go (n : Name) : StateM Walk Unit := do
    for (e, w) in partsOf ctx.env n do
      for k in constsOf e do follow ctx n k w
    settle ctx n

def pageName (m : Name) : String := s!"docs/{slashes m}.md"

unsafe def main (args : List String) : IO UInt32 := do
  let [dir, out] := args | throw <| IO.userError "usage: lake env lean --run TheoremMap.lean REPO_DIR OUT_PREFIX"
  let lib ← libraryName dir
  initSearchPath (← findSysroot)
  let src ← getSrcSearchPath
  let src := FilePath.mk dir :: src
  enableInitializersExecution
  let env ← importModules #[{ module := lib }] {} (loadExts := true)
  let run {α} (x : MetaM α) : IO α := Prod.fst <$> Meta.MetaM.toIO x
    { fileName := "", fileMap := default, maxHeartbeats := 0, options := {} } { env }
  let names := env.header.moduleNames
  let mut ours : Std.HashSet Nat := {}
  let mut shown : NameSet := {}
  let mut home : NameMap (Name × String) := {}
  let mut mine : Array (Name × Array (Name × String)) := #[]
  for (m, i) in names.zipIdx do
    unless (lib :: ownRoots ++ forkRoots).any (·.isPrefixOf m) do continue
    ours := ours.insert i
    let ds ← run (shownIn src i)
    for (d, k) in ds do
      shown := shown.insert d
      home := home.insert d (m, k)
    if lib.isPrefixOf m then mine := mine.push (m, ds)
  mine := mine.qsort fun a b => a.1.toString < b.1.toString
  let ctx : Ctx := { env, ours, shown }
  let mut nodes := "name\tkind\tmodule\tpage\n"
  let mut edges := "from\tto\twhere\n"
  let mut fork : NameSet := {}
  let mut count := 0
  for (m, ds) in mine do
    for (d, k) in ds do
      nodes := nodes ++ s!"{d}\t{k}\t{m}\t{pageName m}\n"
      let us := (usesOf ctx d).toArray.map (fun (n, w) => (n.toString, w, n))
      for (s, w, n) in us.qsort (fun a b => a.1 < b.1) do
        edges := edges ++ s!"{d}\t{s}\t{w.toString}\n"
        count := count + 1
        if forkRoots.any (·.isPrefixOf ((home.find? n).get!.1)) then fork := fork.insert n
  let mut forkText := "name\tkind\tmodule\n"
  for s in (fork.toList.toArray.map fun n => (n.toString, n)).qsort (fun a b => a.1 < b.1) do
    let (m, k) := (home.find? s.2).get!
    forkText := forkText ++ s!"{s.1}\t{k}\t{m}\n"
  IO.FS.writeFile (out ++ "-nodes.tsv") nodes
  IO.FS.writeFile (out ++ "-edges.tsv") edges
  IO.FS.writeFile (out ++ "-fork.tsv") forkText
  IO.println s!"{lib}: {mine.foldl (fun n x => n + x.2.size) 0} nodes, {count} edges"
  return 0
