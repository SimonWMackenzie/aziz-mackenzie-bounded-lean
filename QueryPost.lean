import Target
import Lean
import Lean.Util.FoldConsts

/-! Complete and partial allocation programs share their queries and branches.
A continuation lemma such as correctness of one SubCore call only transports
the continuation's terminal condition. To share that proof, the command below
replaces the complete-allocation condition in its type and proof term and in
the query lemmas it calls. Lean checks each new proof against the new type.
A proof that uses completeness specifically will fail this check. -/
namespace AzizMackenzie.QueryPost
open Target MeasureTheory

abbrev Terminal := (n : ℕ) → Allocation n → Prop

def finishWith (Q : Terminal) {n : ℕ} (_ : Fin n → Measure ℝ) (a : Allocation n) := Q n a

def Accepts (Q : Terminal) {n : ℕ} (v : Profile n) : {k : ℕ} → Program n k → Prop
  | _, .done a => Q n a
  | _, .eval i a b next => a ≤ b ∧ Accepts Q v (next (value (v.μ i) a b))
  | _, .cut i a t next => (∃ x, Answers (v.μ i) a t x) ∧ ∀ x, Answers (v.μ i) a t x → Accepts Q v (next x)

theorem runs {Q : Terminal} {n k} {v : Profile n} {x : Program n k} {q r} (path : Runs v x q r)
    (h : Accepts Q v x) : q ≤ k ∧ Q n r := by
  induction path with
  | done => exact ⟨Nat.zero_le _,h⟩
  | eval leg tail ih =>
    obtain ⟨le,good⟩ := ih h.2
    exact ⟨Nat.succ_le_succ le,good⟩
  | cut leg tail ih =>
    obtain ⟨le,good⟩ := ih (h.2 _ leg)
    exact ⟨Nat.succ_le_succ le,good⟩

theorem exists_run {Q : Terminal} {n k} {v : Profile n} {x : Program n k}
    (h : Accepts Q v x) : ∃ q r, Runs v x q r := by
  induction x with
  | done a => exact ⟨_,_,.done a⟩
  | eval i a b f ih =>
    obtain ⟨q,r,t⟩ := ih _ h.2
    exact ⟨_,_,.eval h.1 t⟩
  | cut i a t f ih =>
    obtain ⟨x,ans⟩ := h.1
    obtain ⟨q,r,t⟩ := ih x (h.2 x ans)
    exact ⟨_,_,.cut ans t⟩

open Lean Lean.Meta Lean.Elab

private def allowed (env : Environment) (n : Name) (modules : List Name) (allProject : Bool) : Bool := Id.run do
  let some i := env.getModuleIdxFor? n | return false
  let source := env.header.moduleNames[i.toNat]!
  if source == `Target then return n != ``Target.Verified && (``Target.Verified).isPrefixOf n
  if modules.contains source then return true
  if allProject && source.getPrefix.isAnonymous && !([`Init,`Lean,`Std,`Mathlib].contains source) then return true
  return [`CompileTrim,`SuffixCut,`RecordTree,`RecordQuery,`ContestQuery,`SubCoreProgram,`SubCoreSemantics,
    `ConnectedCuts,`ConnectedSurvey,`ConnectedOffer,`ConnectedRound,`ConnectedDriver].contains source

private def lifted (n : Name) := `AzizMackenzie.QueryPost.Rules ++ n

private def copyExpr (Q : Expr) (e : Expr) (copies : NameMap Name) : Expr :=
  e.replace fun
    | .const n levels => (copies.find? n).map (fun m => mkApp (.const m levels) Q)
    | _ => none

/-- Only query interpreters and their continuation lemmas can be lifted.
Definitions with independent types and values, and lemmas whose statements
do not use the terminal condition, are shared unchanged. -/
private partial def copyRule (Q : Expr) (n : Name) (modules : List Name) (allProject : Bool)
    (seen : IO.Ref NameSet) (copies : IO.Ref (NameMap Name)) :
    MetaM Unit := do
  let env ← getEnv
  if (← seen.get).contains n then return
  seen.modify (·.insert n)
  unless allowed env n modules allProject do return
  let info ← getConstInfo n
  let dest := lifted n
  if env.contains dest then
    copies.modify (·.insert n dest)
    return
  for d in info.type.getUsedConstants do copyRule Q d modules allProject seen copies
  let newType := copyExpr Q info.type (← copies.get)
  if info.isTheorem && newType == info.type then return
  let some oldVal := info.value? (allowOpaque:=true) | return
  for d in oldVal.getUsedConstants do copyRule Q d modules allProject seen copies
  let newVal := copyExpr Q oldVal (← copies.get)
  if newVal == oldVal && newType == info.type then return
  let typ ← mkForallFVars #[Q] newType
  let val ← mkLambdaFVars #[Q] newVal
  match info with
  | .thmInfo x => addDecl (.thmDecl {x with name := dest,type := typ,value := val})
  | .defnInfo x => addDecl (.defnDecl {x with name := dest,type := typ,value := val})
  | _ => throwError "unexpected query declaration {n}"
  copies.modify (·.insert n dest)

private def replay (id : TSyntax `ident) (modules : List Name) (allProject : Bool) : Command.CommandElabM Unit :=
  Command.liftTermElabM do
    let n ← realizeGlobalConstNoOverloadWithInfo id
    withLocalDeclD `Q (mkConst ``Terminal) fun Q => do
      let seen ← IO.mkRef ({} : NameSet)
      let copies ← IO.mkRef (({} : NameMap Name).insert ``Target.Verified ``Accepts |>.insert ``Target.IsAllocation ``finishWith)
      copyRule Q n modules allProject seen copies
      unless (← getEnv).contains (lifted n) do throwError "rule {n} did not contain a terminal judgment"

elab "generalize_query_rule " id:ident : command => replay id [] false

elab "generalize_query_rule " id:ident " including " mods:ident,+ : command =>
  replay id (mods.getElems.toList.map TSyntax.getId) false

elab "generalize_query_rule " id:ident " across_project" : command => replay id [] true

end AzizMackenzie.QueryPost

