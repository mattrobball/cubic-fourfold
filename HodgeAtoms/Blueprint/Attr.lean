module
public import Lean
public section
open Lean

/-- Persistent node identity; statement and citation live in the ledger (ruling 153). -/
structure BlueprintTag where
  node : String
  deriving Inhabited, Repr

syntax (name := blueprint) "blueprint" str : attr

initialize blueprintAttr : ParametricAttribute BlueprintTag ← registerParametricAttribute {
  name := `blueprint
  descr := "Blueprint node id (ruling 153)"
  getParam := fun _ stx => do
    let node := stx[1].isStrLit?.getD ""
    if node.isEmpty then
      throwError "blueprint node id must be nonempty"
    return ⟨node⟩
}
