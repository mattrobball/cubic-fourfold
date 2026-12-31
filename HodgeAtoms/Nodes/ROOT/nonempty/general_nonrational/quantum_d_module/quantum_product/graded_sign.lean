module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.DirectSum.Basic

@[expose] public section

namespace HodgeAtoms

/-- Negate the summands selected by a predicate on the degrees. -/
@[blueprint "graded_sign"]
def gradedSign {W : Type*} [DecidableEq W] {F : W → Type*} [∀ w, AddCommGroup (F w)]
    (negative : W → Prop) [DecidablePred negative] : DirectSum W F →+ DirectSum W F :=
  DirectSum.map fun w => if negative w then
    negAddMonoidHom
  else AddMonoidHom.id (F w)

end HodgeAtoms
