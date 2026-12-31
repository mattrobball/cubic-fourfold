module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.BigOperators.Finprod

public section

namespace HodgeAtoms

/-- A finite sum of an `if P i then f i else 0` family over an arbitrary index type vanishes when
the predicate `P` is false for every index. -/
theorem finsum_ite_eq_zero_of_forall_not {ι M : Type*} [AddCommMonoid M]
    (P : ι → Prop) [DecidablePred P] (f : ι → M) (hP : ∀ i, ¬ P i) :
    (∑ᶠ i : ι, if P i then f i else 0) = 0 := by
  have hfun : (fun i : ι => if P i then f i else 0) = fun _ => 0 :=
    funext fun i => ite_eq_right (hP i)
  rw [hfun, finsum_zero]

end HodgeAtoms
