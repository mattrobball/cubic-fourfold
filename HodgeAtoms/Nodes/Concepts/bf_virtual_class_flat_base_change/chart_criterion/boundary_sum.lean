module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

public section

open CategoryTheory Opposite

namespace HodgeAtoms.Stack

/-- The translate of a signed sum of sections locally lifts along a module map. -/
def localFrameBoundary {C : Type 1} [SmallCategory C]
    {J : GrothendieckTopology C} (R : Sheaf J RingCat.{1})
    {A M : SheafOfModules.{1} R}
    (δ : A ⟶ M) (W : C) {I : Type*} [Fintype I]
    (a : I → R.obj.obj (op W)) (x : I → M.val.obj (op W)) (z : M.val.obj (op W)) : Prop :=
    ∃ S ∈ J W, ∀ ⦃U : C⦄ (r : U ⟶ W), S r →
      ∃ t : A.val.obj (op U), δ.val.app (op U) t =
        M.val.map r.op ((∑ i, (-a i) • x i) - z)

/-- Test the signed frame boundary condition on a covering sieve. -/
theorem localFrameBoundary_iff {C : Type 1} [SmallCategory C]
    {J : GrothendieckTopology C} (R : Sheaf J RingCat.{1})
    {A M : SheafOfModules.{1} R}
    (δ : A ⟶ M) (W : C) {I : Type*} [Fintype I]
    (a : I → R.obj.obj (op W)) (x : I → M.val.obj (op W)) (z : M.val.obj (op W)) :
    localFrameBoundary R δ W a x z ↔
    ∃ S ∈ J W, ∀ ⦃U : C⦄ (r : U ⟶ W), S r →
      ∃ t : A.val.obj (op U), δ.val.app (op U) t =
        M.val.map r.op ((∑ i, (-a i) • x i) - z) := Iff.rfl

/-- A change of presentation of the coefficients and vectors of a signed
finite sum does not change whether its translate is a boundary locally. -/
theorem local_boundary_sum_congr {C : Type 1} [SmallCategory C]
    {J : GrothendieckTopology C} (R : Sheaf J RingCat.{1})
    {A M : SheafOfModules.{1} R}
    (δ : A ⟶ M) (W : C) {I : Type*} [Fintype I]
    (a b : I → R.obj.obj (op W))
    (x y : I → M.val.obj (op W)) (z : M.val.obj (op W))
    (hx : ∀ i, x i = y i) (ha : ∀ i, a i = b i) :
    localFrameBoundary R δ W a x z ↔ localFrameBoundary R δ W b y z := by
  rw [funext hx, funext ha]

end HodgeAtoms.Stack
