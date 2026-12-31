module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Rank counting for modules over a nontrivial commutative ring

A module with a finite basis indexed by `I` that is linearly equivalent to a free module
of rank `d` over a nontrivial commutative ring has `I` in bijection with `Fin d`.
-/

public section

universe u v w

namespace HodgeAtoms.Stack

/-- If a module over a nontrivial commutative ring has a finite basis indexed by `I`
and is linearly equivalent to families `Fin d → A`, then `I` is equivalent to `Fin d`. -/
theorem nonempty_equiv_fin_of_basis_linearEquiv
    {A : Type u} [CommRing A] [Nontrivial A]
    {I : Type v} [Fintype I] {d : ℕ}
    {F M : Type w} [AddCommGroup F] [Module A F] [AddCommGroup M] [Module A M]
    (b : Module.Basis I A F) (e : F ≃ₗ[A] M)
    (eM : M ≃ₗ[A] (ULift.{u} (Fin d) → A)) :
    Nonempty (I ≃ Fin d) := by
  have h1 : Module.finrank A F = Fintype.card I := Module.finrank_eq_card_basis b
  have h2 : Module.finrank A F = Module.finrank A M := LinearEquiv.finrank_eq e
  have h3 : Module.finrank A M = Module.finrank A (ULift.{u} (Fin d) → A) :=
    LinearEquiv.finrank_eq eM
  have h4 : Module.finrank A (ULift.{u} (Fin d) → A) =
      Fintype.card (ULift.{u} (Fin d)) :=
    Module.finrank_fintype_fun_eq_card A (η := ULift.{u} (Fin d))
  have h5 : Fintype.card (ULift.{u} (Fin d)) = d := by
    rw [Fintype.card_ulift, Fintype.card_fin]
  exact ⟨Fintype.equivFinOfCardEq (h1.symm.trans (h2.trans (h3.trans (h4.trans h5))))⟩

end HodgeAtoms.Stack
