module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.IsTensorProduct

public section

noncomputable section

open TensorProduct

namespace HodgeAtoms.Stack

/-- Base change across a pushout square of commutative rings: if `B = S ⊗[R] A` and `N` is the
base change of the `A`-module `M` to `B` along `φ`, then `N` is the base change of `M`, viewed
over `R`, to `S`, by an `S`-linear isomorphism sending `1 ⊗ x` to `φ x`. -/
@[blueprint "def.stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_slice_presented_sections_cartesian_base_change_pushout_base_change"]
theorem pushout_isBaseChange_cancel (R S A B : Type*) [CommRing R] [CommRing S] [CommRing A]
    [CommRing B] [Algebra R S] [Algebra R A] [Algebra R B] [Algebra A B] [Algebra S B]
    (h₁ : IsScalarTower R A B) (h₂ : IsScalarTower R S B) (h₃ : Algebra.IsPushout R S A B)
    {M N : Type*} [AddCommGroup M] [Module R M] [Module A M] (h₄ : IsScalarTower R A M)
    [AddCommGroup N] [Module A N] [Module B N] [Module S N] (h₅ : IsScalarTower A B N)
    (h₆ : IsScalarTower S B N) (φ : M →ₗ[A] N) (hφ : IsBaseChange B φ) :
    ∃ σ : S ⊗[R] M ≃ₗ[S] N, ∀ x, σ ((1 : S) ⊗ₜ[R] x) = φ x := by
  refine ⟨(Algebra.IsPushout.cancelBaseChange R S A B M).symm.trans
    (hφ.equiv.restrictScalars S), fun x => ?_⟩
  simp [IsBaseChange.equiv_tmul]

end HodgeAtoms.Stack
