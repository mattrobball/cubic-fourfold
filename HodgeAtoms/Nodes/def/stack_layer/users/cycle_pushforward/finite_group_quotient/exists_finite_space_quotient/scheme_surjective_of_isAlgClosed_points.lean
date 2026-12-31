module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

public section

open CategoryTheory Opposite Limits AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Surjectivity of a morphism of schemes can be tested on algebraically closed field-valued
points: if every morphism from the spectrum of an algebraically closed field to the target
lifts through the morphism, then the morphism is surjective. -/
@[blueprint "def.stack_layer.users.cycle_pushforward.finite_group_quotient.exists_finite_space_quotient.scheme_surjective_of_isAlgClosed_points"]
theorem surjective_of_forall_isAlgClosed_points {X Y : Scheme.{u}} (f : X ⟶ Y)
    (h : ∀ (K : Type u) [Field K] [IsAlgClosed K] (τ : Spec (.of K) ⟶ Y),
      ∃ σ : Spec (.of K) ⟶ X, σ ≫ f = τ) :
    Surjective f := by
  refine ⟨fun y ↦ ?_⟩
  obtain ⟨σ, hσ⟩ := h (AlgebraicClosure ↥(Y.residueField y))
    (Spec.map (CommRingCat.ofHom (algebraMap ↥(Y.residueField y)
      (AlgebraicClosure ↥(Y.residueField y)))) ≫ Y.fromSpecResidueField y)
  refine ⟨σ default, ?_⟩
  have hgoal : (Spec.map (CommRingCat.ofHom (algebraMap ↥(Y.residueField y)
      (AlgebraicClosure ↥(Y.residueField y)))) ≫ Y.fromSpecResidueField y)
      default = y := by
    rw [Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply]
  rw [← Scheme.Hom.comp_apply, hσ]
  exact hgoal

end HodgeAtoms.Stack
