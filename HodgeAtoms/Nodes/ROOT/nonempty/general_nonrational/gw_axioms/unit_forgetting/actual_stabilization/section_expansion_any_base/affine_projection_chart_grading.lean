module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.ProjectiveBundle.Basic
public import Hironaka.Algebra.SymmetricAlgebra.Defs
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.affine_projection_chart

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry.ProjectiveBundles
open scoped SymmetricAlgebra

namespace HodgeAtoms.Stack

universe u

/-- The affine projection chart, using the grading of the two-generator charts. -/
theorem affineProjectionChart_grading {X : Scheme.{u}} [IsAffine X]
    (E : X.Modules) [E.IsQuasicoherent] {M : Type u} [AddCommGroup M] [Module Γ(X, ⊤) M]
    (e : M ≃ₗ[Γ(X, ⊤)] Γ(E, ⊤)) :
    ∃ i : projectiveBundle X E ≅ Proj (SymmetricAlgebra.grading Γ(X, ⊤) M),
      i.hom ≫ Proj.toSpecZero (SymmetricAlgebra.grading Γ(X, ⊤) M) ≫
        Spec.map (CommRingCat.ofHom (algebraMap Γ(X, ⊤) (SymmetricAlgebra.grading Γ(X, ⊤) M 0))) =
        projectiveBundle.projection X E ≫ X.isoSpec.hom := by
  let 𝒜 := SymmetricAlgebra.grading Γ(X, ⊤) M
  let P : GradedRing 𝒜 → Prop := fun g =>
    letI : GradedRing 𝒜 := g
    ∃ i : projectiveBundle X E ≅ Proj 𝒜,
      i.hom ≫ Proj.toSpecZero 𝒜 ≫
        Spec.map (CommRingCat.ofHom (algebraMap Γ(X, ⊤) (𝒜 0))) =
        projectiveBundle.projection X E ≫ X.isoSpec.hom
  have uniq (a b : GradedRing 𝒜) : a = b := by
    exact congrArg (fun d : DirectSum.Decomposition 𝒜 =>
      ({ toGradedMonoid := a.toGradedMonoid, toDecomposition := d } : GradedRing 𝒜))
      (Subsingleton.elim a.toDecomposition b.toDecomposition)
  have h : P (TauCeti.SymmetricAlgebra.gradedAlgebra Γ(X, ⊤) M) := by
    obtain ⟨i, hi⟩ := affineProjectionChart_of_equiv E e
    rw [TauCeti.SymmetricAlgebra.projToSpec_def] at hi
    exact ⟨i, hi⟩
  exact (congrArg P (uniq (TauCeti.SymmetricAlgebra.gradedAlgebra Γ(X, ⊤) M)
    (SymmetricAlgebra.gradedAlgebra Γ(X, ⊤) M))).mp h

end HodgeAtoms.Stack
