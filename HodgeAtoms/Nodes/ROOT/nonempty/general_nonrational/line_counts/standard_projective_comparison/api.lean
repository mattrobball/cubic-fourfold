module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.standard_projective_comparison
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.standard_projective_comparison
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Projective

public section

open AlgebraicGeometry CategoryTheory Limits MvPolynomial

namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The inverse comparison takes the standard structure map to the projection over ℂ. -/
theorem standardProjectiveComparison_inv_toBase (n : ℕ) :
    (standardProjectiveComparison n).inv ≫ (standardProjectiveO1 n).1.hom =
      ProjectiveSpace.toBase (Fin (n + 1)) (Spec (CommRingCat.of ℂ)) := by
  apply (cancel_epi (standardProjectiveComparison n).hom).mp
  rw [Iso.hom_inv_id_assoc]
  have h : (standardProjectiveComparison n).hom ≫
      ProjectiveSpace.toBase (Fin (n + 1)) (Spec (CommRingCat.of ℂ)) =
      Proj.projToSpec (Fin (n + 1)) ℂ :=
    IsPullback.isoPullback_hom_fst _
  rw [h]
  change Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ) = _
  rw [Proj.toSpecCoeff_def]
  rfl

/-- The comparison to the integral model is `Proj` of the coefficient map `ℤ → ℂ`. -/
theorem standardProjectiveComparison_hom_snd (n : ℕ) :
    (standardProjectiveComparison n).hom ≫
      Limits.pullback.snd (Limits.terminal.from (Spec (CommRingCat.of ℂ)))
        (Limits.terminal.from
          (Proj (AlgebraicGeometry.ComplexProjectiveSpace.UniversalGrading n))) =
      @Proj.projMap (Fin (n + 1)) (ULift.{0, 0} ℤ) _ ℂ _
        (((Int.castRingHom ℂ).comp ULift.ringEquiv.toRingHom).toAlgebra) :=
  IsPullback.isoPullback_hom_snd _

end HodgeAtoms
