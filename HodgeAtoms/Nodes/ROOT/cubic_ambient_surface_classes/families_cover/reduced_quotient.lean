module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.cubic_ambient_surface_classes.families_cover.quotient_immersion

import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Integral

public section

open AlgebraicGeometry CategoryTheory MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeAtoms

/-- The projective graded quotient by the vanishing ideal presents a reduced closed
subscheme, with its original closed immersion. -/
@[blueprint "projective_reduced_closed_subscheme_quotient"]
theorem projectiveReducedClosedSubschemeQuotient {R σ : Type} [CommRing R]
    {Z : Scheme.{0}} [IsReduced Z]
    (j : Z ⟶ Proj (homogeneousSubmodule σ R)) [IsClosedImmersion j] :
    let I := ProjectiveSpectrum.vanishingIdeal (Set.range j)
    ∃ e : Proj I.quotientGrading ≅ Z,
      e.hom ≫ j = projectiveHomogeneousQuotientImmersion I := by
  dsimp only
  let I := ProjectiveSpectrum.vanishingIdeal (Set.range j)
  let q := projectiveHomogeneousQuotientImmersion I
  have : IsClosedImmersion q := projectiveHomogeneousQuotientImmersion_isClosedImmersion I
  have hRange : Set.range q = Set.range j := by
    dsimp only [q, I]
    rw [range_projectiveHomogeneousQuotientImmersion,
      ProjectiveSpectrum.zeroLocus_vanishingIdeal_eq_closure]
    exact j.isClosedEmbedding.isClosed_range.closure_eq
  have : IsReduced (Proj I.quotientGrading) := by
    have hRadical : I.toIdeal.IsRadical := by
      dsimp only [I, ProjectiveSpectrum.vanishingIdeal]
      simp only [HomogeneousIdeal.toIdeal_iInf]
      refine Ideal.isRadical_iInf _ fun x ↦ ?_
      exact Ideal.isRadical_iInf _ fun _ ↦ x.isPrime.isRadical
    have : _root_.IsReduced (MvPolynomial σ R ⧸ I.toIdeal) :=
      (Ideal.isRadical_iff_quotient_reduced _).mp hRadical
    infer_instance
  have hKer : j.ker = q.ker := by
    have hSupport : j.ker.support = q.ker.support :=
      SetLike.coe_injective (by rw [j.support_ker, q.support_ker, hRange])
    have hq : Set.range q ⊆ j.ker.support := by
      rw [hSupport]
      exact q.range_subset_ker_support
    have hj : Set.range j ⊆ q.ker.support := by
      rw [← hSupport]
      exact j.range_subset_ker_support
    exact le_antisymm
      (j.ker.le_radical.trans (by
        rw [← Scheme.IdealSheafData.vanishingIdeal_support]
        exact Scheme.IdealSheafData.vanishingIdeal_le_ker_of_range_subset q hq))
      (q.ker.le_radical.trans (by
        rw [← Scheme.IdealSheafData.vanishingIdeal_support]
        exact Scheme.IdealSheafData.vanishingIdeal_le_ker_of_range_subset j hj))
  have := IsClosedImmersion.isIso_lift j q hKer
  exact ⟨asIso (IsClosedImmersion.lift j q hKer.le),
    IsClosedImmersion.lift_fac j q hKer.le⟩

end HodgeAtoms
