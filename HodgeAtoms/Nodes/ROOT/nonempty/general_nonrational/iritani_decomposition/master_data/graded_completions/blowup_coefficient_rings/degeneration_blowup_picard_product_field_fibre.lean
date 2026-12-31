module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveLine.Basic
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Degree.EulerCharacteristic
import TauCeti.AlgebraicGeometry.Curves.Degree.Power

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms.BlowupCoefficientRings

set_option quotPrecheck false

/-- Over any field, the class of the dual of the ideal sheaf of a rational-point
effective Cartier divisor on the projective line generates the Picard group: every
invertible sheaf class is an integer power of it. This is the field-fibre step of
`degeneration_blowup_picard_product_step`. -/
@[blueprint "degeneration_blowup_picard_product_field_fibre"]
theorem degenerationBlowupPicardProductFieldFibre
    {F : Type} [Field F]
    (D : (projectiveLine F).IdealSheafData)
    [IsIso (D.subschemeι ≫ (projectiveLine F ↘ Spec (CommRingCat.of F)))]
    (hD : D.IsEffectiveCartier)
    (N : InvertibleSheaf (projectiveLine F)) :
    ∃ a : ℤ, LineBundleClass.mk N =
      (LineBundleClass.mk hD.toInvertibleSheaf.dual) ^ a := by
  have : FiniteDimensional F
      (Scheme.Modules.Cohomology (InvertibleSheaf.trivial (projectiveLine F)).obj 0) := by
    have h := projectiveLine.finrank_cohomology_zero_trivial F
    exact FiniteDimensional.of_finrank_pos (by rw [h]; norm_num)
  have : FiniteDimensional F
      (Scheme.Modules.Cohomology (InvertibleSheaf.trivial (projectiveLine F)).obj 1) := by
    have : Subsingleton
        (Scheme.Modules.Cohomology (InvertibleSheaf.trivial (projectiveLine F)).obj 1) := by
      simpa using projectiveLine.subsingleton_cohomology_succ_trivial F 0
    infer_instance
  have heuler : LineBundleClass.eulerDegree F
      (LineBundleClass.mk hD.toInvertibleSheaf.dual) = 1 := by
    rw [← LineBundleClass.inv_mk]
    exact Scheme.IdealSheafData.IsEffectiveCartier.eulerDegree_inv_mk_toInvertibleSheaf_eq_one_of_isIso
      F D hD
  refine ⟨LineBundleClass.eulerDegree F (LineBundleClass.mk N), ?_⟩
  apply Additive.ofMul.injective
  apply (projectiveLine.picardDegreeEquiv F).injective
  have heuler' : InvertibleSheaf.eulerDegree F hD.toInvertibleSheaf.dual = 1 := by
    rw [← LineBundleClass.eulerDegree_mk]
    exact heuler
  simp [heuler']

end HodgeAtoms.BlowupCoefficientRings
