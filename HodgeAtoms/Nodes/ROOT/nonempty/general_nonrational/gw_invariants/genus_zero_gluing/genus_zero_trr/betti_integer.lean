module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.betti_class
import StacksFrontier.AlgebraicGeometry.WeilCohomology.Concrete.CycleClassWeilThree
import StacksFrontier.AlgebraicGeometry.WeilCohomology.Concrete.ProjectiveLineFibreBasis

public noncomputable section

open CategoryTheory AlgebraicGeometry Stacks.WeilCohomology
open scoped DirectSum TensorProduct

namespace HodgeAtoms

open BettiWeil Chow.StacksHomotopyBridge

set_option backward.isDefEq.respectTransparency false

/-- Total pairing formula including dimensions outside the Chow support. -/
@[blueprint "HodgeAtoms.trrBetti_class_int"]
theorem trrBetti_class_int (X : (SmoothProjectiveScheme ℂ).FullSubcategory)
    [AlgebraicGeometry.IsIntegral X.obj.left] [IsLocallyNoetherian X.obj.left]
    [IsProjective X.obj.hom] [LocallyOfFiniteType (X.obj.left ↘ Spec (.of ℂ))]
    (m : ℕ) [SmoothOfRelativeDimension m X.obj.hom] [Smooth X.obj.hom] (c k : ℤ)
    (h : c + k = m)
    (x : Stacks.Chow.chowGroup (Stacks.Chow.fieldChowSituation ℂ) X.obj.hom k)
    (A : bettiWeil.toWeilData.H X) :
    let ξ := trrBetti_class X c (chowGroupToCodimension X.obj.hom k c x)
    totalMixedKroneckerPairing ℚ (bettiSpace X) A
        (projectiveCycleClassTotal X.obj k (1 ⊗ₜ[ℤ] (tauCeti_chowEquiv X.obj.hom k).symm x)) =
      ((bettiSpace X).singularKronecker (R := ModuleCat.of ℚ ℚ)
        (M := ModuleCat.of ℚ ℚ) ℚ (2 * m)
        ((show ⨁ i, bettiNatPiece X i from ξ * A) (2 * m))).hom (rationalFundamentalClass m X.obj) := by
  by_cases hx : x = 0
  · subst x
    simp
  have hk : 0 ≤ k := by
    by_contra! hn
    exact hx ((subsingleton_chowGroup_fieldChowSituation_of_neg ℂ X.obj.hom hn).elim _ _)
  have hc : 0 ≤ c := by
    by_contra! hn
    apply hx
    apply Stacks.Chow.chowGroupToCodimension_injective_of_relativeDimension X.obj.hom
      (Stacks.AlgebraicGeometry.SmoothOfRelativeDimension.relativeDimension m X.obj.hom)
      (show k = (m : ℤ) - c by omega)
    exact (Stacks.Chow.subsingleton_codimensionChowGroup_of_neg ℂ X.obj.hom hn).elim _ _
  obtain ⟨i, rfl⟩ := Int.eq_ofNat_of_zero_le hc
  obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le hk
  simpa only [AddEquiv.apply_symm_apply] using! trrBetti_class_apply X m i j (by omega)
    ((tauCeti_chowEquiv X.obj.hom j).symm x) A

end HodgeAtoms
