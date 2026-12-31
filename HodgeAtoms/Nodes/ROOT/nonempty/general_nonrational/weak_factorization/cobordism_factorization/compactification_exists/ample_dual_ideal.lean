module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Noetherian
public import Hironaka.Scheme.BlowUp.UniversalProperty
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Invertible
public import TauCeti.AlgebraicGeometry.LineBundle.RelativelyAmple
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactification_exists.blowup_bridge
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactification_exists.relatively_ample_comp
import StacksFrontier.AlgebraicGeometry.Cohomology.Coherent.IdealPowerAnnihilation
import TauCeti.AlgebraicGeometry.Blowup.Ample
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Pullback
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Subtraction
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.TensorProduct
import TauCeti.AlgebraicGeometry.IdealSheaf.Comap
import TauCeti.AlgebraicGeometry.IdealSheaf.Power
import TauCeti.AlgebraicGeometry.IdealSheaf.Sequence

/-!
# A relatively ample sheaf on a blow-up, given by one ideal
-/

public section

universe u

open AlgebraicGeometry CategoryTheory
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms

/-- The inverse image of the centre of a blow-up is an effective Cartier divisor, and its ideal is
relatively ample for the blow-up. -/
theorem exists_isRelativelyAmple_comap_of_isBlowUp {P V : Scheme.{u}} [IsLocallyNoetherian P]
    {I : P.IdealSheafData} {ρ : V ⟶ P} (hρ : IsBlowUp I ρ) :
    ∃ hE : (I.comap ρ).IsEffectiveCartier,
      (LineBundleClass.mk hE.toInvertibleSheaf).IsRelativelyAmple ρ := by
  obtain ⟨e, he⟩ := exists_iso_blowup_of_isBlowUp hρ
  have hE := (isEffectiveCartier_iff_isInvertible _).mpr hρ.admissible
  have h0 := I.isEffectiveCartier_comap_blowupToBase
  have hc : (I.comap I.blowupToBase).comap e.hom = I.comap ρ := by
    rw [← Scheme.IdealSheafData.comap_comp, he]
  have h1 : ((I.comap I.blowupToBase).comap e.hom).IsEffectiveCartier := hc ▸ hE
  have ha := (I.isRelativelyAmple_comap_blowupToBase).pullback e.hom
  rw [he, h0.pullback_mk_toInvertibleSheaf h1,
    LineBundleClass.mk_toInvertibleSheaf_congr h1 hE hc] at ha
  exact ⟨hE, ha⟩

/-- An effective Cartier divisor pulls back to an effective Cartier divisor on every blow-up. -/
theorem isEffectiveCartier_comap_of_isBlowUp {P V : Scheme.{u}} {I K : P.IdealSheafData}
    {ρ : V ⟶ P} (hρ : IsBlowUp I ρ) (hK : K.IsEffectiveCartier) :
    (K.comap ρ).IsEffectiveCartier := by
  obtain ⟨e, he⟩ := exists_iso_blowup_of_isBlowUp hρ
  rw [← he, Scheme.IdealSheafData.comap_comp]
  exact (hK.comap_blowupToBase I).comap e.hom

/-- Let `ρ : V ⟶ P` be the blow-up of an ideal `I` on a noetherian scheme and `r : P ⟶ Y` a
morphism to a quasi-compact scheme. Suppose the dual of the ideal of an effective Cartier divisor
`K` on `P` is relatively ample for `r`, and that `I` is trivial off the support of `K`. Then there
is an effective Cartier divisor on `V`, supported over the support of `K`, whose dual ideal is
relatively ample for the composite `V ⟶ Y`. -/
theorem exists_isEffectiveCartier_inv_isRelativelyAmple {P V Y : Scheme.{u}}
    [IsLocallyNoetherian P] [CompactSpace P] [CompactSpace Y] {I K : P.IdealSheafData} {ρ : V ⟶ P}
    (r : P ⟶ Y) (hρ : IsBlowUp I ρ) (hK : K.IsEffectiveCartier)
    (hKr : ((LineBundleClass.mk hK.toInvertibleSheaf)⁻¹).IsRelativelyAmple r)
    (hIK : I.support ≤ K.support) :
    ∃ (D : V.IdealSheafData) (hD : D.IsEffectiveCartier),
      (D.support : Set V) ⊆ ρ ⁻¹' (K.support : Set P) ∧
        ((LineBundleClass.mk hD.toInvertibleSheaf)⁻¹).IsRelativelyAmple (ρ ≫ r) := by
  obtain ⟨hE, hEa⟩ := exists_isRelativelyAmple_comap_of_isBlowUp hρ
  have hKρ := isEffectiveCartier_comap_of_isBlowUp hρ hK
  -- a power of `K` lies in `I`
  have hrad : K ≤ I.radical := by
    rw [← Scheme.IdealSheafData.vanishingIdeal_support]
    exact Scheme.IdealSheafData.le_support_iff_le_vanishingIdeal.mp hIK
  obtain ⟨n₀, hn₀⟩ :=
    Stacks.AlgebraicGeometry.Scheme.IdealSheafData.exists_pow_le_of_le_radical hrad
  obtain ⟨n, hna, hn₀n, hn⟩ := ((eventually_isRelativelyAmple_comp hEa hKr).and
    ((Filter.eventually_ge_atTop n₀).and (Filter.eventually_gt_atTop 0))).exists
  have hle : K.comap ρ ^ n ≤ I.comap ρ := by
    rw [← Scheme.IdealSheafData.comap_pow]
    exact Scheme.IdealSheafData.comap_mono ρ
      ((Scheme.IdealSheafData.pow_le_pow_right K hn₀n).trans hn₀)
  have hKn := TauCeti.isEffectiveCartier_pow hKρ n
  obtain ⟨D, hD, hDE⟩ := (hKn.le_iff_exists_eq_mul hE.locallyPrincipal).mp hle
  refine ⟨D, hD, ?_, ?_⟩
  · have hs : D.support ≤ (K.comap ρ).support := by
      rw [← Scheme.IdealSheafData.support_pow (K.comap ρ) n hn.ne', hDE,
        Scheme.IdealSheafData.support_mul]
      exact le_sup_left
    rw [Scheme.IdealSheafData.support_comap] at hs
    exact hs
  · have hmk : LineBundleClass.mk hD.toInvertibleSheaf * LineBundleClass.mk hE.toInvertibleSheaf =
        LineBundleClass.pullback ρ (LineBundleClass.mk hK.toInvertibleSheaf) ^ n := by
      rw [← LineBundleClass.mk_toInvertibleSheaf_mul hD hE, hK.pullback_mk_toInvertibleSheaf hKρ,
        ← LineBundleClass.mk_toInvertibleSheaf_pow hKρ n]
      exact LineBundleClass.mk_toInvertibleSheaf_congr _ _ hDE.symm
    have he : (LineBundleClass.mk hD.toInvertibleSheaf)⁻¹ =
        LineBundleClass.mk hE.toInvertibleSheaf *
          LineBundleClass.pullback ρ (LineBundleClass.mk hK.toInvertibleSheaf)⁻¹ ^ n := by
      rw [LineBundleClass.pullback_inv, inv_pow, ← hmk, mul_inv_rev, mul_inv_cancel_left]
    rw [he]
    exact hna

end HodgeAtoms
