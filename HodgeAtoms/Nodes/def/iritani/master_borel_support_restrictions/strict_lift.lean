module

public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Scheme.BlowUp.Glue.Global
public import Hironaka.Scheme.BlowUp.AffineAlgebra
import Hironaka.Scheme.BlowUp.InvertibleSheaf
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

public noncomputable section
open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry
namespace HodgeAtoms

/-- Let W be a blowup of B in C, and j a lift of a closed immersion i
on which C pulls back to an invertible ideal. Suppose s belongs to the centre
ideal on an affine open U, and its pullback generates the pulled-back ideal
there and is a non-zero-divisor. Then an affine chart above U contains the lift
over U. Its sections identify with the affine blowup algebra compatibly with
the base and the kernels of restriction to the lift. -/
theorem blowUp_fractionLift
    {B Y W : Scheme.{0}} (C : B.IdealSheafData) (π : W ⟶ B)
    (e : W ⟶ C.blowUp) [IsIso e] (he : e ≫ C.blowUpπ = π)
    (i : Y ⟶ B) [IsClosedImmersion i] (hi : (C.comap i).IsInvertible)
    (j : Y ⟶ W) (hj : j ≫ π = i) (U : B.affineOpens) (s : Γ(B, U.1))
    (hs : s ∈ C.ideal U) (hn : i.app U.1 s ∈ nonZeroDivisors _)
    (hm : Ideal.map (i.app U.1).hom (C.ideal U) = Ideal.span {i.app U.1 s}) :
    let R := affineBlowUpAlgebra (C.ideal U) s
    let φ := affineBlowUpAlgebra.lift (i.app U.1).hom hs hn hm
    ∃ (V : W.affineOpens) (hv : V.1 ≤ π ⁻¹ᵁ U.1) (E : R ≃+* Γ(W, V.1)),
      i ⁻¹ᵁ U.1 ≤ j ⁻¹ᵁ V.1 ∧
      (∀ a, E (algebraMap Γ(B, U.1) R a) = π.appLE U.1 V.1 hv a) ∧
      RingHom.ker (j.app V.1).hom = Ideal.map E (RingHom.ker φ) := by
  intro R φ
  let a : Γ(B, U.1) ⟶ CommRingCat.of R := CommRingCat.ofHom (algebraMap Γ(B, U.1) R)
  let F : CommRingCat.of R ⟶ Γ(Y, i ⁻¹ᵁ U.1) := CommRingCat.ofHom φ
  let c : Spec (CommRingCat.of R) ⟶ W :=
    Scheme.IdealSheafData.blowUp.chart C U ⟨s, hs⟩ ≫ inv e
  have : IsOpenImmersion c := by dsimp only [c]; infer_instance
  have hU : IsAffineOpen U.1 := U.2
  have hD : IsAffineOpen (i ⁻¹ᵁ U.1) := hU.preimage i
  have hc : c ≫ π = Spec.map a ≫ hU.fromSpec := by
    rw [← he]
    dsimp only [c]
    rw [Category.assoc, IsIso.inv_hom_id_assoc]
    exact Scheme.IdealSheafData.blowUp.chart_π C U ⟨s, hs⟩
  have ha : a ≫ F = i.app U.1 := by
    apply CommRingCat.hom_ext
    exact affineBlowUpAlgebra.lift_comp_algebraMap (i.app U.1).hom hs hn hm
  -- The lift over the affine preimage factors through the selected chart.
  have hfac : Spec.map F ≫ c = hD.fromSpec ≫ j := by
    have hreg : (C.comap (hD.fromSpec ≫ i)).IsInvertible := by
      rw [Scheme.IdealSheafData.comap_comp]
      exact hi.comap_of_isOpenImmersion _
    apply (cancel_mono e).mp
    apply Scheme.IdealSheafData.blowUp.hom_ext C _ hreg
    · rw [Category.assoc, he, Category.assoc, hc, ← Spec.map_comp_assoc, ha,
        ← Scheme.Hom.appLE_eq_app, IsAffineOpen.SpecMap_appLE_fromSpec]
    · rw [Category.assoc, he, Category.assoc, hj]
  let V : W.affineOpens := ⟨c.opensRange, isAffineOpen_opensRange c⟩
  have hv : V.1 ≤ π ⁻¹ᵁ U.1 := by
    intro w hw
    obtain ⟨x, rfl⟩ := Scheme.Hom.mem_opensRange.mp hw
    change (c ≫ π) x ∈ U.1
    rw [hc, Scheme.Hom.comp_apply]
    exact (show hU.fromSpec (Spec.map a x) ∈ (U.1 : Set B) by
      rw [← hU.range_fromSpec]; exact Set.mem_range_self _)
  have hpre : i ⁻¹ᵁ U.1 ≤ j ⁻¹ᵁ V.1 := by
    intro y hy
    obtain ⟨x, rfl⟩ := (show y ∈ Set.range hD.fromSpec by rw [hD.range_fromSpec]; exact hy)
    change (hD.fromSpec ≫ j) x ∈ c.opensRange
    rw [← hfac, Scheme.Hom.comp_apply]
    exact Scheme.Hom.mem_opensRange.mpr (Set.mem_range_self _)
  have hEq : i ⁻¹ᵁ U.1 = j ⁻¹ᵁ V.1 := by
    refine le_antisymm hpre ?_
    rw [← hj, Scheme.Hom.comp_preimage]
    exact fun y hy => hv hy
  -- Compare the two affine presentations of the same open by full faithfulness.
  have hV : IsAffineOpen V.1 := V.2
  have hr : Set.range hV.fromSpec = Set.range c := hV.range_fromSpec
  let t := IsOpenImmersion.isoOfRangeEq hV.fromSpec c hr
  let E : CommRingCat.of R ≅ Γ(W, V.1) :=
    ⟨Spec.preimage t.hom, Spec.preimage t.inv,
      by rw [← Spec.preimage_comp, Iso.inv_hom_id, Spec.preimage_id],
      by rw [← Spec.preimage_comp, Iso.hom_inv_id, Spec.preimage_id]⟩
  have hE : Spec.map E.hom ≫ c = hV.fromSpec := by
    change Spec.map (Spec.preimage t.hom) ≫ c = _
    rw [Spec.map_preimage]
    exact IsOpenImmersion.isoOfRangeEq_hom_fac _ _ hr
  have hbase : a ≫ E.hom = π.appLE U.1 V.1 hv := by
    apply Spec.map_injective
    apply (cancel_mono hU.fromSpec).mp
    rw [Spec.map_comp, Category.assoc, ← hc, ← Category.assoc, hE,
      IsAffineOpen.SpecMap_appLE_fromSpec]
  have hjE : E.hom ≫ j.appLE V.1 (i ⁻¹ᵁ U.1) hpre = F := by
    apply Spec.map_injective
    apply (cancel_mono c).mp
    rw [Spec.map_comp, Category.assoc, hE, IsAffineOpen.SpecMap_appLE_fromSpec, hfac]
  refine ⟨V, hv, E.commRingCatIsoToRingEquiv, hpre,
    fun x => ConcreteCategory.congr_hom hbase x, ?_⟩
  have hk : RingHom.ker (j.app V.1).hom =
      RingHom.ker (j.appLE V.1 (i ⁻¹ᵁ U.1) hpre).hom := by
    have aux : ∀ (D : Y.Opens) (h : D = j ⁻¹ᵁ V.1), RingHom.ker (j.app V.1).hom =
        RingHom.ker (j.appLE V.1 D h.le).hom := by
      rintro _ rfl
      rw [Scheme.Hom.appLE_eq_app]
    exact aux _ hEq
  rw [hk]
  let L := E.commRingCatIsoToRingEquiv
  ext b
  obtain ⟨x, rfl⟩ := L.surjective b
  have hx : j.appLE V.1 (i ⁻¹ᵁ U.1) hpre (L x) = φ x :=
    ConcreteCategory.congr_hom hjE x
  rw [RingHom.mem_ker, hx]
  constructor
  · exact fun h => Ideal.mem_map_of_mem L (RingHom.mem_ker.mpr h)
  · intro h
    obtain ⟨y, hy, hyx⟩ := (Ideal.mem_map_iff_of_surjective L L.surjective).mp h
    rw [← L.injective hyx]
    exact RingHom.mem_ker.mp hy

end HodgeAtoms
