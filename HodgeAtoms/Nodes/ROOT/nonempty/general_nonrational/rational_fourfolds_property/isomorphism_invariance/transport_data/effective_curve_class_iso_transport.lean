module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid_public.effectiveNumericalCurveClasses
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid_public.effectiveNumericalCurveClasses.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.effective_line_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.marked_map_point_image_cycle
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.marked_map_point_image_cycle.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group_public.curveEquivalence
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing_public.oneCyclePairing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.coefficient_ring_domains.bounded_energy_support.ample_period_bounds.curveEquivalence_apply
import HodgeAtoms.Nodes.«def».stack_layer.marked_map_groupoids
public import Mathlib.Data.Finsupp.Encodable
public import Mathlib.Data.Finsupp.Interval
public import Mathlib.Data.Finsupp.Pointwise
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.curve_cycle_decomposition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.marked_map_point_image_cycle_iso

noncomputable section

public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open AlgebraicTopology AlgebraicTopology.Singular
open scoped TensorProduct DirectSum BigOperators

namespace HodgeAtoms

open HodgeAtoms.Stack
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
  (curveEquivalence oneCycleGroup)

/-- The numerical curve-class transport along a target isomorphism sends the class of the
point-image cycle of a marked map to the class of the postcomposed map. -/
theorem effectiveCurveClass_transport
    {A B : Scheme.{0}} (fA : A ⟶ Spec (.of ℂ)) [IsProper fA] [CompactSpace A]
    (fB : B ⟶ Spec (.of ℂ)) [IsProper fB] [CompactSpace B]
    (φ : A ≅ B) (hφ : φ.hom ≫ fB = fA)
    (θ : pullback fA (𝟙 (Spec (.of ℂ))) ⟶ pullback fB (𝟙 (Spec (.of ℂ))))
    (hθ : θ ≫ pullback.snd fB (𝟙 (Spec (.of ℂ))) =
      pullback.snd fA (𝟙 (Spec (.of ℂ))))
    (hθfst : θ ≫ pullback.fst fB (𝟙 (Spec (.of ℂ))) =
      pullback.fst fA (𝟙 (Spec (.of ℂ))) ≫ φ.hom)
    (Fcurve : effectiveNumericalCurveClasses fA ≃+
      effectiveNumericalCurveClasses fB)
    (hgen : ∀ (x : A) (hx : Order.height x = 1),
      ∃ (hx' : Order.height (φ.hom.base x) = 1),
        ∀ (hmem : QuotientAddGroup.mk'
          (⨅ L : TauCeti.AlgebraicGeometry.InvertibleSheaf A,
            (oneCyclePairing fA L).ker)
          ((curveEquivalence A).symm (Finsupp.single ⟨x, hx⟩ 1)) ∈
          effectiveNumericalCurveClasses fA),
          (Fcurve ⟨_, hmem⟩).1 =
            QuotientAddGroup.mk'
              (⨅ L' : TauCeti.AlgebraicGeometry.InvertibleSheaf B,
                (oneCyclePairing fB L').ker)
              ((curveEquivalence B).symm
                (Finsupp.single ⟨φ.hom.base x, hx'⟩ 1)))
    (n : ℕ) (η : Stack.MarkedMapObject fA (𝟙 (Spec (.of ℂ))) n) :
    Fcurve ⟨QuotientAddGroup.mk'
        (⨅ L : TauCeti.AlgebraicGeometry.InvertibleSheaf A,
          (oneCyclePairing fA L).ker)
        (markedMapPointImageCycle fA η), markedMapPointImageCycle_mem_effective fA n η⟩ =
      ⟨QuotientAddGroup.mk'
        (⨅ L : TauCeti.AlgebraicGeometry.InvertibleSheaf B,
          (oneCyclePairing fB L).ker)
        (markedMapPointImageCycle fB
          (⟨⟨(PrestableMap.postcompFunctor (n := n) θ hθ).obj η.of.obj,
            η.of.property⟩⟩ : Stack.MarkedMapObject fB (𝟙 (Spec (.of ℂ))) n)),
        markedMapPointImageCycle_mem_effective fB n
          (⟨⟨(PrestableMap.postcompFunctor (n := n) θ hθ).obj η.of.obj,
            η.of.property⟩⟩ : Stack.MarkedMapObject fB (𝟙 (Spec (.of ℂ))) n)⟩ := by
  classical
  let ηB : Stack.MarkedMapObject fB (𝟙 (Spec (.of ℂ))) n :=
    ⟨⟨(PrestableMap.postcompFunctor (n := n) θ hθ).obj η.of.obj,
      η.of.property⟩⟩
  change Fcurve ⟨QuotientAddGroup.mk'
        (⨅ L : TauCeti.AlgebraicGeometry.InvertibleSheaf A,
          (oneCyclePairing fA L).ker)
        (markedMapPointImageCycle fA η), markedMapPointImageCycle_mem_effective fA n η⟩ =
      ⟨QuotientAddGroup.mk'
        (⨅ L : TauCeti.AlgebraicGeometry.InvertibleSheaf B,
          (oneCyclePairing fB L).ker)
        (markedMapPointImageCycle fB ηB),
        markedMapPointImageCycle_mem_effective fB n ηB⟩
  let KA := ⨅ L : TauCeti.AlgebraicGeometry.InvertibleSheaf A,
    (oneCyclePairing fA L).ker
  let KB := ⨅ L : TauCeti.AlgebraicGeometry.InvertibleSheaf B,
    (oneCyclePairing fB L).ker
  let zA : oneCycleGroup A := markedMapPointImageCycle fA η
  let zB : oneCycleGroup B := markedMapPointImageCycle fB ηB
  let genA : {x : A // Order.height x = 1} →
      effectiveNumericalCurveClasses fA := fun x =>
    ⟨QuotientAddGroup.mk' KA ((curveEquivalence A).symm (Finsupp.single x 1)),
      by
        have h := curveCycle_mem_effectiveNumericalCurveClasses (k := ℂ) fA x.1 x.2
        simpa only [QuotientAddGroup.mk'_apply, KA] using h⟩
  let genB : {x : B // Order.height x = 1} →
      effectiveNumericalCurveClasses fB := fun x =>
    ⟨QuotientAddGroup.mk' KB ((curveEquivalence B).symm (Finsupp.single x 1)),
      by
        have h := curveCycle_mem_effectiveNumericalCurveClasses (k := ℂ) fB x.1 x.2
        simpa only [QuotientAddGroup.mk'_apply, KB] using h⟩
  let aA : effectiveNumericalCurveClasses fA :=
    ⟨QuotientAddGroup.mk' KA zA, by
      simpa only [KA, zA] using markedMapPointImageCycle_mem_effective fA n η⟩
  let aB : effectiveNumericalCurveClasses fB :=
    ⟨QuotientAddGroup.mk' KB zB, by
      simpa only [KB, zB, ηB] using markedMapPointImageCycle_mem_effective fB n ηB⟩
  have hA_sum : aA = ∑ x ∈ (curveEquivalence A zA).support,
      (zA.1 x.1).toNat • genA x := by
    apply Subtype.ext
    have h := curveCycle_mk_decomp fA zA (markedMapPointImageCycle_nonneg fA n η)
    change QuotientAddGroup.mk' KA zA = (∑ x ∈ (curveEquivalence A zA).support,
      (zA.1 x.1).toNat • genA x).1
    rw [h]
    simp only [AddSubmonoid.coe_finsetSum]
    refine Finset.sum_congr rfl fun x hx => ?_
    rfl
  have hB_sum : aB = ∑ y ∈ (curveEquivalence B zB).support,
      (zB.1 y.1).toNat • genB y := by
    apply Subtype.ext
    have h := curveCycle_mk_decomp fB zB (markedMapPointImageCycle_nonneg fB n ηB)
    change QuotientAddGroup.mk' KB zB = (∑ y ∈ (curveEquivalence B zB).support,
      (zB.1 y.1).toNat • genB y).1
    rw [h]
    simp only [AddSubmonoid.coe_finsetSum]
    refine Finset.sum_congr rfl fun y hy => ?_
    rfl
  have hmapA : Fcurve aA = ∑ x ∈ (curveEquivalence A zA).support,
      (zA.1 x.1).toNat • Fcurve (genA x) := by
    rw [hA_sum]
    change Fcurve.toAddMonoidHom (∑ x ∈ (curveEquivalence A zA).support,
        (zA.1 x.1).toNat • genA x) =
      ∑ x ∈ (curveEquivalence A zA).support,
        (zA.1 x.1).toNat • Fcurve.toAddMonoidHom (genA x)
    rw [map_sum (Fcurve.toAddMonoidHom)]
    refine Finset.sum_congr rfl fun x hx => ?_
    change Fcurve.toAddMonoidHom ((zA.1 x.1).toNat • genA x) =
      (zA.1 x.1).toNat • Fcurve.toAddMonoidHom (genA x)
    exact map_nsmul Fcurve.toAddMonoidHom (zA.1 x.1).toNat (genA x)
  let ptEq : {x : A // Order.height x = 1} ≃
      {y : B // Order.height y = 1} :=
    { toFun := fun x => ⟨φ.hom.base x.1, by
        rw [height_eq_of_schemeIso φ x.1]; exact x.2⟩
      invFun := fun y => ⟨φ.inv.base y.1, by
        have h := height_eq_of_schemeIso φ (φ.inv.base y.1)
        have hcomp : φ.hom.base (φ.inv.base y.1) = y.1 := by
          change (φ.inv ≫ φ.hom).base y.1 = y.1
          rw [φ.inv_hom_id]; rfl
        rw [hcomp] at h
        exact h.symm.trans y.2⟩
      left_inv := fun x => Subtype.ext (by
        change φ.inv.base (φ.hom.base x.1) = x.1
        change (φ.hom ≫ φ.inv).base x.1 = x.1
        rw [φ.hom_inv_id]; rfl)
      right_inv := fun y => Subtype.ext (by
        change φ.hom.base (φ.inv.base y.1) = y.1
        change (φ.inv ≫ φ.hom).base y.1 = y.1
        rw [φ.inv_hom_id]; rfl) }
  have hcoeff_pt : ∀ x : {x : A // Order.height x = 1},
      zB.1 (ptEq x).1 = zA.1 x.1 := by
    intro x
    have hc := markedMapPointImageCycle_postcomp_iso fA fB φ hφ θ hθ hθfst n η
      (ptEq x).1
    have hinv : φ.inv.base (ptEq x).1 = x.1 := by
      change φ.inv.base (φ.hom.base x.1) = x.1
      change (φ.hom ≫ φ.inv).base x.1 = x.1
      rw [φ.hom_inv_id]; rfl
    rw [hc, hinv]
  have hFgen : ∀ x : {x : A // Order.height x = 1},
      Fcurve (genA x) = genB (ptEq x) := by
    intro x
    obtain ⟨hx'', hxeq⟩ := hgen x.1 x.2
    apply Subtype.ext
    have h1 := hxeq (genA x).2
    change (Fcurve (genA x)).1 = (genB (ptEq x)).1
    rw [h1]
    change QuotientAddGroup.mk'
        (⨅ L' : TauCeti.AlgebraicGeometry.InvertibleSheaf B,
          (oneCyclePairing fB L').ker)
        ((curveEquivalence B).symm
          (Finsupp.single ⟨φ.hom.base x.1, hx''⟩ 1)) =
      (genB (ptEq x)).1
    dsimp only [genB, KB]
    have hsub : (⟨φ.hom.base x.1, hx''⟩ :
          {y : B // Order.height y = 1}) = ptEq x := Subtype.ext rfl
    rw [← hsub]
  have hmem_mem : ∀ x : {x : A // Order.height x = 1},
      (x ∈ (curveEquivalence A zA).support ↔
        ptEq x ∈ (curveEquivalence B zB).support) := by
    intro x
    rw [Finsupp.mem_support_iff, Finsupp.mem_support_iff]
    rw [HodgeAtoms.curveEquivalence_apply (Y := A) zA x,
      HodgeAtoms.curveEquivalence_apply (Y := B) zB (ptEq x)]
    rw [hcoeff_pt x]
  change Fcurve aA = aB
  calc
    Fcurve aA = ∑ x ∈ (curveEquivalence A zA).support,
        (zA.1 x.1).toNat • Fcurve (genA x) := hmapA
    _ = ∑ x ∈ (curveEquivalence A zA).support,
        (zA.1 x.1).toNat • genB (ptEq x) := by
          refine Finset.sum_congr rfl fun x hx => ?_
          rw [hFgen x]
    _ = ∑ y ∈ (curveEquivalence B zB).support,
        (zB.1 y.1).toNat • genB y := by
          refine Finset.sum_equiv ptEq ?_ ?_
          · intro x
            exact hmem_mem x
          · intro x hx
            rw [hcoeff_pt x]
    _ = aB := hB_sum.symm

end HodgeAtoms
