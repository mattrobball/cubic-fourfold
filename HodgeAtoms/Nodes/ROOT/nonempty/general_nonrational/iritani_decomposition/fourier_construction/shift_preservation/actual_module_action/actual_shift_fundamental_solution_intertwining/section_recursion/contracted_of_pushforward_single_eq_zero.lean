module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_rational_bulk_slice
import HodgeAtoms.Nodes.«def».iritani.master_effective_degree.numerical_degree
import HodgeAtoms.Nodes.def.geometry.ample_integral_curve_positive_euler_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers.projective_has_ample_invertible_sheaf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.smooth_projective_grothendieck_projective_compatibility
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.finite_curve_degree_projection.coherent_rank_twist.generic_iso
import HodgeAtoms.Nodes.«def».stack_layer.is_stable_map.proper_coherent_finite
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.contracted_stable_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.source_map_injective.quotient_projection_formula
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.actual_ample_energy_on_effective_numerical_classes.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.curve_classes.pairing_on_curve
import TauCeti.AlgebraicGeometry.Curves.Degree.Pullback
import TauCeti.AlgebraicGeometry.Curves.Degree.Ample
import TauCeti.AlgebraicGeometry.LineBundle.Ample
import TauCeti.AlgebraicGeometry.Curves.Morphism
import TauCeti.AlgebraicGeometry.Scheme.LocalDimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers.ample_pullback_closed_immersion
import Mathlib.AlgebraicGeometry.FunctionField

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open TauCeti.AlgebraicGeometry (InvertibleSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.«def».proper_numerical_curve_pushforward (properNumericalCurvePushforward)

namespace HodgeAtoms

set_option quotPrecheck false

/-- If the proper pushforward of the class of an integral curve `C` in `V` to a smooth
projective complex variety `Y` is zero, and `Y` also receives a proper map from `C`
through `V`, then that composite map is constant: otherwise it is dominant onto its
image curve, finite there, and an ample class on `Y` has positive degree on the image
curve and on its pullback by a finite dominant map, contradicting vanishing. -/
theorem eq_of_properPushforward_single_eq_zero
    (Y : SmoothProjectiveComplexVariety)
    {V : Scheme} (v : V ⟶ Spec (CommRingCat.of ℂ)) [IsProper v] [CompactSpace V]
    (f : V ⟶ Y.scheme) [IsProper f] (hbase : f ≫ Y.structureMap = v)
    (C : Scheme) [C.Over (Spec (CommRingCat.of ℂ))] [C.IsCurveOver ℂ]
    (i : C ⟶ V) [IsClosedImmersion i] (hibase : i ≫ v = (C ↘ Spec (CommRingCat.of ℂ)))
    (y : V) (hy : Order.height y = 1) (hyi : i.base (genericPoint C) = y)
    (hpush : properNumericalCurvePushforward f hbase
      (QuotientAddGroup.mk' _
        ((curveEquivalence V).symm (Finsupp.single ⟨y, hy⟩ 1))) = 0) :
    ∀ c : C, f.base (i.base c) = f.base y := by
  intro c
  set ψ := i ≫ f with hψdef
  have hψbase : ∀ z : C, ψ.base z = f.base (i.base z) :=
    fun z => Scheme.Hom.comp_apply i f z
  have hη1 : Order.height (genericPoint C) = 1 :=
    height_genericPoint_eq_one_of_topologicalKrullDim C
      (AlgebraicGeometry.Scheme.IsCurveOver.topologicalKrullDim_eq_one ℂ)
  by_cases h1 : Order.height (f.base y) = 1
  · exfalso
    set D := AlgebraicGeometry.cycleComponent Y.scheme (f.base y) with hDdef
    set ιD := AlgebraicGeometry.cycleComponentι Y.scheme (f.base y) with hιdef
    haveI : IsClosedImmersion ιD :=
      inferInstanceAs (IsClosedImmersion (AlgebraicGeometry.cycleComponentι Y.scheme (f.base y)))
    letI : D.Over (Spec (CommRingCat.of ℂ)) := ⟨ιD ≫ Y.structureMap⟩
    haveI : D.IsCurveOver ℂ :=
      { toIsIntegral := inferInstanceAs (AlgebraicGeometry.IsIntegral D)
        toIsProper := inferInstanceAs (IsProper (ιD ≫ Y.structureMap))
        topologicalKrullDim_eq_one := by
          show topologicalKrullDim (AlgebraicGeometry.cycleComponent Y.scheme (f.base y)) = 1
          rw [AlgebraicGeometry.topologicalKrullDim_cycleComponent, h1]
          norm_num }
    have hψrange : Set.range ψ.base ⊆ Set.range ιD.base := by
      rw [AlgebraicGeometry.range_cycleComponentι]
      intro z hz
      obtain ⟨z', rfl⟩ := hz
      have hc : z' ∈ closure ({genericPoint C} : Set C) := by
        rw [genericPoint_closure]
        trivial
      have h2 := image_closure_subset_closure_image ψ.continuous ⟨z', hc, rfl⟩
      simpa [hψbase, hyi] using h2
    have hker : ιD.ker ≤ ψ.ker := by
      haveI : QuasiCompact ψ := by
        rw [hψdef]
        infer_instance
      refine AlgebraicGeometry.Scheme.IdealSheafData.ofIdeals_mono fun U => ?_
      intro s hs
      rw [RingHom.mem_ker] at hs ⊢
      by_cases hηU : ψ.base (genericPoint C) ∈ (U : Y.scheme.Opens)
      · have hη : genericPoint C ∈ ψ ⁻¹ᵁ U := hηU
        have hgerm : TopCat.Presheaf.germ C.presheaf (ψ ⁻¹ᵁ U) (genericPoint C) hη
            (ψ.app U s) = 0 := by
          have hgg := AlgebraicGeometry.Scheme.Hom.germ_stalkMap_apply ψ
            (U : Y.scheme.Opens) (genericPoint C) hη s
          refine hgg.symm.trans ?_
          obtain ⟨d, hd⟩ : ∃ d, ιD.base d = ψ.base (genericPoint C) :=
            hψrange ⟨genericPoint C, rfl⟩
          have hgermw_mem2 : TopCat.Presheaf.germ Y.scheme.presheaf U
              (ψ.base (genericPoint C)) hηU s ∈
              IsLocalRing.maximalIdeal (Y.scheme.presheaf.stalk (ψ.base (genericPoint C))) := by
            revert hηU
            generalize hw : ψ.base (genericPoint C) = w
            intro hηU
            rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
            intro hunit
            obtain ⟨d, hd⟩ : ∃ d, ιD.base d = w := by
              rw [← hw]
              exact hψrange ⟨genericPoint C, rfl⟩
            obtain rfl : w = ιD.base d := hd.symm
            have h0 := AlgebraicGeometry.Scheme.Hom.germ_stalkMap_apply ιD U d (hw ▸ hηU) s
            rw [hs] at h0
            have h0' : (ιD.stalkMap d).hom
                (TopCat.Presheaf.germ Y.scheme.presheaf U (ιD.base d) (hw ▸ hηU) s) = 0 := by
              simpa using h0
            exact (hunit.map (ιD.stalkMap d).hom).ne_zero h0'
          haveI : IsLocalHom (ψ.stalkMap (genericPoint C)).hom :=
            ψ.prop (genericPoint C)
          have hmem2 : ψ.stalkMap (genericPoint C)
              (TopCat.Presheaf.germ Y.scheme.presheaf U (ψ.base (genericPoint C)) hηU s) ∈
              IsLocalRing.maximalIdeal (C.presheaf.stalk (genericPoint C)) := by
            rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hgermw_mem2 ⊢
            intro hunit
            exact hgermw_mem2 (IsLocalHom.map_nonunit
              (f := (ψ.stalkMap (genericPoint C)).hom) _ (by exact_mod_cast hunit))
          have hmem2' : ¬IsUnit ((ψ.stalkMap (genericPoint C)).hom
              (TopCat.Presheaf.germ Y.scheme.presheaf U (ψ.base (genericPoint C)) hηU s)) := by
            have h2 := (IsLocalRing.mem_maximalIdeal _).mp hmem2
            rw [mem_nonunits_iff] at h2
            exact h2
          by_contra hne
          exact hmem2' (isUnit_iff_ne_zero.mpr (by convert hne using 2))
        have hinj := AlgebraicGeometry.germ_injective_of_isIntegral (X := C)
          (U := ψ ⁻¹ᵁ U) (genericPoint C) hη
        apply hinj
        rw [hgerm]
        exact (map_zero _).symm
      · have hempty : ψ ⁻¹ᵁ U = ⊥ := by
          ext x
          constructor
          · intro hx
            exfalso
            apply hηU
            exact (genericPoint_spec C).mem_open_set_iff
              (ψ ⁻¹ᵁ (U : Y.scheme.Opens)).isOpen |>.mpr ⟨x, Set.mem_univ x, hx⟩
          · intro hx
            simp at hx
        have hall : ∀ t : Γ(C, ψ ⁻¹ᵁ U), t = 0 := by
          rw [hempty]
          intro t
          exact Subsingleton.elim t 0
        exact hall _
    let j : C ⟶ D := IsClosedImmersion.lift ιD ψ hker
    have hjfac : j ≫ ιD = ψ := IsClosedImmersion.lift_fac ιD ψ hker
    have hjη : j.base (genericPoint C) = genericPoint D := by
      apply Scheme.Hom.injective ιD
      have h1' : ιD.base (j.base (genericPoint C)) = f.base y := by
        have := congrArg (fun g : C ⟶ Y.scheme => g.base (genericPoint C)) hjfac
        simpa [Scheme.Hom.comp_apply, hψbase, hyi] using this
      have h2' : ιD.base (genericPoint D) = f.base y := by
        show ιD.base (genericPoint (AlgebraicGeometry.cycleComponent Y.scheme (f.base y))) =
          f.base y
        rw [← AlgebraicGeometry.cycleComponentGenericPoint_eq_genericPoint,
          AlgebraicGeometry.cycleComponentι_genericPoint]
      rw [h1', h2']
    haveI : AlgebraicGeometry.IsDominant j := isDominant_iff_genericPoint_eq.mpr hjη
    haveI : (j).IsOver (Spec (CommRingCat.of ℂ)) :=
      ⟨by
        show j ≫ (ιD ≫ Y.structureMap) = (C ↘ Spec (CommRingCat.of ℂ))
        rw [← Category.assoc, hjfac]
        show ψ ≫ Y.structureMap = (C ↘ Spec (CommRingCat.of ℂ))
        rw [hψdef, Category.assoc, hbase, hibase]⟩
    haveI : AlgebraicGeometry.IsFinite j :=
      AlgebraicGeometry.Scheme.Hom.isFinite_of_isDominant_of_isCurveOver (k := ℂ) j
    obtain ⟨A, hA⟩ : ∃ L : InvertibleSheaf Y.scheme, IsAmple Y.scheme L := by
      have hP := HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.smoothProjectiveComplexVariety_isGrothendieckProjective Y
      letI : Y.scheme.Over (Spec (CommRingCat.of ℂ)) := ⟨Y.structureMap⟩
      letI : IsGrothendieckProjective (Y.scheme ↘ Spec (CommRingCat.of ℂ)) := hP
      exact projectiveHasAmpleInvertibleSheaf ℂ Y.scheme
    haveI : TauCeti.AlgebraicGeometry.RelativeDimensionLE 1
        (D ↘ Spec (CommRingCat.of ℂ)) :=
      relativeDimensionLE_one_of_isCurveOver D
    haveI : TauCeti.AlgebraicGeometry.RelativeDimensionLE 1
        (C ↘ Spec (CommRingCat.of ℂ)) :=
      relativeDimensionLE_one_of_isCurveOver C
    haveI : FiniteDimensional ℂ
        (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
          (InvertibleSheaf.trivial C).obj 0) :=
      finiteDimensional_cohomology_of_isProper ℂ C _ 0
    haveI : FiniteDimensional ℂ
        (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
          (InvertibleSheaf.trivial C).obj 1) :=
      finiteDimensional_cohomology_of_isProper ℂ C _ 1
    haveI : FiniteDimensional ℂ
        (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
          (InvertibleSheaf.trivial D).obj 0) :=
      finiteDimensional_cohomology_of_isProper ℂ D _ 0
    haveI : FiniteDimensional ℂ
        (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
          (InvertibleSheaf.trivial D).obj 1) :=
      finiteDimensional_cohomology_of_isProper ℂ D _ 1
    have hposD : 0 < TauCeti.AlgebraicGeometry.LineBundleClass.eulerDegree ℂ
        (TauCeti.AlgebraicGeometry.LineBundleClass.mk ((InvertibleSheaf.pullback ιD).obj A)) := by
      rw [TauCeti.AlgebraicGeometry.LineBundleClass.eulerDegree_mk]
      exact eulerDegree_pos_of_isAmple_restrict_integralProjectiveCurve Y D ιD
        inferInstance rfl A hA
    haveI : Nontrivial C := by
      by_contra hcon
      rw [not_nontrivial_iff_subsingleton] at hcon
      have hηclosed : IsClosed ({genericPoint C} : Set C) := by
        rw [show ({genericPoint C} : Set C) = Set.univ from
          Set.eq_univ_of_forall fun z => Subsingleton.elim z _]
        exact isClosed_univ
      have h3 := AlgebraicGeometry.Scheme.height_of_isClosed hηclosed
      rw [hη1] at h3
      exact one_ne_zero h3
    have hposC : 0 < TauCeti.AlgebraicGeometry.LineBundleClass.eulerDegree ℂ
        (TauCeti.AlgebraicGeometry.LineBundleClass.pullback j
          (TauCeti.AlgebraicGeometry.LineBundleClass.mk
            ((InvertibleSheaf.pullback ιD).obj A))) := by
      have hampleD : (TauCeti.AlgebraicGeometry.LineBundleClass.mk
          ((InvertibleSheaf.pullback ιD).obj A)).IsAmple :=
        HodgeAtoms.amplePullbackClosedImmersion ιD A hA
      have hampleC := hampleD.pullback j
      exact TauCeti.AlgebraicGeometry.LineBundleClass.IsAmple.eulerDegree_pos ℂ hampleC
    have hfinrank : Module.finrank
        (CommRingCat.Hom.hom (AlgebraicGeometry.Scheme.Hom.functionFieldMap j)).fieldRange
        C.functionField ≠ 0 := by
      intro hfin0
      have heq := TauCeti.AlgebraicGeometry.LineBundleClass.eulerDegree_pullback_of_isDominant
        ℂ j (TauCeti.AlgebraicGeometry.LineBundleClass.mk ((InvertibleSheaf.pullback ιD).obj A))
      rw [hfin0, Nat.cast_zero, zero_mul] at heq
      exact (ne_of_gt hposC) heq
    letI : V.Over (Spec (CommRingCat.of ℂ)) := ⟨v⟩
    letI : Y.scheme.Over (Spec (CommRingCat.of ℂ)) := ⟨Y.structureMap⟩
    have hdegpos : 0 < degreeOnNumericalQuotient Y.structureMap A
        (properNumericalCurvePushforward f hbase
          (QuotientAddGroup.mk' _
            ((curveEquivalence V).symm (Finsupp.single ⟨y, hy⟩ 1)))) := by
      rw [← quotientProjectionFormula f hbase A _, degreeOnNumericalQuotient_mk,
        oneCyclePairing_single_eq_eulerDegree v ((InvertibleSheaf.pullback f).obj A) y hy C i
          hibase hyi,
        eulerDegree_pullback_comp i f A]
      show 0 < ((InvertibleSheaf.pullback ψ).obj A).eulerDegree ℂ
      rw [← hjfac, ← eulerDegree_pullback_comp j ιD A,
        ← TauCeti.AlgebraicGeometry.LineBundleClass.eulerDegree_mk,
        ← TauCeti.AlgebraicGeometry.LineBundleClass.pullback_mk,
        TauCeti.AlgebraicGeometry.LineBundleClass.eulerDegree_pullback_of_isDominant]
      exact mul_pos (Int.natCast_pos.mpr (Nat.pos_of_ne_zero hfinrank)) hposD
    rw [hpush] at hdegpos
    simp at hdegpos
  · have hle : Order.height (f.base y) ≤ 1 := by
      letI : Y.scheme.Over (Spec (CommRingCat.of ℂ)) := ⟨Y.structureMap⟩
      haveI : (i ≫ f).IsOver (Spec (CommRingCat.of ℂ)) :=
        ⟨by
          show (i ≫ f) ≫ Y.structureMap = (C ↘ Spec (CommRingCat.of ℂ))
          rw [Category.assoc, hbase, hibase]⟩
      have h2 := TauCeti.AlgebraicGeometry.height_apply_le_of_locallyOfFiniteType_source
        ℂ (i ≫ f) (genericPoint C)
      simpa [Scheme.Hom.comp_apply, hyi, hη1] using h2
    have h0 : Order.height (f.base y) = 0 := by
      obtain ⟨n, hn⟩ : ∃ n : ℕ, (n : ℕ∞) = Order.height (f.base y) :=
        WithTop.ne_top_iff_exists.mp (ne_top_of_le_ne_top WithTop.coe_ne_top hle)
      have hnle : n ≤ 1 := by
        have h2 : (n : ℕ∞) ≤ 1 := hn.symm ▸ hle
        exact_mod_cast h2
      have hnne : n ≠ 1 := by
        intro hn1
        apply h1
        rw [← hn, hn1]
        simp
      rw [← hn, show n = 0 from by omega]
      simp
    have hclosed : IsClosed ({f.base y} : Set Y.scheme) := by
      have hmin : IsMin (f.base y) := Order.height_eq_zero.mp h0
      have hcl : closure ({f.base y} : Set Y.scheme) = {f.base y} := by
        refine le_antisymm ?_ subset_closure
        intro z hz
        rw [Set.mem_singleton_iff]
        have hxz : f.base y ⤳ z := specializes_iff_mem_closure.mpr hz
        have hzx : z ≤ f.base y := AlgebraicGeometry.Scheme.le_iff_specializes.mpr hxz
        have hxz2 : f.base y ⤳ z := AlgebraicGeometry.Scheme.le_iff_specializes.mp hzx
        have hzx2 : z ⤳ f.base y := AlgebraicGeometry.Scheme.le_iff_specializes.mp (hmin hzx)
        exact (hxz2.antisymm hzx2).eq.symm
      rw [← hcl]
      exact isClosed_closure
    have hcmem : ψ.base c ∈ closure ({f.base y} : Set Y.scheme) := by
      have hc : c ∈ closure ({genericPoint C} : Set C) := by
        rw [genericPoint_closure]
        trivial
      have h2 := image_closure_subset_closure_image ψ.continuous ⟨c, hc, rfl⟩
      simpa [hψbase, hyi] using h2
    rw [hclosed.closure_eq] at hcmem
    have : ψ.base c = f.base y := Set.mem_singleton_iff.mp hcmem
    rw [hψbase] at this
    exact this

end HodgeAtoms
