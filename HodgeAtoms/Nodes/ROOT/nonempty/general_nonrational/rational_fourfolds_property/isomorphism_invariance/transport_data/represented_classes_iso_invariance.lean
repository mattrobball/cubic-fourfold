module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.quantum_product.numerical_primary_correlator
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator_public.evaluationProductMorphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.represented_stable_map_homology_classes
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.represented_stable_map_homology_classes_finite
public import Mathlib.Data.Finsupp.Encodable
public import Mathlib.Data.Finsupp.Interval
public import Mathlib.Data.Finsupp.Pointwise
public import Mathlib.LinearAlgebra.SpecialLinearGroup
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid_public.effectiveNumericalCurveClasses
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid_public.effectiveNumericalCurveClasses.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.effective_line_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.marked_map_point_image_cycle
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.marked_map_point_image_cycle.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.integral_homology_and_kronecker_pairing_public.integralHomologyMap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.integral_homology_and_kronecker_pairing_public.integralHomologyMap.api
import HodgeAtoms.Nodes.«def».stack_layer.stable_map_slice_pseudofunctor
import HodgeAtoms.Nodes.«def».stack_layer.stable_map_slice_pseudofunctor.api
import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.genus_zero_stable_map
import HodgeAtoms.Nodes.«def».stack_layer.marked_map_slice_pseudofunctor
import HodgeAtoms.Nodes.«def».stack_layer.marked_map_slice_pseudofunctor.api
import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.marked_map_degree_locus.api.mem_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.marked_map_degree_locus.api.congr
import HodgeAtoms.Nodes.def.stack_layer.is_stable_map.postcomp_iff
import HodgeAtoms.Nodes.«def».stack_layer.stable_map_object_property.api
import HodgeAtoms.Nodes.«def».stack_layer.stable_map_object_property.is_closed
import HodgeAtoms.Nodes.«def».concept.gw.marked_map_fibre_degree
import HodgeAtoms.Nodes.«def».concept.gw.marked_map_fibre_degree.api
import HodgeAtoms.Nodes.«def».concept.gw.marked_map_fibre_degree_eq_of_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.coefficient_ring_domains.bounded_energy_support.ample_period_bounds.curveEquivalence_apply
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.integral_homology_map_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.marked_map_fibre_degree_postcomp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.curve_cycle_decomposition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.marked_map_point_image_cycle_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.effective_curve_class_iso_transport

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

/-- Target isomorphism invariance of the represented stable-map homology classes. -/
theorem representedClasses_targetIso
    (Y Y' : SmoothProjectiveComplexVariety) (e : Y.scheme ≅ Y'.scheme)
    (he : e.hom ≫ Y'.structureMap = Y.structureMap)
    (eCurve : effectiveNumericalCurveClasses Y.structureMap ≃+
      effectiveNumericalCurveClasses Y'.structureMap)
    (heCurve :
      letI : CompactSpace Y.scheme := QuasiCompact.compactSpace_of_compactSpace Y.structureMap
      letI : CompactSpace Y'.scheme := QuasiCompact.compactSpace_of_compactSpace Y'.structureMap
      ∀ (x : Y.scheme) (hx : Order.height x = 1),
        ∃ (hx' : Order.height (e.hom.base x) = 1),
          ∀ (hmem : QuotientAddGroup.mk'
            (⨅ L : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.scheme,
              (oneCyclePairing Y.structureMap L).ker)
            ((curveEquivalence Y.scheme).symm (Finsupp.single ⟨x, hx⟩ 1)) ∈
            effectiveNumericalCurveClasses Y.structureMap),
          (eCurve ⟨_, hmem⟩).1 =
            QuotientAddGroup.mk'
              (⨅ L' : TauCeti.AlgebraicGeometry.InvertibleSheaf Y'.scheme,
                (oneCyclePairing Y'.structureMap L').ker)
              ((curveEquivalence Y'.scheme).symm (Finsupp.single ⟨e.hom.base x, hx'⟩ 1)))
    (d : effectiveNumericalCurveClasses Y.structureMap)
    (β : IntegralSingularHomology 2 (ComplexPoint Y.over)) :
    IntegralKronecker.integralHomologyMap 2
        (complexAnalytification.map (Over.homMk e.hom he : Y.over ⟶ Y'.over)) β ∈
      representedStableMapHomologyClasses Y'.over (eCurve d) ↔
    β ∈ representedStableMapHomologyClasses Y.over d := by
  classical
  let S0 : Over (Spec (.of ℂ)) := Over.mk (𝟙 (Spec (.of ℂ)))
  let eO : Y.over ⟶ Y'.over := Over.homMk e.hom he
  let eTop : TopCat.of (ComplexPoint Y.over) ⟶ TopCat.of (ComplexPoint Y'.over) :=
    complexAnalytification.map (Over.homMk e.hom he : Y.over ⟶ Y'.over)
  let E := IntegralKronecker.integralHomologyMap 2 eTop
  have heInv : e.inv ≫ Y.structureMap = Y'.structureMap := by
    calc e.inv ≫ Y.structureMap = e.inv ≫ (e.hom ≫ Y'.structureMap) := by rw [he]
      _ = (e.inv ≫ e.hom) ≫ Y'.structureMap := by rw [Category.assoc]
      _ = Y'.structureMap := by rw [e.inv_hom_id]; exact Category.id_comp _
  let eOInv : Y'.over ⟶ Y.over := Over.homMk e.inv heInv
  let eTopInv : TopCat.of (ComplexPoint Y'.over) ⟶ TopCat.of (ComplexPoint Y.over) :=
    complexAnalytification.map (Over.homMk e.inv heInv : Y'.over ⟶ Y.over)
  let eOverIso : Y.over ≅ Y'.over :=
    { hom := eO
      inv := eOInv
      hom_inv_id := by
        apply Over.OverMorphism.ext
        change e.hom ≫ e.inv = 𝟙 Y.scheme
        exact e.hom_inv_id
      inv_hom_id := by
        apply Over.OverMorphism.ext
        change e.inv ≫ e.hom = 𝟙 Y'.scheme
        exact e.inv_hom_id }
  let eTopIso : TopCat.of (ComplexPoint Y.over) ≅ TopCat.of (ComplexPoint Y'.over) :=
    complexAnalytification.mapIso eOverIso
  have hEInv_E : ∀ z : IntegralSingularHomology 2 (ComplexPoint Y.over),
      IntegralKronecker.integralHomologyMap 2 eTopInv (E z) = z := by
    intro z
    exact IntegralKronecker.integralHomologyMap_inv_hom_apply eTopIso z
  let θ0 : pullback Y.structureMap (𝟙 (Spec (.of ℂ))) ⟶
      pullback Y'.structureMap (𝟙 (Spec (.of ℂ))) :=
    pullback.lift (pullback.fst Y.structureMap (𝟙 (Spec (.of ℂ))) ≫ e.hom)
      (pullback.snd Y.structureMap (𝟙 (Spec (.of ℂ))))
      (by rw [Category.assoc, he, pullback.condition])
  have hθ0_snd : θ0 ≫ pullback.snd Y'.structureMap (𝟙 (Spec (.of ℂ))) =
      pullback.snd Y.structureMap (𝟙 (Spec (.of ℂ))) := pullback.lift_snd _ _ _
  have hθ0_fst : θ0 ≫ pullback.fst Y'.structureMap (𝟙 (Spec (.of ℂ))) =
      pullback.fst Y.structureMap (𝟙 (Spec (.of ℂ))) ≫ e.hom := pullback.lift_fst _ _ _
  let θ0Inv : pullback Y'.structureMap (𝟙 (Spec (.of ℂ))) ⟶
      pullback Y.structureMap (𝟙 (Spec (.of ℂ))) :=
    pullback.lift (pullback.fst Y'.structureMap (𝟙 (Spec (.of ℂ))) ≫ e.inv)
      (pullback.snd Y'.structureMap (𝟙 (Spec (.of ℂ))))
      (by rw [Category.assoc, heInv, pullback.condition])
  have hθ0Inv_snd : θ0Inv ≫ pullback.snd Y.structureMap (𝟙 (Spec (.of ℂ))) =
      pullback.snd Y'.structureMap (𝟙 (Spec (.of ℂ))) := pullback.lift_snd _ _ _
  have hθ0Inv_fst : θ0Inv ≫ pullback.fst Y.structureMap (𝟙 (Spec (.of ℂ))) =
      pullback.fst Y'.structureMap (𝟙 (Spec (.of ℂ))) ≫ e.inv := pullback.lift_fst _ _ _
  have hθ0_hom_inv : θ0 ≫ θ0Inv =
      𝟙 (pullback Y.structureMap (𝟙 (Spec (.of ℂ)))) := by
    apply pullback.hom_ext
    · calc
        (θ0 ≫ θ0Inv) ≫ pullback.fst Y.structureMap (𝟙 (Spec (.of ℂ)))
            = θ0 ≫ (θ0Inv ≫ pullback.fst Y.structureMap (𝟙 (Spec (.of ℂ)))) :=
              Category.assoc ..
        _ = θ0 ≫ (pullback.fst Y'.structureMap (𝟙 (Spec (.of ℂ))) ≫ e.inv) := by
              rw [hθ0Inv_fst]
        _ = (θ0 ≫ pullback.fst Y'.structureMap (𝟙 (Spec (.of ℂ)))) ≫ e.inv :=
              (Category.assoc ..).symm
        _ = (pullback.fst Y.structureMap (𝟙 (Spec (.of ℂ))) ≫ e.hom) ≫ e.inv := by
              rw [hθ0_fst]
        _ = pullback.fst Y.structureMap (𝟙 (Spec (.of ℂ))) ≫ (e.hom ≫ e.inv) :=
              Category.assoc ..
        _ = pullback.fst Y.structureMap (𝟙 (Spec (.of ℂ))) ≫ 𝟙 Y.scheme := by
              rw [e.hom_inv_id]
        _ = pullback.fst Y.structureMap (𝟙 (Spec (.of ℂ))) := Category.comp_id ..
        _ = (𝟙 (pullback Y.structureMap (𝟙 (Spec (.of ℂ))))) ≫
              pullback.fst Y.structureMap (𝟙 (Spec (.of ℂ))) :=
              (Category.id_comp ..).symm
    · calc
        (θ0 ≫ θ0Inv) ≫ pullback.snd Y.structureMap (𝟙 (Spec (.of ℂ)))
            = θ0 ≫ (θ0Inv ≫ pullback.snd Y.structureMap (𝟙 (Spec (.of ℂ)))) :=
              Category.assoc ..
        _ = θ0 ≫ pullback.snd Y'.structureMap (𝟙 (Spec (.of ℂ))) := by rw [hθ0Inv_snd]
        _ = pullback.snd Y.structureMap (𝟙 (Spec (.of ℂ))) := hθ0_snd
        _ = (𝟙 (pullback Y.structureMap (𝟙 (Spec (.of ℂ))))) ≫
              pullback.snd Y.structureMap (𝟙 (Spec (.of ℂ))) :=
              (Category.id_comp ..).symm
  have hθ0_inv_hom : θ0Inv ≫ θ0 =
      𝟙 (pullback Y'.structureMap (𝟙 (Spec (.of ℂ)))) := by
    apply pullback.hom_ext
    · calc
        (θ0Inv ≫ θ0) ≫ pullback.fst Y'.structureMap (𝟙 (Spec (.of ℂ)))
            = θ0Inv ≫ (θ0 ≫ pullback.fst Y'.structureMap (𝟙 (Spec (.of ℂ)))) :=
              Category.assoc ..
        _ = θ0Inv ≫ (pullback.fst Y.structureMap (𝟙 (Spec (.of ℂ))) ≫ e.hom) := by
              rw [hθ0_fst]
        _ = (θ0Inv ≫ pullback.fst Y.structureMap (𝟙 (Spec (.of ℂ)))) ≫ e.hom :=
              (Category.assoc ..).symm
        _ = (pullback.fst Y'.structureMap (𝟙 (Spec (.of ℂ))) ≫ e.inv) ≫ e.hom := by
              rw [hθ0Inv_fst]
        _ = pullback.fst Y'.structureMap (𝟙 (Spec (.of ℂ))) ≫ (e.inv ≫ e.hom) :=
              Category.assoc ..
        _ = pullback.fst Y'.structureMap (𝟙 (Spec (.of ℂ))) ≫ 𝟙 Y'.scheme := by
              rw [e.inv_hom_id]
        _ = pullback.fst Y'.structureMap (𝟙 (Spec (.of ℂ))) := Category.comp_id ..
        _ = (𝟙 (pullback Y'.structureMap (𝟙 (Spec (.of ℂ))))) ≫
              pullback.fst Y'.structureMap (𝟙 (Spec (.of ℂ))) :=
              (Category.id_comp ..).symm
    · calc
        (θ0Inv ≫ θ0) ≫ pullback.snd Y'.structureMap (𝟙 (Spec (.of ℂ)))
            = θ0Inv ≫ (θ0 ≫ pullback.snd Y'.structureMap (𝟙 (Spec (.of ℂ)))) :=
              Category.assoc ..
        _ = θ0Inv ≫ pullback.snd Y.structureMap (𝟙 (Spec (.of ℂ))) := by rw [hθ0_snd]
        _ = pullback.snd Y'.structureMap (𝟙 (Spec (.of ℂ))) := hθ0Inv_snd
        _ = (𝟙 (pullback Y'.structureMap (𝟙 (Spec (.of ℂ))))) ≫
              pullback.snd Y'.structureMap (𝟙 (Spec (.of ℂ))) :=
              (Category.id_comp ..).symm
  letI : CompactSpace Y.scheme := QuasiCompact.compactSpace_of_compactSpace Y.structureMap
  letI : CompactSpace Y'.scheme := QuasiCompact.compactSpace_of_compactSpace Y'.structureMap
  have hHeightInv : ∀ y : Y'.scheme, Order.height (e.inv.base y) = Order.height y := fun y => by
    have h := height_eq_of_schemeIso e.symm y
    exact h
  let postObj : ∀ {A B : Scheme.{0}} (fA : A ⟶ Spec (.of ℂ)) (fB : B ⟶ Spec (.of ℂ))
      (θ : pullback fA (𝟙 (Spec (.of ℂ))) ⟶ pullback fB (𝟙 (Spec (.of ℂ))))
      (hθ : θ ≫ pullback.snd fB (𝟙 (Spec (.of ℂ))) =
        pullback.snd fA (𝟙 (Spec (.of ℂ))))
      (n : ℕ) (η : Stack.MarkedMapObject fA (𝟙 (Spec (.of ℂ))) n),
      Stack.MarkedMapObject fB (𝟙 (Spec (.of ℂ))) n :=
    fun fA fB θ hθ n η =>
      ⟨⟨(PrestableMap.postcompFunctor (n := n) θ hθ).obj η.of.obj, η.of.property⟩⟩
  have hS0_point : ∀ s : ComplexPoint S0, s = 𝟙 S0 := by
    intro s
    apply Over.OverMorphism.ext
    have h := Over.w s
    simpa [S0, CategoryTheory.Over.id_left, CategoryTheory.Over.mk_left,
      Category.comp_id] using h
  have hpull_fibre :
      ∀ {A : Scheme.{0}} (fA : A ⟶ Spec (.of ℂ)) [IsProper fA]
        (n : ℕ) (η : Stack.MarkedMapObject fA (𝟙 (Spec (.of ℂ))) n) (s : ComplexPoint S0),
        markedMapFibreDegree A fA n
          (((markedMapSlicePseudofunctor fA n).map s.op.toLoc).toFunctor.obj η) =
        markedMapFibreDegree A fA n η := by
    intro A fA hfA n η s
    classical
    have hs : s = 𝟙 S0 := hS0_point s
    subst hs
    rw [CategoryTheory.op_id]
    rw [Quiver.Hom.id_toLoc]
    exact markedMapFibreDegree_eq_of_iso A fA n
      ((Cat.Hom.toNatIso ((markedMapSlicePseudofunctor fA n).mapId
        (LocallyDiscrete.mk (op S0)))).app η)
  have hStable_post :
      ∀ {A B : Scheme.{0}} {fA : A ⟶ Spec (.of ℂ)} {fB : B ⟶ Spec (.of ℂ)}
        (θ : pullback fA (𝟙 (Spec (.of ℂ))) ⟶ pullback fB (𝟙 (Spec (.of ℂ))))
        (hθ : θ ≫ pullback.snd fB (𝟙 (Spec (.of ℂ))) =
          pullback.snd fA (𝟙 (Spec (.of ℂ))))
        [IsPreimmersion θ] (n : ℕ) (η : Stack.MarkedMapObject fA (𝟙 (Spec (.of ℂ))) n),
        TauCeti.AlgebraicGeometry.PrestableMap.IsStableMap
          (postObj fA fB θ hθ n η).of.obj ↔
        TauCeti.AlgebraicGeometry.PrestableMap.IsStableMap η.of.obj := by
    intro A B fA fB θ hθ hpre n η
    change TauCeti.AlgebraicGeometry.PrestableMap.IsStableMap
      (η.of.obj.postcomp θ hθ) ↔ _
    exact isStableMap_postcomp_iff η.of.obj θ hθ
  have hS0 : LocallyOfFiniteType S0.hom :=
    inferInstanceAs (LocallyOfFiniteType (𝟙 (Spec (.of ℂ))))
  letI hS0I : LocallyOfFiniteType S0.hom := hS0
  let s0 : ComplexPoint S0 := 𝟙 S0
  constructor
  · rintro ⟨n, F, hF⟩
    let ηF : Stack.MarkedMapObject Y'.structureMap (𝟙 (Spec (.of ℂ))) n :=
      F.toStableMap.obj
    let ηG : Stack.MarkedMapObject Y.structureMap (𝟙 (Spec (.of ℂ))) n :=
      postObj Y'.structureMap Y.structureMap θ0Inv hθ0Inv_snd n ηF
    have hstabF : TauCeti.AlgebraicGeometry.PrestableMap.IsStableMap ηF.of.obj :=
      (stableMapObjectProperty_prop_iff).mp F.toStableMap.property
    haveI hIsoInv : IsIso θ0Inv := ⟨θ0, hθ0_inv_hom, hθ0_hom_inv⟩
    haveI hPreInv : IsPreimmersion θ0Inv := inferInstance
    have hstabG : TauCeti.AlgebraicGeometry.PrestableMap.IsStableMap ηG.of.obj :=
      (hStable_post (A := Y'.scheme) (B := Y.scheme)
        (fA := Y'.structureMap) (fB := Y.structureMap)
        θ0Inv hθ0Inv_snd n ηF).mpr hstabF
    have hFfiber_univ :
        markedMapDegreeLocus Y'.scheme Y'.structureMap n S0 hS0 ηF (E β) = Set.univ := by
      dsimp only [S0, ηF, E, eTop]
      exact F.fiber_class
    have hFfiber_eq : markedMapFibreDegree Y'.scheme Y'.structureMap n ηF = E β := by
      have hmem : s0.underlying ∈
          markedMapDegreeLocus Y'.scheme Y'.structureMap n S0 hS0 ηF (E β) := by
        rw [hFfiber_univ]
        exact Set.mem_univ _
      have hmem' := (mem_markedMapDegreeLocus_iff Y'.scheme Y'.structureMap n S0 hS0 ηF
        (E β) s0.underlying).mp hmem
      obtain ⟨Z, hZ, hmemZ, hdeg⟩ := hmem'
      have h := hdeg s0 hmemZ
      rwa [hpull_fibre (A := Y'.scheme) Y'.structureMap n ηF s0] at h
    have hGfiber_eq : markedMapFibreDegree Y.scheme Y.structureMap n ηG = β := by
      have hL1 := markedMapFibreDegree_postcomp_iso (A := Y'.scheme) (B := Y.scheme)
        (fA := Y'.structureMap) (fB := Y.structureMap)
        e.symm heInv θ0Inv hθ0Inv_snd hθ0Inv_fst n ηF
      change markedMapFibreDegree Y.scheme Y.structureMap n ηG =
        IntegralKronecker.integralHomologyMap 2 eTopInv
          (markedMapFibreDegree Y'.scheme Y'.structureMap n ηF) at hL1
      rw [hL1, hFfiber_eq]
      exact hEInv_E β
    have hGfiber : markedMapDegreeLocus Y.scheme Y.structureMap n S0 hS0 ηG β =
        Set.univ := by
      apply Set.eq_univ_of_forall
      intro t
      have hFt : t ∈ markedMapDegreeLocus Y'.scheme Y'.structureMap n S0 hS0 ηF (E β) := by
        rw [hFfiber_univ]
        exact Set.mem_univ t
      have hFt' := (mem_markedMapDegreeLocus_iff Y'.scheme Y'.structureMap n S0 hS0 ηF
        (E β) t).mp hFt
      obtain ⟨Z, hZ, htZ, _⟩ := hFt'
      apply (mem_markedMapDegreeLocus_iff Y.scheme Y.structureMap n S0 hS0 ηG β t).mpr
      refine ⟨Z, hZ, htZ, ?_⟩
      intro s hsZ
      rw [hpull_fibre (A := Y.scheme) Y.structureMap n ηG s, hGfiber_eq]
    let G : Stack.GenusZeroStableMap Y.over n β S0 :=
      { toStableMap := ⟨ηG, (stableMapObjectProperty_prop_iff).mpr hstabG⟩
        fiber_class := hGfiber }
    have haF_eq : (⟨QuotientAddGroup.mk'
          (⨅ L : TauCeti.AlgebraicGeometry.InvertibleSheaf Y'.scheme,
            (oneCyclePairing Y'.structureMap L).ker)
          (markedMapPointImageCycle Y'.structureMap ηF),
          markedMapPointImageCycle_mem_effective Y'.structureMap n ηF⟩ :
        effectiveNumericalCurveClasses Y'.structureMap) = eCurve d := by
      apply Subtype.ext
      change QuotientAddGroup.mk
          (markedMapPointImageCycle Y'.structureMap F.toStableMap.obj) = (eCurve d).1
      simpa only [SmoothProjectiveComplexVariety.over, Over.mk_left, Over.mk_hom,
        QuotientAddGroup.mk'_apply] using hF
    have hgen_symm : ∀ (x : Y'.scheme) (hx : Order.height x = 1),
        ∃ (hx' : Order.height (e.symm.hom.base x) = 1),
          ∀ (hmem : QuotientAddGroup.mk'
            (⨅ L : TauCeti.AlgebraicGeometry.InvertibleSheaf Y'.scheme,
              (oneCyclePairing Y'.structureMap L).ker)
            ((curveEquivalence Y'.scheme).symm (Finsupp.single ⟨x, hx⟩ 1)) ∈
            effectiveNumericalCurveClasses Y'.structureMap),
            (eCurve.symm ⟨_, hmem⟩).1 =
              QuotientAddGroup.mk'
                (⨅ L' : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.scheme,
                  (oneCyclePairing Y.structureMap L').ker)
                ((curveEquivalence Y.scheme).symm
                  (Finsupp.single ⟨e.symm.hom.base x, hx'⟩ 1)) := by
      intro x hx
      have hy : Order.height (e.symm.hom.base x) = 1 := by
        change Order.height (e.inv.base x) = 1
        exact (hHeightInv x).trans hx
      refine ⟨hy, ?_⟩
      intro hmem
      let y : Y.scheme := e.symm.hom.base x
      have hy' : Order.height y = 1 := hy
      have hmem_y : QuotientAddGroup.mk'
          (⨅ L : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.scheme,
            (oneCyclePairing Y.structureMap L).ker)
          ((curveEquivalence Y.scheme).symm (Finsupp.single ⟨y, hy'⟩ 1)) ∈
          effectiveNumericalCurveClasses Y.structureMap := by
        have h := curveCycle_mem_effectiveNumericalCurveClasses (k := ℂ)
          Y.structureMap y hy'
        simpa only [QuotientAddGroup.mk'_apply] using h
      let aY : effectiveNumericalCurveClasses Y.structureMap :=
        ⟨QuotientAddGroup.mk'
          (⨅ L : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.scheme,
            (oneCyclePairing Y.structureMap L).ker)
          ((curveEquivalence Y.scheme).symm (Finsupp.single ⟨y, hy'⟩ 1)), hmem_y⟩
      let aY' : effectiveNumericalCurveClasses Y'.structureMap :=
        ⟨QuotientAddGroup.mk'
          (⨅ L : TauCeti.AlgebraicGeometry.InvertibleSheaf Y'.scheme,
            (oneCyclePairing Y'.structureMap L).ker)
          ((curveEquivalence Y'.scheme).symm (Finsupp.single ⟨x, hx⟩ 1)), hmem⟩
      have heq : eCurve aY = aY' := by
        obtain ⟨hy'', hyeq⟩ := heCurve y hy'
        apply Subtype.ext
        have h1 := hyeq hmem_y
        have hsub : (⟨e.hom.base y, hy''⟩ :
              {z : Y'.scheme // Order.height z = 1}) = ⟨x, hx⟩ := by
          apply Subtype.ext
          change e.hom.base (e.inv.base x) = x
          change (e.inv ≫ e.hom).base x = x
          rw [e.inv_hom_id]; rfl
        rw [hsub] at h1
        exact h1
      have hsymm : eCurve.symm aY' = aY := by
        rw [← heq]
        exact eCurve.symm_apply_apply aY
      exact congrArg Subtype.val hsymm
    have hCC := effectiveCurveClass_transport (A := Y'.scheme) (B := Y.scheme)
      (fA := Y'.structureMap) (fB := Y.structureMap)
      e.symm heInv θ0Inv hθ0Inv_snd hθ0Inv_fst eCurve.symm hgen_symm n ηF
    have hd_eq : d = ⟨QuotientAddGroup.mk'
          (⨅ L : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.scheme,
            (oneCyclePairing Y.structureMap L).ker)
          (markedMapPointImageCycle Y.structureMap ηG),
          markedMapPointImageCycle_mem_effective Y.structureMap n ηG⟩ := by
      calc
        d = eCurve.symm (eCurve d) := (eCurve.symm_apply_apply d).symm
        _ = eCurve.symm (⟨QuotientAddGroup.mk'
              (⨅ L : TauCeti.AlgebraicGeometry.InvertibleSheaf Y'.scheme,
                (oneCyclePairing Y'.structureMap L).ker)
              (markedMapPointImageCycle Y'.structureMap ηF),
              markedMapPointImageCycle_mem_effective Y'.structureMap n ηF⟩ :
            effectiveNumericalCurveClasses Y'.structureMap) := by
              rw [← haF_eq]
        _ = ⟨QuotientAddGroup.mk'
              (⨅ L : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.scheme,
                (oneCyclePairing Y.structureMap L).ker)
              (markedMapPointImageCycle Y.structureMap ηG),
              markedMapPointImageCycle_mem_effective Y.structureMap n ηG⟩ := hCC
    refine ⟨n, G, ?_⟩
    have hd1 := congrArg Subtype.val hd_eq.symm
    simpa only [SmoothProjectiveComplexVariety.over, Over.mk_left, Over.mk_hom,
      QuotientAddGroup.mk'_apply, G, ηG] using hd1
  · rintro ⟨n, G, hG⟩
    let ηG : Stack.MarkedMapObject Y.structureMap (𝟙 (Spec (.of ℂ))) n :=
      G.toStableMap.obj
    let ηF : Stack.MarkedMapObject Y'.structureMap (𝟙 (Spec (.of ℂ))) n :=
      postObj Y.structureMap Y'.structureMap θ0 hθ0_snd n ηG
    have hstabG : TauCeti.AlgebraicGeometry.PrestableMap.IsStableMap ηG.of.obj :=
      (stableMapObjectProperty_prop_iff).mp G.toStableMap.property
    haveI hIso : IsIso θ0 := ⟨θ0Inv, hθ0_hom_inv, hθ0_inv_hom⟩
    haveI hPre : IsPreimmersion θ0 := inferInstance
    have hstabF : TauCeti.AlgebraicGeometry.PrestableMap.IsStableMap ηF.of.obj :=
      (hStable_post (A := Y.scheme) (B := Y'.scheme)
        (fA := Y.structureMap) (fB := Y'.structureMap)
        θ0 hθ0_snd n ηG).mpr hstabG
    have hGfiber_univ :
        markedMapDegreeLocus Y.scheme Y.structureMap n S0 hS0 ηG β = Set.univ := by
      dsimp only [S0, ηG]
      simpa only [SmoothProjectiveComplexVariety.over, Over.mk_left, Over.mk_hom]
        using G.fiber_class
    have hGfiber_eq : markedMapFibreDegree Y.scheme Y.structureMap n ηG = β := by
      have hmem : s0.underlying ∈
          markedMapDegreeLocus Y.scheme Y.structureMap n S0 hS0 ηG β := by
        rw [hGfiber_univ]
        exact Set.mem_univ _
      have hmem' := (mem_markedMapDegreeLocus_iff Y.scheme Y.structureMap n S0 hS0 ηG β
        s0.underlying).mp hmem
      obtain ⟨Z, hZ, hmemZ, hdeg⟩ := hmem'
      have h := hdeg s0 hmemZ
      rwa [hpull_fibre (A := Y.scheme) Y.structureMap n ηG s0] at h
    have hFfiber_eq : markedMapFibreDegree Y'.scheme Y'.structureMap n ηF = E β := by
      have hL1 := markedMapFibreDegree_postcomp_iso (A := Y.scheme) (B := Y'.scheme)
        (fA := Y.structureMap) (fB := Y'.structureMap)
        e he θ0 hθ0_snd hθ0_fst n ηG
      change markedMapFibreDegree Y'.scheme Y'.structureMap n ηF =
        IntegralKronecker.integralHomologyMap 2 eTop
          (markedMapFibreDegree Y.scheme Y.structureMap n ηG) at hL1
      rw [hL1, hGfiber_eq]
    have hFfiber : markedMapDegreeLocus Y'.scheme Y'.structureMap n S0 hS0 ηF (E β) =
        Set.univ := by
      apply Set.eq_univ_of_forall
      intro t
      have hGt : t ∈ markedMapDegreeLocus Y.scheme Y.structureMap n S0 hS0 ηG β := by
        rw [hGfiber_univ]
        exact Set.mem_univ t
      have hGt' := (mem_markedMapDegreeLocus_iff Y.scheme Y.structureMap n S0 hS0 ηG β t).mp hGt
      obtain ⟨Z, hZ, htZ, _⟩ := hGt'
      apply (mem_markedMapDegreeLocus_iff Y'.scheme Y'.structureMap n S0 hS0 ηF (E β) t).mpr
      refine ⟨Z, hZ, htZ, ?_⟩
      intro s hsZ
      rw [hpull_fibre (A := Y'.scheme) Y'.structureMap n ηF s, hFfiber_eq]
    let F' : Stack.GenusZeroStableMap Y'.over n (E β) S0 :=
      { toStableMap := ⟨ηF, (stableMapObjectProperty_prop_iff).mpr hstabF⟩
        fiber_class := hFfiber }
    have haG_eq : (⟨QuotientAddGroup.mk'
          (⨅ L : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.scheme,
            (oneCyclePairing Y.structureMap L).ker)
          (markedMapPointImageCycle Y.structureMap ηG),
          markedMapPointImageCycle_mem_effective Y.structureMap n ηG⟩ :
        effectiveNumericalCurveClasses Y.structureMap) = d := by
      apply Subtype.ext
      change QuotientAddGroup.mk
          (markedMapPointImageCycle Y.structureMap G.toStableMap.obj) = d.1
      simpa only [SmoothProjectiveComplexVariety.over, Over.mk_left, Over.mk_hom,
        QuotientAddGroup.mk'_apply] using hG
    have hCC := effectiveCurveClass_transport (A := Y.scheme) (B := Y'.scheme)
      (fA := Y.structureMap) (fB := Y'.structureMap)
      e he θ0 hθ0_snd hθ0_fst eCurve heCurve n ηG
    have hd_eq : (⟨QuotientAddGroup.mk'
          (⨅ L : TauCeti.AlgebraicGeometry.InvertibleSheaf Y'.scheme,
            (oneCyclePairing Y'.structureMap L).ker)
          (markedMapPointImageCycle Y'.structureMap ηF),
          markedMapPointImageCycle_mem_effective Y'.structureMap n ηF⟩ :
        effectiveNumericalCurveClasses Y'.structureMap) = eCurve d := by
      calc
        _ = eCurve (⟨QuotientAddGroup.mk'
              (⨅ L : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.scheme,
                (oneCyclePairing Y.structureMap L).ker)
              (markedMapPointImageCycle Y.structureMap ηG),
              markedMapPointImageCycle_mem_effective Y.structureMap n ηG⟩ :
            effectiveNumericalCurveClasses Y.structureMap) := hCC.symm
        _ = eCurve d := by rw [haG_eq]
    refine ⟨n, F', ?_⟩
    have hd1 := congrArg Subtype.val hd_eq
    simpa only [SmoothProjectiveComplexVariety.over, Over.mk_left, Over.mk_hom,
      QuotientAddGroup.mk'_apply, F', ηF] using hd1

end HodgeAtoms
