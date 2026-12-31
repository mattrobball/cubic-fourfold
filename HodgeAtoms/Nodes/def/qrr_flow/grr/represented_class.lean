module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_postcomp
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.represented_stable_map_homology_classes_finite
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.stable_map_point_image_cycle_pairing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.represented_stable_map_homology_classes.at_arity.api
import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_postcomp.api
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.vertical_projection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.algebraic_line_bundle_first_chern_class_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.integral_homology_and_kronecker_pairing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_part1_basic_geometry_nonconstant
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.curve_cycle_decomposition
import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.marked_map_degree_locus.api.mem_iff
import HodgeAtoms.Nodes.«def».stack_layer.stable_map_object_property.api
import HodgeAtoms.Nodes.«def».stack_layer.is_stable_map.postcomp_iff
import HodgeAtoms.Nodes.«def».stack_layer.marked_map_slice_pseudofunctor.api
public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped Bicategory Pseudofunctor.StrongTrans Classical

namespace HodgeAtoms

open Stack
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.stable_map_image_cycle

set_option backward.isDefEq.respectTransparency false

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
set_option quotPrecheck false in
local notation "P¹" => Over.mk (ProjectiveSpace.toBase (Fin 2) (Spec (.of ℂ)))
set_option quotPrecheck false in
local notation "pf(" j "," β ")" =>
  IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map j) β

/-- A homology class of a stable map has only one numerical class. -/
theorem qrrFlowGRRRepresented_unique (F : SmoothProjectiveComplexVariety)
    (c c' : effectiveNumericalCurveClasses F.over.hom) (δ : H₂(F))
    (h : δ ∈ representedStableMapHomologyClasses F.over c)
    (h' : δ ∈ representedStableMapHomologyClasses F.over c') : c = c' := by
  obtain ⟨_, f, hf⟩ := h
  obtain ⟨_, f', hf'⟩ := h'
  apply Subtype.ext
  rw [← hf, ← hf']
  apply QuotientAddGroup.eq_iff_sub_mem.mpr
  apply AddSubgroup.mem_iInf.mpr
  intro L
  let hd := Smooth.exists_smoothOfRelativeDimension F.structureMap
  let : IsProjective F.over.hom := inferInstanceAs (IsProjective F.structureMap)
  let : SmoothOfRelativeDimension hd.choose F.over.hom := hd.choose_spec
  let : SecondCountableTopology (ComplexPoint F.over) :=
    generalAnalyticLineBundle_finite_type_second_countable F.over
  rw [AddMonoidHom.mem_ker, map_sub, stableMapPointImageCycle_pairing F.over hd.choose L f,
    stableMapPointImageCycle_pairing F.over hd.choose L f', sub_self]

/-- A closed immersion takes homology classes of stable maps to homology classes of stable maps,
and a nonzero one to a nonzero one. -/
theorem qrrFlowGRRRepresented_push (F A : SmoothProjectiveComplexVariety) (j : F.over ⟶ A.over)
    [IsClosedImmersion j.left] (c : effectiveNumericalCurveClasses F.over.hom) (δ : H₂(F))
    (h : δ ∈ representedStableMapHomologyClasses F.over c) :
    (∃ c', pf(j,δ) ∈ representedStableMapHomologyClasses A.over c') ∧
      (δ ≠ 0 → pf(j,δ) ≠ 0) := by
  obtain ⟨n, f, hf⟩ := h
  let point : Over (Spec (.of ℂ)) := Over.mk (𝟙 (Spec (.of ℂ)))
  letI : LocallyOfFiniteType point.hom :=
    inferInstanceAs (LocallyOfFiniteType (𝟙 (Spec (.of ℂ))))
  let η : Stack.MarkedMapObject F.structureMap (𝟙 (Spec (.of ℂ))) n := f.toStableMap.obj
  let ηA : Stack.MarkedMapObject A.structureMap (𝟙 (Spec (.of ℂ))) n :=
    (qrrPostcompApp F A j n point).obj η
  have hstabF : PrestableMap.IsStableMap η.of.obj :=
    Stack.stableMapObjectProperty_prop_iff.mp f.toStableMap.property
  haveI : IsClosedImmersion (qrrPostcompTarget F A j point) :=
    qrrPostcompTarget_isClosedImmersion F A j point
  have hstabA : (Stack.stableMapObjectProperty A.structureMap n).prop ⟨op point⟩ ηA := by
    rw [Stack.stableMapObjectProperty_prop_iff, qrrPostcompApp_obj_of_obj]
    change PrestableMap.IsStableMap
      (η.of.obj.postcomp (qrrPostcompTarget F A j point) (qrrPostcompTarget_snd F A j point))
    exact (isStableMap_postcomp_iff η.of.obj _ _).mpr hstabF
  have hfiberA : markedMapDegreeLocus A.scheme A.structureMap n point inferInstance ηA
      pf(j,δ) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro t
    rw [Stack.mem_markedMapDegreeLocus_iff]
    refine ⟨connectedComponent t, ⟨t, rfl⟩, mem_connectedComponent, ?_⟩
    intro s _
    have hsF : markedMapFibreDegree F.scheme F.structureMap n
        (((Stack.markedMapSlicePseudofunctor F.structureMap n).map s.op.toLoc).toFunctor.obj η) = δ := by
      have hmem : s.underlying ∈ markedMapDegreeLocus F.over.left F.over.hom n point inferInstance
          f.toStableMap.obj δ := by
        rw [f.fiber_class]; exact Set.mem_univ _
      obtain ⟨Z, ⟨t₀, rfl⟩, hsZ, hforall⟩ :=
        (Stack.mem_markedMapDegreeLocus_iff F.over.left F.over.hom n point inferInstance f.toStableMap.obj δ
          s.underlying).mp hmem
      exact hforall s hsZ
    calc markedMapFibreDegree A.scheme A.structureMap n
          (((Stack.markedMapSlicePseudofunctor A.structureMap n).map s.op.toLoc).toFunctor.obj ηA)
        = markedMapFibreDegree A.scheme A.structureMap n
          ((qrrPostcompApp F A j n point).obj
            (((Stack.markedMapSlicePseudofunctor F.structureMap n).map s.op.toLoc).toFunctor.obj η)) := by
          congr 1
          rw [Stack.markedMapSlicePseudofunctor_map_obj, Stack.markedMapSlicePseudofunctor_map_obj]
          exact qrrPostcompPull_app_eq F A j n s η
      _ = IntegralKronecker.integralHomologyMap 2
          (complexAnalytification.map (Over.homMk j.left j.w :
            Over.mk F.structureMap ⟶ Over.mk A.structureMap))
          (markedMapFibreDegree F.scheme F.structureMap n
            (((Stack.markedMapSlicePseudofunctor F.structureMap n).map s.op.toLoc).toFunctor.obj η)) :=
          qrrPostcompFibreDegree_point F A j n _
      _ = pf(j,δ) := congrArg (IntegralKronecker.integralHomologyMap 2
          (complexAnalytification.map (Over.homMk j.left j.w :
            Over.mk F.structureMap ⟶ Over.mk A.structureMap))) hsF
  let gA : Stack.GenusZeroStableMap A.over n pf(j,δ) point := ⟨⟨ηA, hstabA⟩, hfiberA⟩
  refine ⟨⟨⟨QuotientAddGroup.mk' _ (markedMapPointImageCycle A.structureMap ηA),
    markedMapPointImageCycle_mem_effective A.structureMap n ηA⟩, ⟨n, gA, rfl⟩⟩, ?_⟩
  intro hδ hpf
  obtain ⟨LA, hLA⟩ := exists_isAmple_of_smoothProjectiveComplexVariety A
  have hLF : HodgeAtoms.IsAmple F.scheme
      ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback j.left).obj LA) := by
    show (TauCeti.AlgebraicGeometry.LineBundleClass.mk
      ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback j.left).obj LA)).IsAmple
    rw [← TauCeti.AlgebraicGeometry.LineBundleClass.pullback_mk]
    exact TauCeti.AlgebraicGeometry.LineBundleClass.IsAmple.pullback hLA j.left
  have hpair : oneCyclePairing F.structureMap
      ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback j.left).obj LA)
      (markedMapPointImageCycle F.over.hom f.toStableMap.obj) = 0 := by
    have hdF := Smooth.exists_smoothOfRelativeDimension F.structureMap
    have hdA := Smooth.exists_smoothOfRelativeDimension A.structureMap
    let : IsProjective F.over.hom := inferInstanceAs (IsProjective F.structureMap)
    let : IsProjective A.over.hom := inferInstanceAs (IsProjective A.structureMap)
    let : SmoothOfRelativeDimension hdF.choose F.over.hom := hdF.choose_spec
    let : SmoothOfRelativeDimension hdA.choose A.over.hom := hdA.choose_spec
    let : SecondCountableTopology (ComplexPoint F.over) :=
      generalAnalyticLineBundle_finite_type_second_countable F.over
    let : SecondCountableTopology (ComplexPoint A.over) :=
      generalAnalyticLineBundle_finite_type_second_countable A.over
    calc oneCyclePairing F.structureMap
          ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback j.left).obj LA)
          (markedMapPointImageCycle F.over.hom f.toStableMap.obj)
        = ((TopCat.of (ComplexPoint F.over)).integralKronecker 2
            (((TopCat.of (ComplexPoint F.over)).integralCohomologyEquiv 2).symm
              ((cochainModelComparison ℤ (TopCat.of (ComplexPoint F.over)) 2).hom
                (algebraicLineBundleFirstChernClass F.over hdF.choose
                  ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback j.left).obj LA)))))
            (IntegralKronecker.homologyComparison (TopCat.of (ComplexPoint F.over)) 2 δ) :=
          stableMapPointImageCycle_pairing F.over hdF.choose _ f
      _ = ((TopCat.of (ComplexPoint A.over)).integralKronecker 2
            (((TopCat.of (ComplexPoint A.over)).integralCohomologyEquiv 2).symm
              ((cochainModelComparison ℤ (TopCat.of (ComplexPoint A.over)) 2).hom
                (algebraicLineBundleFirstChernClass A.over hdA.choose LA))))
            (IntegralKronecker.homologyComparison (TopCat.of (ComplexPoint A.over)) 2 pf(j,δ)) := by
          rw [← algebraicLineBundleFirstChernClass_pullback F.over A.over hdF.choose hdA.choose j LA]
          exact IntegralKronecker.pairing_naturality 2 (TopCat.ofHom (Point.continuousMap j)) _ δ
      _ = 0 := by rw [hpf]; simp
  let : F.scheme.Over (Spec (.of ℂ)) := ⟨F.structureMap⟩
  let : (P¹).left.Over (Spec (.of ℂ)) := ⟨(P¹).hom⟩
  let : (P¹).left.IsCurveOver ℂ := HodgeAtoms.projectiveLine_isCurveOver
  let : IsProper ((P¹).left ↘ Spec (.of ℂ)) := inferInstance
  let : LocallyOfFiniteType ((P¹).left ↘ Spec (.of ℂ)) := inferInstance
  let : QuasiCompact ((P¹).left ↘ Spec (.of ℂ)) := inferInstance
  let : IsNoetherian (P¹).left :=
    { toIsLocallyNoetherian := LocallyOfFiniteType.isLocallyNoetherian ((P¹).left ↘ Spec (.of ℂ))
      toCompactSpace := QuasiCompact.compactSpace_of_compactSpace ((P¹).left ↘ Spec (.of ℂ)) }
  obtain ⟨V, hV, g, hfac⟩ := stableMapPoint_normalizedConstruction ℂ F.over f.toStableMap.obj
  have hcompute := stableMapPoint_normalizedCompute F.over f V hV g hfac
  have hcycle : markedMapPointImageCycle F.over.hom f.toStableMap.obj =
      ∑ v : V, imageCycle (g v).left := hcompute.1
  have hsum : ∑ v : V, oneCyclePairing F.structureMap
      ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback j.left).obj LA)
      (imageCycle (g v).left) = 0 := by
    rw [← map_sum, ← hcycle]; exact hpair
  have hnonneg (v : V) : 0 ≤ oneCyclePairing F.structureMap
      ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback j.left).obj LA)
      (imageCycle (g v).left) := by
    simpa using (rationalCurveDegreeDichotomy F _ hLF (g v)).1
  have hzero_v (v : V) : oneCyclePairing F.structureMap
      ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback j.left).obj LA)
      (imageCycle (g v).left) = 0 := by
    have hle : oneCyclePairing F.structureMap
        ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback j.left).obj LA)
        (imageCycle (g v).left) ≤ ∑ u : V, oneCyclePairing F.structureMap
        ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback j.left).obj LA)
        (imageCycle (g u).left) :=
      Finset.single_le_sum (fun u _ => hnonneg u) (Finset.mem_univ v)
    rw [hsum] at hle
    have hge := hnonneg v
    omega
  apply hδ
  rw [← hcompute.2, stableMapHomologyClass_eq_sum_units]
  exact Finset.sum_eq_zero fun v _ => (rationalCurveDegreeDichotomy F _ hLF (g v)).2 (hzero_v v)

end HodgeAtoms
