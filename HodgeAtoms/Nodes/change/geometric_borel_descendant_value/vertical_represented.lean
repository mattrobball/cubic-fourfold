module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.vertical_projection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.smoothing_target.fibre_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_stable_extension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.stable_map_point_normalized_factorization.api
import HodgeAtoms.Nodes.def.stack_layer.stable_map_object_property.api
import TauCeti.AlgebraicGeometry.Curves.StableMaps.Stable.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.stable_map_point_normalized_factorization.api
public import HodgeAtoms.Nodes.def.stack_layer.users.concepts.genus_zero_stable_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.represented_stable_map_homology_classes.at_arity.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.bounded_degree_finiteness.rational_curve_degree_dichotomy
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.bounded_degree_finiteness.rational_curve_nonconstant_positive_pairing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.projective_line_is_curve

public noncomputable section

open AlgebraicGeometry CategoryTheory Topology CategoryTheory.Limits
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.stable_map_image_cycle
open HodgeAtoms.Nodes.«def».proper_numerical_curve_pushforward (properNumericalCurvePushforward properNumericalCurvePushforward_mk properCycleMap_support)

namespace HodgeAtoms

set_option quotPrecheck false

local notation "P¹" => Over.mk (ProjectiveSpace.toBase (Fin 2) (Spec (.of ℂ)))

open HodgeAtoms.Stack TauCeti.AlgebraicGeometry
set_option backward.isDefEq.respectTransparency false

/-- A closed immersion sends a represented integral degree to a represented
degree with the proper numerical pushforward. -/
theorem representedClass_inclusion (Y B : SmoothProjectiveComplexVariety)
    (f : Y.over ⟶ B.over) [IsClosedImmersion f.left]
    (d : effectiveNumericalCurveClasses Y.structureMap)
    (c : effectiveNumericalCurveClasses B.structureMap)
    (hc : properNumericalCurvePushforward f.left f.w d.val = c.val)
    {β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)}
    (hβ : β ∈ representedStableMapHomologyClasses Y.over d) :
    IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map f) β ∈
      representedStableMapHomologyClasses B.over c := by
  classical
  let S := Spec (.of ℂ)
  let : LocallyOfFiniteType (Over.mk (𝟙 S)).hom := inferInstanceAs (LocallyOfFiniteType (𝟙 S))
  obtain ⟨n,F,hF⟩ := hβ
  let ξ := F.toStableMap.obj
  let θ : pullback Y.over.hom (𝟙 S) ⟶ pullback B.over.hom (𝟙 S) :=
    pullback.lift (pullback.fst _ _ ≫ f.left) (pullback.snd _ _)
      (by rw [Category.assoc, f.w, pullback.condition])
  have hs : θ ≫ pullback.snd _ _ = pullback.snd _ _ := pullback.lift_snd _ _ _
  have hf : θ ≫ pullback.fst _ _ = pullback.fst _ _ ≫ f.left := pullback.lift_fst _ _ _
  have : Mono θ := by
    constructor
    intro Z a b h
    apply pullback.hom_ext
    · apply (cancel_mono f.left).mp
      rw [Category.assoc,Category.assoc,← hf,← Category.assoc,h,Category.assoc]
    · rw [← hs,← Category.assoc,h,Category.assoc]
  let η : MarkedMapObject B.over.hom (𝟙 S) n := ⟨⟨ξ.of.obj.postcomp θ hs,ξ.of.property⟩⟩
  let G : GenusZeroStableMap B.over n
      (IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map f) β) (Over.mk (𝟙 S)) :=
    ⟨⟨η,stableMapObjectProperty_prop_iff.mpr ((ξ.of.obj.isStableMap_postcomp_iff θ hs).mpr
      (stableMapObjectProperty_prop_iff.mp F.toStableMap.property))⟩,
      (seidelPointDegree B.over η _).mpr
        ((markedMapFibreDegree_postcomp_hom Y.over.hom B.over.hom f.left f.w θ hs hf n ξ).trans
          (congrArg _ ((seidelPointDegree Y.over ξ β).mp F.fiber_class)))⟩
  refine ⟨n,G,?_⟩
  let : Y.scheme.Over (Spec (.of ℂ)) := ⟨Y.structureMap⟩
  let : B.scheme.Over (Spec (.of ℂ)) := ⟨B.structureMap⟩
  let : (P¹).left.Over (Spec (.of ℂ)) := ⟨(P¹).hom⟩
  let : (P¹).left.IsCurveOver ℂ := HodgeAtoms.projectiveLine_isCurveOver
  let : IsProper ((P¹).left ↘ Spec (.of ℂ)) := inferInstance
  let : LocallyOfFiniteType ((P¹).left ↘ Spec (.of ℂ)) := inferInstance
  let : QuasiCompact ((P¹).left ↘ Spec (.of ℂ)) := inferInstance
  let : IsNoetherian (P¹).left :=
    { toIsLocallyNoetherian := LocallyOfFiniteType.isLocallyNoetherian ((P¹).left ↘ Spec (.of ℂ))
      toCompactSpace := QuasiCompact.compactSpace_of_compactSpace ((P¹).left ↘ Spec (.of ℂ)) }
  obtain ⟨V, hV, g, hfac⟩ :=
    stableMapPoint_normalizedConstruction ℂ Y.over F.toStableMap.obj
  let := hV
  have hcompute := stableMapPoint_normalizedCompute Y.over F V hV g hfac
  have hfac' : stableMapPointNormalizedFactorization ℂ B.over n η V (fun v => g v ≫ f) := by
    obtain ⟨W,hW,e,he⟩ := (stableMapPointNormalizedFactorization_iff _ _ _ _ _ _).mp hfac
    refine (stableMapPointNormalizedFactorization_iff _ _ _ _ _ _).mpr ⟨W,hW,e,?_⟩
    intro v
    have hh : η.of.obj.map ≫ pullback.fst _ _ =
        ξ.of.obj.map ≫ pullback.fst _ _ ≫ f.left := (Category.assoc _ θ _).trans
          (congrArg (ξ.of.obj.map ≫ ·) hf)
    rw [Over.comp_left,he,hh]
    simp only [Category.assoc]
    rfl
  have hc' := (stableMapPoint_normalizedCompute B.over G V hV (fun v => g v ≫ f) hfac').1
  rw [← hc, ← hF, properNumericalCurvePushforward_mk]
  apply QuotientAddGroup.eq_iff_sub_mem.mpr
  refine AddSubgroup.mem_iInf.mpr fun L => ?_
  rw [AddMonoidHom.mem_ker,map_sub,sub_eq_zero]
  refine Eq.trans ?_ (oneCyclePairing_pushforward f.left f.w L
    (markedMapPointImageCycle Y.over.hom F.toStableMap.obj)).symm
  rw [hc',hcompute.1,map_sum,map_sum]
  exact Finset.sum_congr rfl fun v _ => (oneCyclePairing_imageCycle_comp Y B f L (g v)).symm

end HodgeAtoms
