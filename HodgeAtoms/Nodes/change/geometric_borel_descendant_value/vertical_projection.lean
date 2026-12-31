module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.contracted_stable_map_point
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.integral_homology_and_kronecker_pairing_public.integralHomologyMap.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.stable_map_homology_class.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_part1_basic_geometry_nonconstant
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.stable_map_point_normalized_construction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.stable_map_point_normalized_compute
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.stable_map_point_normalized_factorization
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

/-- Numerical contraction of a represented effective class contracts its integral
homology class, by positivity on every component of the normalization. -/
theorem contracted_stable_map_integral_pushforward_zero
    (Y B : SmoothProjectiveComplexVariety) (f : Y.over ⟶ B.over) [IsProper f.left]
    (hbase : f.left ≫ B.structureMap = Y.structureMap)
    (L : TauCeti.AlgebraicGeometry.InvertibleSheaf B.scheme)
    (hL : HodgeAtoms.IsAmple B.scheme L)
    (d : effectiveNumericalCurveClasses Y.structureMap)
    (hd : properNumericalCurvePushforward f.left hbase d.val = 0)
    {β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)} :
    β ∈ representedStableMapHomologyClasses Y.over d →
    IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map f) β = 0 := by
  classical
  intro hβ
  let S := Spec (.of ℂ)
  let : LocallyOfFiniteType (Over.mk (𝟙 S)).hom :=
    inferInstanceAs (LocallyOfFiniteType (𝟙 S))
  have hmem := hβ
  obtain ⟨n, F, _⟩ := hmem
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
  have hcycle : markedMapPointImageCycle Y.over.hom F.toStableMap.obj =
      ∑ v : V, imageCycle (g v).left := hcompute.1
  have hpairY := oneCyclePairing_markedMapPointImageCycle_eq_zero Y B f hbase d hd L F hβ
  have hcomp_pair (v : V) :
      oneCyclePairing B.structureMap L (imageCycle (g v ≫ f).left) =
        oneCyclePairing Y.structureMap
          ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback f.left).obj L)
          (imageCycle (g v).left) := by
    exact (oneCyclePairing_imageCycle_comp Y B f L (g v)).symm
  have hsum :
      ∑ v : V, oneCyclePairing B.structureMap L (imageCycle (g v ≫ f).left) = 0 := by
    calc
      ∑ v : V, oneCyclePairing B.structureMap L (imageCycle (g v ≫ f).left)
          = ∑ v : V, oneCyclePairing Y.structureMap
              ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback f.left).obj L)
              (imageCycle (g v).left) := by
              exact Finset.sum_congr rfl (fun v _ => hcomp_pair v)
      _ = oneCyclePairing Y.structureMap
              ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback f.left).obj L)
              (∑ v : V, imageCycle (g v).left) := by
              rw [map_sum]
      _ = oneCyclePairing Y.structureMap
              ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback f.left).obj L)
              (markedMapPointImageCycle Y.over.hom F.toStableMap.obj) := by
              rw [hcycle]
      _ = 0 := hpairY
  have hnonneg (v : V) :
      0 ≤ oneCyclePairing B.structureMap L (imageCycle (g v ≫ f).left) := by
    simpa using (rationalCurveDegreeDichotomy B L hL (g v ≫ f)).1
  have hzero_v (v : V) :
      oneCyclePairing B.structureMap L (imageCycle (g v ≫ f).left) = 0 := by
    have hle : oneCyclePairing B.structureMap L (imageCycle (g v ≫ f).left) ≤
        ∑ u : V, oneCyclePairing B.structureMap L (imageCycle (g u ≫ f).left) := by
      refine Finset.single_le_sum (fun u _ => hnonneg u) (Finset.mem_univ v)
    rw [hsum] at hle
    have hge := hnonneg v
    omega
  have hz : stableMapHomologyClass B.over V (fun v => Point.continuousMap (g v ≫ f)) = 0 := by
    rw [stableMapHomologyClass_eq_sum_units]
    exact Finset.sum_eq_zero fun v _ =>
      (rationalCurveDegreeDichotomy B L hL (g v ≫ f)).2 (hzero_v v)
  obtain ⟨c₁, hc₁, h₁⟩ := stableMapHomologyClass_exists_fundamental Y.over V
    (fun v => Point.continuousMap (g v))
  obtain ⟨c₂, hc₂, h₂⟩ := stableMapHomologyClass_exists_fundamental B.over V
    (fun v => (Point.continuousMap f).comp (Point.continuousMap (g v)))
  have : SmoothOfRelativeDimension 1 (P¹).hom := projective_space_smooth_relative_dimension 1
  have : IsProjective (P¹).hom :=
    ⟨⟨{ ambientDimension := 1
        immersion := 𝟙 (P¹).left
        immersion_toBase := Category.id_comp _ }⟩⟩
  have : ConnectedSpace (P¹).left := projective_line_connected
  have hcc : c₂ = c₁ := (integral_complex_fundamental_class 1 P¹).unique hc₂ hc₁
  refine Eq.trans ?_ hz
  refine (IntegralKronecker.integralHomologyMap_apply 2 (complexAnalytification.map f) β).trans ?_
  change (((AlgebraicTopology.singularHomologyFunctor AddCommGrpCat 2).obj
      (AddCommGrpCat.of ℤ)).map (TopCat.ofHom (Point.continuousMap f))).hom β = stableMapHomologyClass B.over V
    (fun v => (Point.continuousMap f).comp (Point.continuousMap (g v)))
  rw [← hcompute.2, h₁, map_sum, h₂, hcc]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp [TopCat.ofHom_comp, Functor.map_comp]

end HodgeAtoms
