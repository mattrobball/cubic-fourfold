module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.contracted_stable_map
public import StacksFrontier.AlgebraicGeometry.ComponentDegreeReduction.IrreducibleComponentStalk
public import HodgeAtoms.Nodes.Concepts.stable_map_labelled_evaluation_mark
import HodgeAtoms.Nodes.Concepts.stable_map_labelled_evaluation_mark.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.total_curve_reduced
public import HodgeAtoms.Nodes.def.proper_numerical_curve_pushforward_public.properNumericalCurvePushforward
public import HodgeAtoms.Nodes.def.proper_numerical_curve_pushforward.api.properNumericalCurvePushforward_mk
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.bounded_degree_finiteness.rational_curve_degree_dichotomy
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.projective_line_is_curve
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.bounded_degree_finiteness.rational_curve_nonconstant_positive_pairing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.represented_stable_map_homology_classes.at_arity.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.stable_map_point_normalized_construction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.stable_map_point_normalized_compute
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.finite_normalization_geometry.component_bijection
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting_private.helpers_0
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.stable_map_point_normalized_factorization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.stable_map_point_normalized_factorization.api
public import HodgeAtoms.Nodes.def.stack_layer.users.concepts.genus_zero_stable_map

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

/-- Pairing with the image cycle of a map from the projective line is invariant under composing
with a morphism of projective varieties, by the projection formula for Euler degrees. -/
theorem oneCyclePairing_imageCycle_comp
    (Y B : SmoothProjectiveComplexVariety) (f : Y.over ⟶ B.over)
    (L : TauCeti.AlgebraicGeometry.InvertibleSheaf B.scheme)
    (g : P¹ ⟶ Y.over) :
    letI : (P¹).left.Over (Spec (.of ℂ)) := ⟨(P¹).hom⟩
    letI : (P¹).left.IsCurveOver ℂ := HodgeAtoms.projectiveLine_isCurveOver
    letI : IsProper ((P¹).left ↘ Spec (.of ℂ)) := inferInstance
    letI : LocallyOfFiniteType ((P¹).left ↘ Spec (.of ℂ)) := inferInstance
    letI : QuasiCompact ((P¹).left ↘ Spec (.of ℂ)) := inferInstance
    letI : IsNoetherian (P¹).left :=
      { toIsLocallyNoetherian := LocallyOfFiniteType.isLocallyNoetherian ((P¹).left ↘ Spec (.of ℂ))
        toCompactSpace := QuasiCompact.compactSpace_of_compactSpace ((P¹).left ↘ Spec (.of ℂ)) }
    letI : Y.scheme.Over (Spec (.of ℂ)) := ⟨Y.structureMap⟩
    letI : B.scheme.Over (Spec (.of ℂ)) := ⟨B.structureMap⟩
    oneCyclePairing Y.structureMap
        ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback f.left).obj L)
        (imageCycle g.left) =
      oneCyclePairing B.structureMap L (imageCycle (g ≫ f).left) := by
  classical
  letI : (P¹).left.Over (Spec (.of ℂ)) := ⟨(P¹).hom⟩
  letI : (P¹).left.IsCurveOver ℂ := HodgeAtoms.projectiveLine_isCurveOver
  letI : IsProper ((P¹).left ↘ Spec (.of ℂ)) := inferInstance
  letI : LocallyOfFiniteType ((P¹).left ↘ Spec (.of ℂ)) := inferInstance
  letI : QuasiCompact ((P¹).left ↘ Spec (.of ℂ)) := inferInstance
  letI : IsNoetherian (P¹).left :=
    { toIsLocallyNoetherian := LocallyOfFiniteType.isLocallyNoetherian ((P¹).left ↘ Spec (.of ℂ))
      toCompactSpace := QuasiCompact.compactSpace_of_compactSpace ((P¹).left ↘ Spec (.of ℂ)) }
  letI : Y.scheme.Over (Spec (.of ℂ)) := ⟨Y.structureMap⟩
  letI : B.scheme.Over (Spec (.of ℂ)) := ⟨B.structureMap⟩
  have hY : IsProper (Y.scheme ↘ Spec (.of ℂ)) := inferInstanceAs (IsProper Y.structureMap)
  have hB : IsProper (B.scheme ↘ Spec (.of ℂ)) := inferInstanceAs (IsProper B.structureMap)
  change oneCyclePairing (Y.scheme ↘ Spec (.of ℂ))
      ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback f.left).obj L)
      (imageCycle g.left) =
    oneCyclePairing (B.scheme ↘ Spec (.of ℂ)) L (imageCycle (g ≫ f).left)
  have hgw : g.left ≫ (Y.scheme ↘ Spec (.of ℂ)) = (P¹).left ↘ Spec (.of ℂ) := g.w
  have hgfw : (g ≫ f).left ≫ (B.scheme ↘ Spec (.of ℂ)) =
      (P¹).left ↘ Spec (.of ℂ) := (g ≫ f).w
  rw [curveImageCyclePairing (P¹).left Y.scheme g.left hgw
      ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback f.left).obj L),
    curveImageCyclePairing (P¹).left B.scheme (g ≫ f).left hgfw L]
  exact eulerDegree_pullback_comp g.left f.left L

/-- A stable map whose homology class is represented in a numerical fibre has that numerical
class, expressed by the class of its marked-point image cycle. -/
theorem quotient_mk_markedMapPointImageCycle_eq
    (Y : SmoothProjectiveComplexVariety) (d : effectiveNumericalCurveClasses Y.structureMap)
    {n : ℕ} {β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)} :
    let S := Spec (.of ℂ)
    letI : LocallyOfFiniteType (Over.mk (𝟙 S)).hom :=
      inferInstanceAs (LocallyOfFiniteType (𝟙 S))
    ∀ (F : Stack.GenusZeroStableMap Y.over n β (Over.mk (𝟙 S))),
      β ∈ representedStableMapHomologyClasses Y.over d →
      QuotientAddGroup.mk (markedMapPointImageCycle Y.over.hom F.toStableMap.obj) = d.val := by
  classical
  intro S F hβ
  letI : LocallyOfFiniteType (Over.mk (𝟙 S)).hom :=
    inferInstanceAs (LocallyOfFiniteType (𝟙 S))
  obtain ⟨m, G, hG⟩ := hβ
  have hnum : ∀ (k : ℕ) (H : Stack.GenusZeroStableMap Y.over k β (Over.mk (𝟙 S))),
      letI : TauCeti.AlgebraicGeometry.PrestableFamily
          (H.toStableMap.obj.of.obj.curve.toBase) :=
        H.toStableMap.obj.of.obj.curve.prestableFamily
      letI : IsNoetherian (H.toStableMap.obj.of.obj.curve.total) :=
        @TauCeti.AlgebraicGeometry.isNoetherian_of_finiteType _ _
          H.toStableMap.obj.of.obj.curve.toBase _ _
          (inferInstanceAs (IsNoetherian S))
      numericalCurveClassOfMap Y.structureMap
        (H.toStableMap.obj.of.obj.map ≫ Limits.pullback.fst Y.structureMap
          (𝟙 S)) =
        QuotientAddGroup.mk (markedMapPointImageCycle Y.over.hom H.toStableMap.obj) := by
    intro k H
    rfl
  have heq := stableMap_point_numericalClass_eq_of_same_homology Y n m β F G
  exact (hnum n F).symm.trans (heq.trans ((hnum m G).trans hG))
/-- If the numerical class of a stable map is contracted by a morphism `f`, then the image cycle
of the stable map pairs to zero with every line bundle pulled back from the target of `f`. -/
theorem oneCyclePairing_markedMapPointImageCycle_eq_zero
    (Y B : SmoothProjectiveComplexVariety) (f : Y.over ⟶ B.over) [IsProper f.left]
    (hbase : f.left ≫ B.structureMap = Y.structureMap)
    (d : effectiveNumericalCurveClasses Y.structureMap)
    (hd : properNumericalCurvePushforward f.left hbase d.val = 0)
    (L : TauCeti.AlgebraicGeometry.InvertibleSheaf B.scheme)
    {n : ℕ} {β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)} :
    let S := Spec (.of ℂ)
    letI : LocallyOfFiniteType (Over.mk (𝟙 S)).hom :=
      inferInstanceAs (LocallyOfFiniteType (𝟙 S))
    ∀ (F : Stack.GenusZeroStableMap Y.over n β (Over.mk (𝟙 S))),
      β ∈ representedStableMapHomologyClasses Y.over d →
      letI : Y.scheme.Over (Spec (.of ℂ)) := ⟨Y.structureMap⟩
      letI : B.scheme.Over (Spec (.of ℂ)) := ⟨B.structureMap⟩
      oneCyclePairing Y.structureMap
        ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback f.left).obj L)
        (markedMapPointImageCycle Y.over.hom F.toStableMap.obj) = 0 := by
  classical
  intro S F hβ
  letI : LocallyOfFiniteType (Over.mk (𝟙 S)).hom :=
    inferInstanceAs (LocallyOfFiniteType (𝟙 S))
  letI : Y.scheme.Over (Spec (.of ℂ)) := ⟨Y.structureMap⟩
  letI : B.scheme.Over (Spec (.of ℂ)) := ⟨B.structureMap⟩
  have hq : QuotientAddGroup.mk (markedMapPointImageCycle Y.over.hom F.toStableMap.obj) =
      d.val := quotient_mk_markedMapPointImageCycle_eq Y d F hβ
  have hqpush := congrArg (fun x => properNumericalCurvePushforward f.left hbase x) hq
  let K : AddSubgroup (oneCycleGroup B.scheme) :=
    ⨅ L : TauCeti.AlgebraicGeometry.InvertibleSheaf B.scheme,
      (oneCyclePairing B.structureMap L).ker
  have hcyclezero :
      QuotientAddGroup.mk (s := K)
        (⟨AlgebraicCycle.map f.left (fun x : Y.scheme => Order.height x)
            (fun y : B.scheme => Order.height y)
            (markedMapPointImageCycle Y.over.hom F.toStableMap.obj).1,
          properCycleMap_support f.left hbase
            (markedMapPointImageCycle Y.over.hom F.toStableMap.obj)⟩ :
          oneCycleGroup B.scheme) = 0 := by
    rw [properNumericalCurvePushforward_mk] at hqpush
    exact hqpush.trans hd
  have hmem :
      (⟨AlgebraicCycle.map f.left (fun x : Y.scheme => Order.height x)
          (fun y : B.scheme => Order.height y)
          (markedMapPointImageCycle Y.over.hom F.toStableMap.obj).1,
        properCycleMap_support f.left hbase
          (markedMapPointImageCycle Y.over.hom F.toStableMap.obj)⟩ :
        oneCycleGroup B.scheme) ∈ K :=
    (QuotientAddGroup.eq_zero_iff (N := K) _).mp hcyclezero
  have hpairB :
      oneCyclePairing B.structureMap L
        (⟨AlgebraicCycle.map f.left (fun x : Y.scheme => Order.height x)
          (fun y : B.scheme => Order.height y)
          (markedMapPointImageCycle Y.over.hom F.toStableMap.obj).1,
        properCycleMap_support f.left hbase
          (markedMapPointImageCycle Y.over.hom F.toStableMap.obj)⟩ :
          oneCycleGroup B.scheme) = 0 := by
    have hL := AddSubgroup.mem_iInf.mp hmem L
    simpa [AddMonoidHom.mem_ker] using hL
  have hproj := (oneCyclePairing_pushforward f.left hbase L
    (markedMapPointImageCycle Y.over.hom F.toStableMap.obj)).symm
  exact hproj.trans hpairB


/-- A map from the projective line over `ℂ` to a smooth projective variety whose image cycle
pairs to zero with an ample line bundle is constant, and its image point is closed. -/
theorem projectiveLine_map_constant_of_pairing_eq_zero
    (B : SmoothProjectiveComplexVariety)
    (L : TauCeti.AlgebraicGeometry.InvertibleSheaf B.scheme)
    (hL : HodgeAtoms.IsAmple B.scheme L)
    (h : P¹ ⟶ B.over)
    (hzero : letI : (P¹).left.Over (Spec (.of ℂ)) := ⟨(P¹).hom⟩
      letI : (P¹).left.IsCurveOver ℂ := HodgeAtoms.projectiveLine_isCurveOver
      letI : IsProper ((P¹).left ↘ Spec (.of ℂ)) := inferInstance
      letI : LocallyOfFiniteType ((P¹).left ↘ Spec (.of ℂ)) := inferInstance
      letI : QuasiCompact ((P¹).left ↘ Spec (.of ℂ)) := inferInstance
      letI : IsNoetherian (P¹).left :=
        { toIsLocallyNoetherian :=
            LocallyOfFiniteType.isLocallyNoetherian ((P¹).left ↘ Spec (.of ℂ))
          toCompactSpace :=
            QuasiCompact.compactSpace_of_compactSpace ((P¹).left ↘ Spec (.of ℂ)) }
      letI : B.scheme.Over (Spec (.of ℂ)) := ⟨B.structureMap⟩
      oneCyclePairing B.structureMap L (imageCycle h.left) = 0) :
    ∃ y : B.scheme, Set.range h.left = {y} ∧ IsClosed ({y} : Set B.scheme) := by
  classical
  letI : (P¹).left.Over (Spec (.of ℂ)) := ⟨(P¹).hom⟩
  letI : (P¹).left.IsCurveOver ℂ := HodgeAtoms.projectiveLine_isCurveOver
  letI : IsProper ((P¹).left ↘ Spec (.of ℂ)) := inferInstance
  letI : LocallyOfFiniteType ((P¹).left ↘ Spec (.of ℂ)) := inferInstance
  letI : QuasiCompact ((P¹).left ↘ Spec (.of ℂ)) := inferInstance
  letI : IsNoetherian (P¹).left :=
    { toIsLocallyNoetherian := LocallyOfFiniteType.isLocallyNoetherian ((P¹).left ↘ Spec (.of ℂ))
      toCompactSpace := QuasiCompact.compactSpace_of_compactSpace ((P¹).left ↘ Spec (.of ℂ)) }
  letI : B.scheme.Over (Spec (.of ℂ)) := ⟨B.structureMap⟩
  have hle0 : ¬ 0 < oneCyclePairing B.structureMap L (imageCycle h.left) := by
    rw [hzero]; exact lt_irrefl 0
  have hconst : ∃ y : B.scheme, ∀ x : (P¹).left, h.left x = y := by
    by_contra hnc
    exact hle0 (rationalCurveNonconstantPositivePairing B L hL P¹
      HodgeAtoms.projectiveLine_isCurveOver (g := h) hnc)
  obtain ⟨y, hy⟩ := hconst
  have hrange : Set.range h.left = {y} := by
    ext z
    simp only [Set.mem_range, Set.mem_singleton_iff]
    constructor
    · rintro ⟨x, rfl⟩; exact hy x
    · rintro rfl; exact ⟨genericPoint (P¹).left, hy _⟩
  haveI : IsProper (B.scheme ↘ Spec (.of ℂ)) := inferInstanceAs (IsProper B.structureMap)
  haveI : IsSeparated (B.scheme ↘ Spec (.of ℂ)) := inferInstance
  haveI : IsProper (h.left ≫ (B.scheme ↘ Spec (.of ℂ))) := by
    have hbase : h.left ≫ (B.scheme ↘ Spec (.of ℂ)) = (P¹).left ↘ Spec (.of ℂ) := h.w
    rw [hbase]
    infer_instance
  haveI : IsProper h.left := IsProper.of_comp h.left (B.scheme ↘ Spec (.of ℂ))
  obtain ⟨x0, -, hx0⟩ := IsClosed.exists_closed_singleton
    (S := (Set.univ : Set (P¹).left)) isClosed_univ
    ⟨genericPoint (P¹).left, trivial⟩
  have himg : IsClosed (h.left '' ({x0} : Set (P¹).left)) :=
    h.left.isClosedMap _ hx0
  have hset : h.left '' ({x0} : Set (P¹).left) = {y} := by
    simp [Set.image_singleton, hy x0]
  rw [hset] at himg
  exact ⟨y, hrange, himg⟩

end HodgeAtoms
