module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.contracted_stable_map_point
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.contracted_stable_map_scheme
public import StacksFrontier.AlgebraicGeometry.ComponentDegreeReduction.IrreducibleComponentStalk
public import HodgeAtoms.Nodes.Concepts.stable_map_labelled_evaluation_mark
import HodgeAtoms.Nodes.Concepts.stable_map_labelled_evaluation_mark.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.total_curve_reduced
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.finite_normalization_geometry.component_bijection
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting_private.helpers_0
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

/-- For a contracted numerical class, the images under `f` of all marked points of any pointed
stable map in that class agree. -/
theorem contracted_stable_map_markedMapMark_eq
    (Y B : SmoothProjectiveComplexVariety) (f : Y.over ⟶ B.over) [IsProper f.left]
    (hbase : f.left ≫ B.structureMap = Y.structureMap)
    (L : TauCeti.AlgebraicGeometry.InvertibleSheaf B.scheme)
    (hL : HodgeAtoms.IsAmple B.scheme L)
    (n : ℕ) (d : effectiveNumericalCurveClasses Y.structureMap)
    (hd : properNumericalCurvePushforward f.left hbase d.val = 0)
    {β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)} :
    let S := Spec (.of ℂ)
    letI : LocallyOfFiniteType (Over.mk (𝟙 S)).hom :=
      inferInstanceAs (LocallyOfFiniteType (𝟙 S))
    ∀ (F : Stack.GenusZeroStableMap Y.over n β (Over.mk (𝟙 S))),
      β ∈ representedStableMapHomologyClasses Y.over d →
      letI : Y.scheme.Over (Spec (.of ℂ)) := ⟨Y.structureMap⟩
      letI : B.scheme.Over (Spec (.of ℂ)) := ⟨B.structureMap⟩
      ∀ i j : Fin n,
        markedMapMark n i F.toStableMap.obj ≫ f =
          markedMapMark n j F.toStableMap.obj ≫ f := by
  classical
  intro S F hβ i j
  letI : LocallyOfFiniteType (Over.mk (𝟙 S)).hom :=
    inferInstanceAs (LocallyOfFiniteType (𝟙 S))
  letI : Y.scheme.Over (Spec (.of ℂ)) := ⟨Y.structureMap⟩
  letI : B.scheme.Over (Spec (.of ℂ)) := ⟨B.structureMap⟩
  letI : (P¹).left.Over (Spec (.of ℂ)) := ⟨(P¹).hom⟩
  letI : (P¹).left.IsCurveOver ℂ := HodgeAtoms.projectiveLine_isCurveOver
  letI : IsProper ((P¹).left ↘ Spec (.of ℂ)) := inferInstance
  letI : LocallyOfFiniteType ((P¹).left ↘ Spec (.of ℂ)) := inferInstance
  letI : QuasiCompact ((P¹).left ↘ Spec (.of ℂ)) := inferInstance
  letI : IsNoetherian (P¹).left :=
    { toIsLocallyNoetherian := LocallyOfFiniteType.isLocallyNoetherian ((P¹).left ↘ Spec (.of ℂ))
      toCompactSpace := QuasiCompact.compactSpace_of_compactSpace ((P¹).left ↘ Spec (.of ℂ)) }
  obtain ⟨V, hV, g, hfac⟩ :=
    stableMapPoint_normalizedConstruction ℂ Y.over F.toStableMap.obj
  letI := hV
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
  have hconst_v (v : V) :
      ∃ y : B.scheme, Set.range (g v ≫ f).left = {y} ∧ IsClosed ({y} : Set B.scheme) := by
    refine projectiveLine_map_constant_of_pairing_eq_zero B L hL (g v ≫ f) ?_
    simpa using hzero_v v
  let C : Scheme.{0} := (Over.mk F.toStableMap.obj.of.obj.curve.toBase).left
  let rho : C ⟶ S := F.toStableMap.obj.of.obj.curve.toBase
  haveI : TauCeti.AlgebraicGeometry.PrestableFamily rho :=
    F.toStableMap.obj.of.obj.curve.prestableFamily
  haveI : IsIntegral S := inferInstance
  haveI : IsReduced C := HodgeAtoms.isReduced_total_of_prestableFamily rho
  haveI : IsLocallyNoetherian S := inferInstance
  haveI : IsNoetherian C :=
    @TauCeti.AlgebraicGeometry.isNoetherian_of_finiteType _ _ rho _ _
      (inferInstanceAs (IsNoetherian S))
  let gN : (∐ fun E : irreducibleComponents C => Spec (C.residueField E.property.1.genericPoint)) ⟶ C :=
    Limits.Sigma.desc fun E : irreducibleComponents C =>
      C.fromSpecResidueField E.property.1.genericPoint
  have hinst := Stack.markedMapFibreNodalAndNormalizationComponents ℂ Y.over.hom n F.toStableMap.obj
  haveI : ConnectedSpace C := hinst.2.1
  letI : QuasiCompact gN := hinst.2.2.2.2.1
  letI : QuasiSeparated gN := hinst.2.2.2.2.2.1
  let N : Scheme.{0} := Scheme.Hom.normalization gN
  letI : IsNoetherian N :=
    hinst.2.2.2.2.2.2.1 hinst.2.2.2.2.1 hinst.2.2.2.2.2.1
  let nu : N ⟶ C := Scheme.Hom.fromNormalization gN
  have hbij := normalization_component_bijection ℂ C rho
  dsimp only at hbij
  have hbij' : Set.BijOn (fun Z : Set N => closure (nu '' Z))
      (irreducibleComponents N) (irreducibleComponents C) := hbij
  have hfac' := (stableMapPointNormalizedFactorization_iff ℂ Y.over n F.toStableMap.obj V g).mp hfac
  dsimp only at hfac'
  obtain ⟨W, hWbij, e, hgf⟩ := hfac'
  let φmap : C ⟶ Y.scheme :=
    F.toStableMap.obj.of.obj.map ≫ Limits.pullback.fst Y.over.hom (𝟙 S)
  let hmap : C ⟶ B.scheme := φmap ≫ f.left
  choose yv hyv using hconst_v
  have hyval (v : V) : ∀ x : (P¹).left, (g v ≫ f).left x = yv v := by
    intro x
    have hx : (g v ≫ f).left x ∈ Set.range (g v ≫ f).left := ⟨x, rfl⟩
    rw [(hyv v).1] at hx
    exact hx
  have hfactor_left (v : V) :
      (g v).left = (e v).inv.left ≫
        (N.irreducibleComponentι (W v).1 (W v).2 ≫ nu) ≫ φmap := by
    simpa only [φmap, C, N, nu, gN] using hgf v
  have hcomp_const (v : V) {x : N} (hx : x ∈ (W v).1) : hmap (nu x) = yv v := by
    rw [← Stacks.AlgebraicGeometry.range_irreducibleComponentι N (W v).1 (W v).2] at hx
    obtain ⟨y, rfl⟩ := hx
    refine scheme_map_nu_iota_eq_of_iso
      (F.toStableMap.obj.of.obj.curve.toBase) (P¹).hom f.left φmap nu
      (N.irreducibleComponentι (W v).1 (W v).2) (e v) (g v).left (hfactor_left v)
      hmap rfl (yv v) ?_ y
    intro z
    exact hyval v z
  have hclosed_fiber (v : V) :
      closure (nu '' ((W v).1 : Set N)) ⊆ hmap ⁻¹' {yv v} := by
    apply closure_minimal
    · rintro z ⟨x, hx, rfl⟩
      exact hcomp_const v hx
    · exact (hyv v).2.preimage hmap.continuous
  have hcomponent_mem (v : V) :
      closure (nu '' ((W v).1 : Set N)) ∈ irreducibleComponents C :=
    hbij'.1 (W v).2
  have hcover_mem (x : C) : ∃ u : V, hmap x = yv u := by
    let E : Set C := irreducibleComponent x
    have hE : E ∈ irreducibleComponents C := irreducibleComponent_mem_irreducibleComponents x
    obtain ⟨W0, hW0, hEq⟩ := hbij'.2.2 hE
    obtain ⟨u, hu⟩ := hWbij.2 ⟨W0, hW0⟩
    refine ⟨u, ?_⟩
    have hxE : x ∈ closure (nu '' ((W u).1 : Set N)) := by
      rw [hu]
      change x ∈ (fun Z : Set N => closure (nu '' Z)) W0
      rw [hEq]
      exact mem_irreducibleComponent
    have hfx := hclosed_fiber u hxE
    exact hfx
  have hconst_all (v w : V) : yv v = yv w := by
    refine eq_of_finite_closed_cover_connected (C := C) (B := B.scheme) hmap hmap.continuous
      yv (fun u => (hyv u).2) hcover_mem ?_ v w
    intro u
    obtain ⟨x, hx⟩ := (W u).2.1.nonempty
    exact ⟨nu x, hcomp_const u hx⟩
  obtain ⟨x0⟩ := (inferInstance : Nonempty C)
  obtain ⟨u0, -⟩ := hcover_mem x0
  let y0 : B.scheme := yv u0
  have hmap_const (x : C) : hmap x = y0 := by
    obtain ⟨u, hu⟩ := hcover_mem x
    rw [hu, hconst_all u u0]
  have hmark_eq (k : Fin n) :
      (markedMapMark n k F.toStableMap.obj ≫ f).left (IsLocalRing.closedPoint ℂ) = y0 := by
    have hk : (markedMapMark n k F.toStableMap.obj ≫ f).left (IsLocalRing.closedPoint ℂ) =
        hmap ((F.toStableMap.obj.of.obj.curve.marking k) (IsLocalRing.closedPoint ℂ)) := by
      have h1 : Over.Hom.left (markedMapMark n k F.toStableMap.obj) =
          F.toStableMap.obj.of.obj.curve.marking k ≫ F.toStableMap.obj.of.obj.map ≫
            Limits.pullback.fst Y.over.hom (𝟙 S) := markedMapMark_left n k F.toStableMap.obj
      have hmap_unfold : hmap = φmap ≫ f.left := rfl
      have hφmap_unfold :
          φmap = F.toStableMap.obj.of.obj.map ≫ Limits.pullback.fst Y.over.hom (𝟙 S) := rfl
      rw [Over.comp_left, h1, hmap_unfold, hφmap_unfold]
      exact (Scheme.Hom.comp_apply _ _ _).trans
        ((Scheme.Hom.comp_apply _ _ _).trans (Scheme.Hom.comp_apply _ _ _))
    rw [hk, hmap_const]
  apply Over.OverMorphism.ext
  let pi : {p : Spec (.of ℂ) ⟶ B.scheme // p ≫ B.structureMap = 𝟙 (Spec (.of ℂ))} :=
    ⟨(markedMapMark n i F.toStableMap.obj ≫ f).left,
      (markedMapMark n i F.toStableMap.obj ≫ f).w⟩
  let pj : {p : Spec (.of ℂ) ⟶ B.scheme // p ≫ B.structureMap = 𝟙 (Spec (.of ℂ))} :=
    ⟨(markedMapMark n j F.toStableMap.obj ≫ f).left,
      (markedMapMark n j F.toStableMap.obj ≫ f).w⟩
  have hp : pi = pj := by
    apply (AlgebraicGeometry.pointEquivClosedPoint B.structureMap).injective
    apply Subtype.ext
    change pi.1 (IsLocalRing.closedPoint ℂ) = pj.1 (IsLocalRing.closedPoint ℂ)
    exact (hmark_eq i).trans (hmark_eq j).symm
  exact congrArg Subtype.val hp

end HodgeAtoms
