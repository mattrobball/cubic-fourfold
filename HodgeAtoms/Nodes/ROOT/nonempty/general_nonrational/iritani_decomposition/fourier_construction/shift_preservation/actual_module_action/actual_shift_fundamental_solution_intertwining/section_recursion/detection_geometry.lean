module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.constant_family
import HodgeAtoms.Nodes.def.iritani.seidel_space.space.api
import HodgeAtoms.Nodes.def.iritani.seidel_space.variety_public.seidelVariety_nonempty_helpers.seidel_points
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_fixed_pointwise.projection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.fixed_point.api

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.seidelVariety_nonempty
public import HodgeAtoms.Nodes.«def».iritani.master_effective_ordinary_coordinate
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTargetMulAction
public import HodgeAtoms.Nodes.«def».iritani.master_section_and_maximal_component
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.component_support
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.pairing
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.classes
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.one_parameter
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_master_component
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.IsSectionClass
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.represented_stable_map_homology_classes
public import HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_action_public.degreeEvaluationOver
public import StacksFrontier.AlgebraicGeometry.Smooth.CotangentSheafScheme
public import TauCeti.AlgebraicGeometry.VectorBundle.FixedRank
public import TauCeti.AlgebraicGeometry.Cohomology.EulerCharacteristic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.constant_rigid
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.constant_section_h1
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.stable_degree_property.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.cycle_fiber_integral.stabilization_pullback_aux
import HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_action.api.degreeEvaluationOver_left
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.stack_acyclic_pushforward_base_change.scheme_case
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.smooth_projective_grothendieck_projective_compatibility

public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack MonoidalCategory CartesianMonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open scoped MonObj TensorProduct Manifold ContDiff BigOperators Classical

open Opposite

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false
set_option autoImplicit false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "T₁" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "P" => MvPolynomial Bool ℂ
local notation "A" => HomogeneousParameterLocalization ℂ

variable (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
  [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
  (r : ℕ) (hr : 2 ≤ r)
  (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
    (m : ℕ∞) = Order.coheight z ∧
    ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
  (g : degenerationGeometry X.over I
    ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)

local notation "W[" X ", " I "]" => masterEquivariantTarget X I
local notation "F[" X ", " I "]" => ComplexPoint (W[X, I]).over
local notation "D[" X ", " I "]" => effectiveNumericalCurveClasses (W[X, I]).structureMap
local notation "N₁[" X "]" => oneCycleGroup (X).left ⧸
  (⨅ L : InvertibleSheaf (X).left, (oneCyclePairing (X).hom L).ker)
local notation "L[" X ", " I "]" => LocalizedBorelLoopCohomology F[X, I] ℂ
local notation "Zc[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "Blc[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "Pt" => Spec (CommRingCat.of ℂ)
local notation "pt₀" => Over.mk (𝟙 Pt)
local notation "evAt[" Y ", " f ", " j "]" =>
  (f).toStableMap.obj.of.obj.ev (j) ≫ Limits.pullback.fst (Y).structureMap (𝟙 Pt)
local notation "Fc[" g ", " j "]" =>
  seidelMasterComponent g ((![MasterFixedComponent.X, .Z, .Xt] : Fin 3 → MasterFixedComponent) j)
attribute [local instance high] SubMulAction.mulAction

open AlgebraicGeometry.ComplexProjectiveSpace
local notation "P₁" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
theorem seidelDetectionGeometry (k : ℤ) (hk : k = -1 ∨ k = 1) (j : Fin 3) :
    letI := masterTargetModObj g
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    let E := seidelVarietyOf k W[X, I] (masterTarget_action_coordinates g)
    let sec : EquivariantNumericalCurveGroup (W[X, I]).over :=
      (masterCurveCoordinates X.over I r hr hcodim g).symm
        (masterSectionClass (![MasterFixedComponent.X, .Z, .Xt] j) k)
    ∀ ε : effectiveNumericalCurveClasses E.variety.structureMap, E.IsSectionClass ε sec →
    ∀ s ∈ representedStableMapHomologyClasses E.variety.over ε,
    ∀ (x : letI := degreeStableMapProperty_isClosed E.variety 2 s
        (degreeStableMapProperty E.variety 2 s).fullsubcategory.obj ⟨op (Over.mk (𝟙 S))⟩),
    ∀ p : ComplexPoint Fc[g,j].1,
      (degreeEvaluationOver E.variety 2 s pt₀ 0 x).left =
        (E.points (seidelFibreZero k F[X,I] (p ≫ Fc[g,j].2))).left →
      (degreeEvaluationOver E.variety 2 s pt₀ 1 x).left =
        (E.points (seidelFibreInfinity k F[X,I] (p ≫ Fc[g,j].2))).left →
      ∃ (c : P₁ ⟶ E.variety.over) (e : (P₁).left ≅ x.obj.of.obj.curve.total),
        (∀ v : SeidelVector, Point.map c (vectorToComplexPoint (n := 1) v.val v.property) =
          E.points (seidelMk k v (p ≫ Fc[g,j].2))) ∧
        e.hom ≫ x.obj.of.obj.curve.toBase = (P₁).hom ∧
        (∀ m, seidelConstantFamilyLine.marking m ≫ e.hom = x.obj.of.obj.curve.marking m) ∧
        c.left = e.hom ≫ x.obj.of.obj.map ≫ Limits.pullback.fst E.variety.structureMap (𝟙 S) ∧
        Mono x.obj.of.obj.map := by
  letI := masterTargetModObj g
  letI := masterTargetMulAction g
  letI := masterTarget_continuousSMul g
  intro E sec ε hε s hs x p hp0 hp1
  let : LocallyOfFiniteType (pt₀).hom := inferInstanceAs (LocallyOfFiniteType (𝟙 Pt))
  obtain ⟨hdeg, hstab⟩ := markedStableMapDegreeObjectProperty_prop_iff.mp x.property
  have : IsGrothendieckProjective E.variety.over.hom :=
    smoothProjectiveComplexVariety_isGrothendieckProjective E.variety
  let f : Stack.GenusZeroStableMap E.variety.over 2 s pt₀ :=
    ⟨⟨x.obj, hstab⟩, markedMapDegreeLocus_eq_univ_of_prop _ _ _ _ _ _ hdeg⟩
  rw [degreeEvaluationOver_left] at hp0 hp1
  have hev0 : evAt[E.variety, f, 0] =
      (E.points (seidelFibreZero k F[X, I] (p ≫ Fc[g, j].2))).left := by
    rw [← PrestableMap.marking_comp_map]
    exact hp0
  have hev1 : evAt[E.variety, f, 1] =
      (E.points (seidelFibreInfinity k F[X, I] (p ≫ Fc[g, j].2))).left := by
    rw [← PrestableMap.marking_comp_map]
    exact hp1
  obtain ⟨p', c, e, hc, hcmap, h0, -⟩ :=
    seidelConstantSection_rigid X I r hr hcodim g k hk j ε hε s hs f ⟨p, p, hev0, hev1⟩
  have heq : p' ≫ Fc[g,j].2 = p ≫ Fc[g,j].2 := by
    apply seidelFibreZero_injective k F[X,I]
    exact E.points.injective (Over.OverMorphism.ext (h0.symm.trans hev0))
  have hc0 (v : SeidelVector) : Point.map c (vectorToComplexPoint (n := 1) v.val v.property) =
      E.points (seidelMk k v (p ≫ Fc[g,j].2)) :=
    (hc v).trans (congrArg (fun y => E.points (seidelMk k v y)) heq)
  let a := (Over.forget S).mapIso e
  have : SmoothOfRelativeDimension 1 (P₁).hom := projective_space_smooth_relative_dimension 1
  have : Smooth (P₁).hom := SmoothOfRelativeDimension.smooth (n := 1) (f := (P₁).hom)
  have : IsProper (P₁).hom := ProjectiveSpace.toBaseProper (Fin 2) S
  obtain ⟨π,hπ⟩ := seidelAlgebraicProjection E
  have hπc : c ≫ π = 𝟙 P₁ := by
    apply SeidelVarietyHelpers.hom_ext_points
    intro y
    change Point.map (c ≫ π) y = Point.map (𝟙 P₁) y
    obtain ⟨⟨v,hv⟩,rfl⟩ := surjective_vectorToComplexPoint y
    erw [Point.map_comp_apply, hc0 ⟨v,hv⟩, hπ, E.points.symm_apply_apply, seidelProjection_mk,
      AlgebraicGeometry.Point.map_id]
    rfl
  let b := x.obj.of.obj.map ≫ Limits.pullback.fst E.variety.structureMap (𝟙 S)
  have hb : c.left = a.hom ≫ b := hcmap
  have hleft : c.left ≫ π.left = 𝟙 _ := congrArg Over.Hom.left hπc
  have : Mono b := by
    have h : b ≫ π.left ≫ a.hom = 𝟙 _ := by
      apply (cancel_epi a.hom).mp
      erw [← Category.assoc, ← hb, ← Category.assoc, hleft, Category.id_comp]
    exact mono_of_mono_fac h
  refine ⟨c,a,hc0,Over.w e.hom,?_,hb,mono_of_mono_fac (show x.obj.of.obj.map ≫
    Limits.pullback.fst E.variety.structureMap (𝟙 S) = b from rfl)⟩
  intro m
  apply (cancel_mono b).mp
  erw [Category.assoc, ← hb]
  fin_cases m
  · refine Eq.trans ?_ hp0.symm
    exact congrArg Over.Hom.left ((hc0 seidelZeroVector).trans
      (congrArg E.points (seidelFibreZero_apply k _ _)).symm)
  · refine Eq.trans ?_ hp1.symm
    exact congrArg Over.Hom.left ((hc0 seidelInfinityVector).trans
      (congrArg E.points (seidelFibreInfinity_apply k _ _)).symm)
end HodgeAtoms
