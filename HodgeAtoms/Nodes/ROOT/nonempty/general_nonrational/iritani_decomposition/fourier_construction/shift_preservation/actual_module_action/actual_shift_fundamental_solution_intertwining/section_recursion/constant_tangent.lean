module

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

/-- The tangent bundle of the Seidel variety, pulled back along a stable map in the class of the
constant sections over a fixed component with both ends on that component, has no first
cohomology. -/
@[blueprint "HodgeAtoms.seidelConstantSection_tangent_vanish"]
theorem seidelConstantSection_tangent_vanish (k : ℤ) (hk : k = -1 ∨ k = 1) (j : Fin 3) :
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
      (∃ p q : ComplexPoint Fc[g, j].1,
        (degreeEvaluationOver E.variety 2 s (Over.mk (𝟙 S)) 0 x).left =
          (E.points (seidelFibreZero k F[X, I] (p ≫ Fc[g, j].2))).left ∧
        (degreeEvaluationOver E.variety 2 s (Over.mk (𝟙 S)) 1 x).left =
          (E.points (seidelFibreInfinity k F[X, I] (q ≫ Fc[g, j].2))).left) →
      ∀ Tan : FiniteLocallyFreeSheaf E.variety.scheme,
      Nonempty (Tan.dual.obj ≅ Stacks.Smooth.cotangentSheaf E.variety.structureMap) →
      Subsingleton (Scheme.Modules.Cohomology ((Scheme.Modules.pullback
        (x.obj.of.obj.map ≫ Limits.pullback.fst E.variety.structureMap (𝟙 S))).obj Tan.obj) 1) := by
  letI := masterTargetModObj g
  letI := masterTargetMulAction g
  letI := masterTarget_continuousSMul g
  intro E sec ε hε s hs x hev Tan hTan
  letI : LocallyOfFiniteType (pt₀).hom := inferInstanceAs (LocallyOfFiniteType (𝟙 Pt))
  obtain ⟨hdeg, hstab⟩ := markedStableMapDegreeObjectProperty_prop_iff.mp x.property
  haveI : IsGrothendieckProjective E.variety.over.hom :=
    smoothProjectiveComplexVariety_isGrothendieckProjective E.variety
  let f : Stack.GenusZeroStableMap E.variety.over 2 s pt₀ :=
    ⟨⟨x.obj, hstab⟩, markedMapDegreeLocus_eq_univ_of_prop _ _ _ _ _ _ hdeg⟩
  obtain ⟨p, q, hp0, hp1⟩ := hev
  rw [degreeEvaluationOver_left] at hp0 hp1
  have hev0 : evAt[E.variety, f, 0] =
      (E.points (seidelFibreZero k F[X, I] (p ≫ Fc[g, j].2))).left := by
    rw [← PrestableMap.marking_comp_map]
    exact hp0
  have hev1 : evAt[E.variety, f, 1] =
      (E.points (seidelFibreInfinity k F[X, I] (q ≫ Fc[g, j].2))).left := by
    rw [← PrestableMap.marking_comp_map]
    exact hp1
  obtain ⟨p₀, c, e, hc, hcmap, -, -⟩ :=
    seidelConstantSection_rigid X I r hr hcodim g k hk j ε hε s hs f ⟨p, q, hev0, hev1⟩
  have hC : Subsingleton (Scheme.Modules.Cohomology
      ((Scheme.Modules.pullback c.left).obj Tan.obj) 1) :=
    seidelConstantSection_sectionH1 X I r hr hcodim g k hk j p₀ c hc Tan hTan
  have htransfer : Subsingleton (Scheme.Modules.Cohomology
      ((Scheme.Modules.pullback ((Over.forget S).mapIso e.symm).hom).obj
        ((Scheme.Modules.pullback c.left).obj Tan.obj)) 1) :=
    subsingleton_cohomology_pullback_schemeIso ((Over.forget S).mapIso e.symm) _ 1 hC
  have hid : e.symm.hom.left ≫ e.hom.left = 𝟙 _ := by
    simp [← Over.comp_left]
  have hcomp : e.symm.hom.left ≫ Over.Hom.left c =
      f.toStableMap.obj.of.obj.map ≫
        Limits.pullback.fst
          (seidelVarietyOf k W[X, I] (masterTarget_action_coordinates g)).variety.structureMap
          (𝟙 S) := by
    calc e.symm.hom.left ≫ Over.Hom.left c
        = (e.symm.hom.left ≫ e.hom.left) ≫
            (f.toStableMap.obj.of.obj.map ≫
              Limits.pullback.fst
                (seidelVarietyOf k W[X, I] (masterTarget_action_coordinates g)).variety.structureMap
                (𝟙 S)) := by
          simp only [hcmap, Category.assoc]
      _ = f.toStableMap.obj.of.obj.map ≫
            Limits.pullback.fst
              (seidelVarietyOf k W[X, I] (masterTarget_action_coordinates g)).variety.structureMap
              (𝟙 S) := by
          rw [hid, Category.id_comp]
  refine (Scheme.Modules.subsingleton_cohomology_congr ?_ 1).mp htransfer
  exact ((Scheme.Modules.pullbackComp _ _).app Tan.obj).trans
    ((Scheme.Modules.pullbackCongr hcomp).app Tan.obj)

end HodgeAtoms
