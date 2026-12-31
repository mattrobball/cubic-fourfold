module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Projective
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

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.component_weights
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.constant_vertical
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.point_section_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.projective_line_tangent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.tangent_exists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.tangent_extension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.seidel_point_projection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.point_variety.api
import TauCeti.AlgebraicGeometry.Cohomology.Biproduct
import TauCeti.AlgebraicGeometry.Cohomology.LongExactSequence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid.projective_line_example.o1_euler_degree

public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack MonoidalCategory CartesianMonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open AlgebraicGeometry.ComplexProjectiveSpace
open Opposite
open scoped MonObj TensorProduct Manifold ContDiff BigOperators Classical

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
local notation "P₁" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
attribute [local instance high] SubMulAction.mulAction

attribute [local instance] ULift.algebra'
include r hr hcodim in
/-- The tangent bundle of the Seidel variety, pulled back along the constant section over a point of
a fixed component, has no first cohomology. -/
@[blueprint "HodgeAtoms.seidelConstantSection_sectionH1"]
theorem seidelConstantSection_sectionH1 (k : ℤ) (hk : k = -1 ∨ k = 1) (j : Fin 3) :
    letI := masterTargetModObj g
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    let E := seidelVarietyOf k W[X, I] (masterTarget_action_coordinates g)
    ∀ (p : ComplexPoint Fc[g, j].1) (c : P₁ ⟶ E.variety.over),
      (∀ v : SeidelVector, Point.map c (vectorToComplexPoint (n := 1) v.val v.property) =
        E.points (seidelMk k v (p ≫ Fc[g, j].2))) →
      ∀ Tan : FiniteLocallyFreeSheaf E.variety.scheme,
      Nonempty (Tan.dual.obj ≅ Stacks.Smooth.cotangentSheaf E.variety.structureMap) →
      Subsingleton (Scheme.Modules.Cohomology
        ((Scheme.Modules.pullback c.left).obj Tan.obj) 1) := by
  let _ := masterTargetModObj g
  let _ := masterTargetMulAction g
  let _ := masterTarget_continuousSMul g
  let _ := pointVarietyAction
  let : ModObj (T₁).X pointVariety.over := pointVarietyModObj
  let : ContinuousSMul ℂˣ (ComplexPoint pointVariety.over) :=
    ⟨continuous_snd⟩
  have : Subsingleton (ComplexPoint pointVariety.over) := pointVariety_complexPoint_subsingleton
  intro E p c hc Tan hTan
  let E₀ := seidelVarietyOf k pointVariety (fun g x => Subsingleton.elim _ _)
  obtain ⟨f, hfs, -, hf⟩ := E.exists_pointProjection E₀
  have hc₀ : ∀ v : SeidelVector,
      Point.map (c ≫ f) (vectorToComplexPoint (n := 1) v.val v.property) =
        E₀.points (seidelMk k v pointVarietyPoint) := by
    intro v
    rw [Point.map_comp_apply, hc v]
    exact hf v _
  have hiso : IsIso (c ≫ f) := seidelPoint_section_isIso k E₀ (c ≫ f) hc₀
  have : Smooth E₀.variety.structureMap := E₀.variety.smooth
  obtain ⟨Tv, hTv⟩ := exists_dual_iso_cotangentSheaf f.left
  obtain ⟨TB, hTB⟩ := exists_dual_iso_cotangentSheaf E₀.variety.structureMap
  have hw : f.left ≫ E₀.variety.structureMap = E.variety.structureMap := Over.w f
  obtain ⟨Sc, hS, ⟨i₁⟩, ⟨i₂⟩, ⟨i₃⟩⟩ := exists_pullback_tangent_shortExact f.left
    E₀.variety.structureMap c.left Tv Tan TB hTv (by rw [hw]; exact hTan) hTB
  obtain ⟨F, e, Wt, hWt, V, hV⟩ := seidelMasterComponent_normalWeights X I r hr hcodim g j
  have hP := HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid.isPullback_projectiveLine_terminal ℂ
  obtain ⟨N, L, w, hwL, _, hL, ⟨iL⟩⟩ := seidelConstantSection_vertical X I g k hk j F e hWt V hV hP.isoPullback
    hP.isoPullback_hom_fst E₀ f hf (p ≫ e.inv) c
    (fun v => by
      have hp : (p ≫ e.inv) ≫ e.hom ≫ Fc[g, j].2 = p ≫ Fc[g, j].2 := by
        simp only [Category.assoc, e.inv_hom_id_assoc]
      exact (hc v).trans (congrArg (fun x => E.points (seidelMk k v x)) hp.symm)) Tv hTv
  have hLv : ∀ i, Subsingleton (Scheme.Modules.Cohomology (L i).obj 1) := fun i => by
    refine projectiveLine.subsingleton_cohomology_one_of_iso hP.isoPullback (L i) ?_
    refine le_trans ?_ (hL i).symm.le
    rcases hwL i with h | h
    · rw [h]
      norm_num
    · have hw' := hWt h
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw'
      rcases hk with rfl | rfl <;> rcases hw' with h | h <;> rw [h] <;> norm_num
  let : (P₁).left.Over (Spec (.of ℂ)) := ⟨(P₁).hom⟩
  have h₁ : Subsingleton (Scheme.Modules.Cohomology Sc.X₁ 1) :=
    (Scheme.Modules.subsingleton_cohomology_congr (i₁ ≪≫ iL) 1).mpr
      (Scheme.Modules.cohomologyBiproductLinearEquiv ℂ (fun i => (L i).obj) 1).toEquiv.subsingleton
  have h₃ : Subsingleton (Scheme.Modules.Cohomology Sc.X₃ 1) :=
    (Scheme.Modules.subsingleton_cohomology_congr i₃ 1).mpr
      (subsingleton_cohomology_tangent_projectiveLine (asIso (c ≫ f)) TB hTB)
  exact (Scheme.Modules.subsingleton_cohomology_congr i₂ 1).mp
    (Scheme.Modules.subsingleton_cohomology_X₂ hS 1 h₁ h₃)

end HodgeAtoms
