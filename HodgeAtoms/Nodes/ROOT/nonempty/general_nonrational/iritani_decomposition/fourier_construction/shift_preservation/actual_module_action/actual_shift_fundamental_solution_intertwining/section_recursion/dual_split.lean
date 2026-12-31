module
import HodgeAtoms.Nodes.«def».iritani.seidel_space.space.api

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
import StacksFrontier.AlgebraicGeometry.Variety.RationalPointsHomExt
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.cotangent_eigenlines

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
theorem seidelDualSplit (k : ℤ) (hk : k = -1 ∨ k = 1) (j : Fin 3) :
    letI := masterTargetModObj g
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    let E := seidelVarietyOf k W[X, I] (masterTarget_action_coordinates g)
    ∀ (p : ComplexPoint Fc[g, j].1) (c : P₁ ⟶ E.variety.over),
      (∀ v : SeidelVector, Point.map c (vectorToComplexPoint (n := 1) v.val v.property) =
        E.points (seidelMk k v (p ≫ Fc[g, j].2))) →
      ∀ (π : E.variety.over ⟶ P₁),
        (∀ z : ComplexPoint E.variety.over,
          Point.map π z = projectivizationToComplexPoint (n := 1)
            (seidelProjection k (ComplexPoint (W[X,I]).over) (E.points.symm z))) →
        ∃ (B : Scheme.{0}) (f : E.variety.scheme ⟶ B) (d : (P₁).left ⟶ B)
          (e₁ : projectiveLine ℂ ≅ (P₁).left)
          (J : Type) (_ : Fintype J) (L : J → InvertibleSheaf (P₁).left),
          f = π.left ≫ d ∧
          (∀ a, -1 ≤ ((InvertibleSheaf.pullback e₁.hom).obj (L a)).eulerDegree ℂ) ∧
          Nonempty ((Scheme.Modules.pullback c.left).obj
            (Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentials f) ≅
              Limits.biproduct fun a => (L a).obj) := by
  let _ := masterTargetModObj g
  let _ := masterTargetMulAction g
  let _ := masterTarget_continuousSMul g
  let _ := pointVarietyAction
  let : ModObj (T₁).X pointVariety.over := pointVarietyModObj
  let : ContinuousSMul ℂˣ (ComplexPoint pointVariety.over) :=
    ⟨continuous_snd⟩
  have : Subsingleton (ComplexPoint pointVariety.over) := pointVariety_complexPoint_subsingleton
  intro E p c hc π hπ
  let E₀ := seidelVarietyOf k pointVariety (fun g x => Subsingleton.elim _ _)
  obtain ⟨f, hfs, -, hf⟩ := E.exists_pointProjection E₀
  obtain ⟨F, e, Wt, hWt, V, hV⟩ := seidelMasterComponent_normalWeights X I r hr hcodim g j
  have hP := HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid.isPullback_projectiveLine_terminal ℂ
  let i : F.over ⟶ (W[X,I]).over := e.hom ≫ Fc[g,j].2
  have hi : IsClosedImmersion (Fc[g,j].2).left :=
    (seidelMasterComponent_properties g _ (by fin_cases j <;> decide)).1
  have : IsClosedImmersion i.left := by
    change IsClosedImmersion (e.hom.left ≫ Fc[g,j].2.left)
    infer_instance
  let : ModObj (T).X (W[X,I]).over := g.action
  have ha : ∀ (s : ℂˣ) (z : ComplexPoint (W[X,I]).over),
      Point.map ((SemiCartesianMonoidalCategory.toUnit (W[X,I]).over ≫
        ClosedPointAction.pointsEquiv.symm s) • (𝟙 (W[X,I]).over)) z = s • z := by
    intro s z
    change z ≫ ((_ ≫ ClosedPointAction.pointsEquiv.symm s) • (𝟙 (W[X,I]).over)) = _
    rw [ModObj.comp_smul, Category.comp_id, ← Category.assoc,
      show z ≫ SemiCartesianMonoidalCategory.toUnit (W[X,I]).over = 𝟙 _ from
        Subsingleton.elim _ _, Category.id_comp]
    rfl
  have hc' : ∀ v : SeidelVector, Point.map c (vectorToComplexPoint (n := 1) v.val v.property) =
      E.points (seidelMk k v ((p ≫ e.inv) ≫ i)) := by
    intro v
    have hp : (p ≫ e.inv) ≫ e.hom ≫ Fc[g, j].2 = p ≫ Fc[g, j].2 := by
      simp only [Category.assoc, e.inv_hom_id_assoc]
    exact (hc v).trans (congrArg (fun x => E.points (seidelMk k v x)) hp.symm)
  obtain ⟨J,inst,w,L,hw,_,hl,hd⟩ := seidelCotangentEigenlines hk ha F i hWt V hV
    (p ≫ e.inv) E E₀ f hf c hc' hP.isoPullback hP.isoPullback_hom_fst
  refine ⟨_, f.left, (c ≫ f).left, hP.isoPullback, J, inst, L, ?_, ?_, hd⟩
  · have he : f = π ≫ c ≫ f := by
      apply Stacks.Varieties.overHom_ext_of_points
      intro z
      obtain ⟨w', rfl⟩ := E.points.surjective z
      obtain ⟨⟨v, y⟩, rfl⟩ := Quotient.exists_rep w'
      change Point.map f (E.points (seidelMk k v y)) =
        Point.map (π ≫ c ≫ f) (E.points (seidelMk k v y))
      rw [Point.map_comp_apply, Point.map_comp_apply, hπ, E.points.symm_apply_apply,
        seidelProjection_mk]
      change _ = Point.map f (Point.map c (vectorToComplexPoint (n := 1) v.val v.property))
      rw [hc, hf, hf]
    exact congrArg Over.Hom.left he
  · intro a
    rw [hl]
    rcases hw a with h|h
    · simp [h]
    have ha := hWt h
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases hk with rfl|rfl <;> rcases ha with ha|ha <;> simp [ha]

end HodgeAtoms
