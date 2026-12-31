module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.transport_public.seidelTransport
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
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.component_form
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.fixed_component_value
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.section_bundles
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.normal_weight_decomposition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.tangent_first_chern_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.homological_degree_component.point_fiber_degree_eq_cycle_pairing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.homological_degree_component.fiber_euler_degree_identity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.euler_degree
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ProperCohomologicalDimension.GeometricFibres
import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveLine.Basic
import TauCeti.AlgebraicGeometry.Modules.Differentials.ProjectiveLine
import StacksFrontier.AlgebraicGeometry.Different.TheDifferent.SmoothFlat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid.projective_line_example.o1_euler_degree
import StacksFrontier.AlgebraicGeometry.Intersection.ExteriorProductIntersection
import StacksFrontier.AlgebraicGeometry.Spaces.UniversalHomeomorphismRepresentable
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.constant_vertical
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.point_section_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.tangent_exists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.seidel_point_projection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.point_variety.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.section_determinant_degree
public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack MonoidalCategory CartesianMonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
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
attribute [local instance high] SubMulAction.mulAction
attribute [local instance] ULift.algebra'
attribute [local instance] MvPolynomial.gradedAlgebra

open AlgebraicGeometry.ComplexProjectiveSpace
local notation "P₁" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)

/-- For Seidel weight k equal to one or minus one the anticanonical degree on a constant section through a fixed component with normal weights among one and minus one is two plus k times the positive rank minus k times the negative rank. -/
theorem seidelConstantAnticanonicalDegree (k : ℤ) (hk : k = -1 ∨ k = 1) (j : Fin 3)
    (F : SmoothProjectiveComplexVariety) (e : F.over ≅ Fc[g, j].1)
    {Wt : Finset ℤ} (hWt : Wt ⊆ {-1, 1}) (V : Wt → FiniteLocallyFreeSheaf F.scheme)
    (hV : letI : ModObj (T).X (W[X, I]).over := g.action
      IsNormalWeightDecomposition W[X, I] F (e.hom ≫ Fc[g, j].2) Wt V) :
    letI := masterTargetModObj g
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    let E := seidelVarietyOf k W[X, I] (masterTarget_action_coordinates g)
    let Ldet : TauCeti.AlgebraicGeometry.InvertibleSheaf E.variety.scheme :=
      ⟨(ihom (canonicalSheaf E.variety.over
          (TopologicalSpace.dim E.variety.over.left))).obj
          (SheafOfModules.unit E.variety.over.left.ringCatSheaf),
        (determinant_tangent_iso_dual_canonical E.variety.over
          (TopologicalSpace.dim E.variety.over.left)).2⟩
    let a : ℤ := if h : (1 : ℤ) ∈ Wt then ((V ⟨1, h⟩).rank (genericPoint F.scheme) : ℤ) else 0
    let b : ℤ := if h : (-1 : ℤ) ∈ Wt then ((V ⟨-1, h⟩).rank (genericPoint F.scheme) : ℤ) else 0
    ∀ (p : ComplexPoint Fc[g, j].1) (c : P₁ ⟶ E.variety.over),
      (∀ v : SeidelVector, Point.map c (vectorToComplexPoint (n := 1) v.val v.property) =
        E.points (seidelMk k v (p ≫ Fc[g, j].2))) →
      HilbertGraph.fiberEulerDegree (P₁).hom c.left Ldet ℂ (𝟙 Pt) = 2 + k * (a - b) := by
  let := masterTargetModObj g
  let := masterTargetMulAction g
  let := masterTarget_continuousSMul g
  let := pointVarietyAction
  let : ModObj (T₁).X pointVariety.over := pointVarietyModObj
  let : ContinuousSMul ℂˣ (ComplexPoint pointVariety.over) :=
    ⟨continuous_snd⟩
  have : Subsingleton (ComplexPoint pointVariety.over) := pointVariety_complexPoint_subsingleton
  intro E Ldet a b p c hc
  have hdet : ((InvertibleSheaf.pullback c.left).obj Ldet).eulerDegree ℂ =
      2 + k * (a - b) := by
    let : (P₁).left.Over (Spec (.of ℂ)) := ⟨(P₁).hom⟩
    have hP := HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid.isPullback_projectiveLine_terminal ℂ
    let eP := hP.isoPullback
    have : IsIso eP.hom := inferInstanceAs (IsIso hP.isoPullback.hom)
    have : IsLocallyNoetherian (P₁).left := by
      show IsLocallyNoetherian (Limits.pullback (Limits.terminal.from (Spec (.of ℂ)))
        (Limits.terminal.from (Proj (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ)))))
      infer_instance
    have : IsProper ((P₁).left ↘ Spec (.of ℂ)) := by
      show IsProper (ProjectiveSpace.toBase (Fin 2) (Spec (.of ℂ)))
      infer_instance
    have hdimPL : topologicalKrullDim (TauCeti.AlgebraicGeometry.projectiveLine ℂ) ≤ 1 :=
      Stacks.EtaleCohomology.topologicalKrullDim_le_of_forall_topologicalKrullDimAt_fiber_le
        (TauCeti.AlgebraicGeometry.projectiveLine ℂ ↘ Spec (.of ℂ)) 1 fun x =>
          le_of_eq (Stacks.AlgebraicGeometry.topologicalKrullDimAt_fiber_eq_of_smoothOfRelativeDimension _ 1 _ _)
    have hdimEq : topologicalKrullDim (P₁).left =
        topologicalKrullDim (TauCeti.AlgebraicGeometry.projectiveLine ℂ) :=
      (IsHomeomorph.topologicalKrullDim_eq (⇑eP.hom)
        (Stacks.AlgebraicGeometry.isHomeomorph_of_isIso eP.hom)).symm
    have hdim : topologicalKrullDim (P₁).left ≤ 1 := hdimEq.le.trans hdimPL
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
    obtain ⟨N, L, w, hwL, hcard, hL, iL⟩ := seidelConstantSection_vertical X I g k hk j F e hWt V hV hP.isoPullback
      hP.isoPullback_hom_fst E₀ f hf (p ≫ e.inv) c
      (fun v => by
        have hp : (p ≫ e.inv) ≫ e.hom ≫ Fc[g, j].2 = p ≫ Fc[g, j].2 := by
          simp only [Category.assoc, e.inv_hom_id_assoc]
        exact (hc v).trans (congrArg (fun x => E.points (seidelMk k v x)) hp.symm)) Tv hTv
    let : E.variety.scheme.Over Pt := ⟨E.variety.structureMap⟩
    let : E₀.variety.scheme.Over Pt := ⟨E₀.variety.structureMap⟩
    have : IsIso (c.left ≫ f.left) := (Over.forget Pt).map_isIso (c ≫ f)
    have : SmoothOfRelativeDimension (TopologicalSpace.dim E.variety.over.left)
        (E.variety.scheme ↘ Pt) := inferInstanceAs
      (SmoothOfRelativeDimension (TopologicalSpace.dim E.variety.over.left) E.variety.over.hom)
    have : Smooth (E₀.variety.scheme ↘ Pt) := E₀.variety.smooth
    obtain ⟨L1, L3, ⟨i13⟩, hv, hb⟩ := seidelSectionDeterminantDegree
      (X := (P₁).left) (Y := E.variety.scheme) (B := E₀.variety.scheme)
      (eP.hom (genericPoint (projectiveLine ℂ))) hdim eP hP.isoPullback_hom_fst
      (TopologicalSpace.dim E.variety.over.left) f.left (Over.w f) c.left (Over.w c) Ldet
      (determinant_tangent_iso_dual_canonical E.variety.over
        (TopologicalSpace.dim E.variety.over.left)).1 Tv hTv L iL hWt
      (fun v => (V v).rank (genericPoint F.scheme)) w hwL hcard k hL
    rw [InvertibleSheaf.eulerDegree_congr (k := ℂ) i13,
      HilbertGraph.eulerDegree_tensorProduct_of_dim_le_one hdim L1 L3, hv, hb]
    ring
  rw [HilbertGraph.fiberEulerDegree_identity (C := P₁) (f := c.left) (L := Ldet) (k := ℂ)]
  exact hdet

end HodgeAtoms
