module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.weight_line_frame.coordinates
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.seidel_point_projection
public import StacksFrontier.AlgebraicGeometry.ProjectiveSpaceModuli.OverBase
public import TauCeti.AlgebraicGeometry.LineBundle.BaseChange
public import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveLine.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.degree_of_map_to_line.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.projective_line_chern_euler_degree.serretwist.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.standard_projective_comparison_inv_pullback_o1
import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.puncturedPlaneCoordinate.api

import HodgeAtoms.Nodes.«def».chow.equivariant_chow_coefficient_ring_public.point_chow.proj_model_tower
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.seidel_point_projection
public noncomputable section
open AlgebraicGeometry CategoryTheory AlgebraicGeometry.ComplexProjectiveSpace
open Stacks.ProjectiveFromSections Stacks.ProjectiveSpaceModuli
open TauCeti.AlgebraicGeometry
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local implicit_reducible] Stacks.AlgebraicGeometry.projectiveSpaceAtUniverse
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "P₁" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "P" => puncturedPlane

/-- The universal generating pair on the complex projective line has degree one. -/
theorem seidelHyperplaneDegree (e : projectiveLine ℂ ≅ (P₁).left)
    (he : e.hom ≫ (P₁).hom = projectiveLine ℂ ↘ S) :
    ∃ L : InvertibleSheaf (P₁).left,
      Nonempty (L.obj ≅ (universalTupleOver 1 S).bundle) ∧
      ((InvertibleSheaf.pullback e.hom).obj L).eulerDegree ℂ = 1 := by
  obtain ⟨a⟩ := standardProjectiveComparison_inv_pullback_o1 1
  obtain ⟨b⟩ := Stack.stacksTwistingSheaf_nonempty_iso_tauCeti (UniversalGrading 1) 1
  have i : projectiveLineO1.obj ≅ (universalTupleOver 1 S).bundle := by
    rw [projectiveLineO1_eq_pullback, projectiveLineSerreTwist_one_eq_standardProjectiveO1_two,
      InvertibleSheaf.pullback_obj_obj]
    exact a ≪≫ (Scheme.Modules.pullback (Limits.pullback.snd (Limits.terminal.from S)
      (Limits.terminal.from (Proj (UniversalGrading 1))))).mapIso b.symm
  refine ⟨projectiveLineO1, ⟨i⟩, ?_⟩
  let : (P₁).left.Over S := ⟨(P₁).hom⟩
  rw [← LineBundleClass.eulerDegree_mk, ← LineBundleClass.pullback_mk,
    LineBundleClass.eulerDegree_pullback_of_isIso (k := ℂ) e.hom he, LineBundleClass.eulerDegree_mk]
  exact projectiveLineO1_eulerDegree

/-- The universal sections give a frame over the punctured plane,
with their pullbacks equal to the affine coordinate functions. -/
theorem seidelPlaneCoordinateFrame (π : P ⟶ P₁)
    (hπ : ∀ u : ComplexPoint P, u ≫ π = vectorToComplexPoint (n := 1)
      (puncturedPlaneVector u).val (puncturedPlaneVector u).property) :
    let A := universalTupleOver 1 S
    ∃ e : (Scheme.Modules.pullback π.left).obj A.bundle ≅ Stacks.Ample.unitModule (P).left,
      ∀ (u : ComplexPoint P) (j : Fin 2),
        (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom (u.left.appTop
          (Scheme.Modules.Hom.app e.hom ⊤
            (Stacks.AlgebraicGeometry.pullbackGlobalSections π.left A.bundle (A.coord j)))) =
          (puncturedPlaneVector u).val j := by
  intro A
  let s : Fin 2 → Γ((P).left, ⊤) := fun i =>
    puncturedPlaneOpen.ι.appTop (AffineSpace.coord S ⟨i⟩)
  have hs : GeneratesStalks (L := Stacks.Ample.unitModule (P).left) s := by
    apply seidelCoordinateGeneration
    intro x
    have h : puncturedPlaneOpen.ι x ∈ puncturedPlaneOpen := x.property
    unfold puncturedPlaneOpen at h
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp h
    refine ⟨i.down, ?_⟩
    change x ∈ puncturedPlaneOpen.toScheme.basicOpen
      (puncturedPlaneOpen.ι.appTop (AffineSpace.coord S i))
    have hh := Scheme.preimage_basicOpen puncturedPlaneOpen.ι (AffineSpace.coord S i)
    exact (show x ∈ puncturedPlaneOpen.ι ⁻¹ᵁ
      (𝔸(ULift.{0} (Fin 2); S)).basicOpen (AffineSpace.coord S i) from hi) |>
      fun hy => Set.mem_of_mem_of_subset hy hh.le
  have : IsIntegral (P).left := puncturedPlane_isIntegral
  have : LocallyOfFiniteType (P).hom := by
    unfold puncturedPlane
    change LocallyOfFiniteType (_ ≫ _)
    infer_instance
  have hh (u : ComplexPoint P) (j : Fin 2) :
      (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom (u.left.appTop (s j)) =
        (puncturedPlaneVector u).val j := by
    change _ = puncturedPlaneCoordinate u j
    rw [puncturedPlaneCoordinate_def]
    rfl
  have hp := seidelCoordinatePin P s hs π (fun u =>
    ⟨_, (puncturedPlaneVector u).property, hπ u, hh u⟩)
  obtain ⟨e, he⟩ := (isomorphic_pullbackTuple_universalTupleOver_iff
    ⟨Stacks.Ample.unitModule (P).left, inferInstance, s, hs⟩ π.left).mpr
    (pointsEquiv_symm_eq hp).symm
  refine ⟨e, fun u j => ?_⟩
  exact (congrArg (fun z => (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom (u.left.appTop z))
    (he j)).trans (hh u j)

end HodgeAtoms
