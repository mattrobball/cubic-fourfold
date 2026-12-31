module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.degree_of_map_to_line
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.marked_map_point_image_cycle
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing_public.oneCyclePairing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.homological_degree_component.point_fiber_degree_eq_cycle_pairing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.homological_degree_component.fiber_euler_degree_identity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_fixed_pointwise.component
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.contracted_stable_map
import TauCeti.AlgebraicGeometry.Morphisms.Separated
import TauCeti.AlgebraicGeometry.Noetherian
import StacksFrontier.AlgebraicGeometry.ComponentDegreeReduction.IrreducibleComponentStalk

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing

namespace HodgeAtoms

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "P₁" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)

/-- The section in the marked source and its image in the target are
closed immersions. All remaining components map to points of the base. -/
theorem degreeOneMarkedSection (Y : Over S) [IsProper Y.hom] (π : Y ⟶ P₁)
    {n : ℕ} (F : Stack.MarkedMapObject Y.hom (𝟙 S) n)
    (hd : oneCyclePairing Y.hom ((InvertibleSheaf.pullback π.left).obj projectiveLineO1)
      (markedMapPointImageCycle Y.hom F) = 1) :
    let C := Over.mk F.of.obj.curve.toBase
    let f : C ⟶ Y := Over.homMk (F.of.obj.map ≫ pullback.fst Y.hom (𝟙 S))
      (by rw [Category.assoc, pullback.condition, Category.comp_id, F.of.obj.w]; rfl)
    ∃ j : P₁ ⟶ C, IsClosedImmersion j.left ∧ IsClosedImmersion (j ≫ f).left ∧
      j ≫ f ≫ π = 𝟙 _ ∧ Set.range j.left ∈ irreducibleComponents C.left ∧
      ∀ W ∈ irreducibleComponents C.left, W ≠ Set.range j.left →
        ∃ y, ∀ x ∈ W, (f ≫ π).left x = y := by
  intro C f
  let g := f ≫ π
  letI : PrestableFamily C.hom := F.of.obj.curve.prestableFamily
  letI : C.left.Over S := ⟨C.hom⟩
  letI : Y.left.Over S := ⟨Y.hom⟩
  letI : (P₁).left.Over S := ⟨(P₁).hom⟩
  have : AlgebraicGeometry.IsNoetherian C.left :=
    TauCeti.AlgebraicGeometry.isNoetherian_of_finiteType C.hom
  let L := (InvertibleSheaf.pullback π.left).obj projectiveLineO1
  have h : InvertibleSheaf.eulerDegree ℂ
      ((InvertibleSheaf.pullback g.left).obj projectiveLineO1) = 1 :=
    (eulerDegree_pullback_comp f.left π.left projectiveLineO1).symm.trans
      ((HilbertGraph.fiberEulerDegree_identity C f.left L).symm.trans
        ((HilbertGraph.markedMapPoint_fiberEulerDegree_eq_oneCyclePairing Y F L).trans hd))
  obtain ⟨v, hv, hw⟩ := projectiveLineDegreeOneComponent C g h
  let ι := C.left.irreducibleComponentι v.val v.property
  let a := ι ≫ g.left
  have ha : IsIso a := hv
  let j : P₁ ⟶ C := Over.homMk (inv a ≫ ι) (by
    rw [Category.assoc, ← g.w, ← Category.assoc ι]
    exact IsIso.inv_hom_id_assoc a _)
  have hj : j ≫ g = 𝟙 _ := by
    apply Over.OverMorphism.ext
    change (inv a ≫ ι) ≫ g.left = 𝟙 _
    rw [Category.assoc]
    exact IsIso.inv_hom_id a
  have hr : Set.range j.left = v.val := by
    rw [← Stacks.AlgebraicGeometry.range_irreducibleComponentι C.left v.val v.property]
    change Set.range (ι ∘ inv a) = Set.range ι
    rw [Set.range_comp, (inv a).surjective.range_eq, Set.image_univ]
  have : IsSeparated (g.left ≫ (P₁).hom) := by rw [g.w]; infer_instance
  have : IsSeparated g.left := IsSeparated.of_comp g.left (P₁).hom
  have : IsSeparated (π.left ≫ (P₁).hom) := by rw [π.w]; infer_instance
  have : IsSeparated π.left := IsSeparated.of_comp π.left (P₁).hom
  refine ⟨j, AlgebraicGeometry.Scheme.Hom.isClosedImmersion_of_comp_eq_id j.left
      (f := g.left) (congrArg Over.Hom.left hj),
    AlgebraicGeometry.Scheme.Hom.isClosedImmersion_of_comp_eq_id (j ≫ f).left
      (f := π.left) (congrArg Over.Hom.left ((Category.assoc j f π).trans hj)),
    hj, hr.symm ▸ v.property, ?_⟩
  intro W hW hne
  obtain ⟨y, hy⟩ := hw ⟨W, hW⟩ (fun e => hne ((congrArg Subtype.val e).trans hr.symm))
  refine ⟨y, ?_⟩
  intro x hx
  rw [← Stacks.AlgebraicGeometry.range_irreducibleComponentι C.left W hW] at hx
  obtain ⟨z, rfl⟩ := hx
  exact hy z

end HodgeAtoms
