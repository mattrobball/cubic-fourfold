module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.refined_gysin
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.two_fibre_product_dm_finite_type
public import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback
public import HodgeAtoms.Nodes.«def».chow.stack_rational_pushforward
public import HodgeAtoms.Nodes.«def».chow.deformation_specialization
public import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_pullback
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_operation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.is_fundamental_rational_class
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_algebraic_stack_of_dimension
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category
public import HodgeAtoms.Nodes.«def».chow.stacks_chow_homotopy_bridge
public import StacksFrontier.AlgebraicGeometry.WeilCohomology.Correspondences.Composition
public import Mathlib.Basic.Complex.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.fiber_cycle_cartier_lifts_proper_graph
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.dm_stack_proper_composition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.dm_iso_transfer_steps
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.nodal_virtual_class_relative_diagonal
import HodgeAtoms.Nodes.«def».chow.chow_proper_flat_positive_push.representable_proper_dm_morphism
import HodgeAtoms.Nodes.«def».chow.refined_gysin_proper_public.proper_base_change
import HodgeAtoms.Nodes.«def».stack_layer.two_fibre_product_lift_with_cells.api
import HodgeAtoms.Nodes.Concepts.stack_two_fibre_product_cartesian_cell

public section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open Stacks.WeilCohomology
open scoped Bicategory Pseudofunctor.StrongTrans TensorProduct
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false

set_option quotPrecheck false
local notation "S₀" => Spec (CommRingCat.of ℂ)
local notation "C₀" => Stacks.Chow.fieldChowSituation ℂ
local notation "G₀" => fieldGysinSystem ℂ
/-- The composite of two maps of stacks over the base. -/
local notation "cmp(" f "," g ";" X "," Z ")" =>
  ((show StackOver.toOver X ⟶ StackOver.toOver Z from f ≫ g) : StackOver.Hom X Z)
/-- Modules on a stack. -/
local notation "Mod(" X ")" =>
  SheafOfModules.{1} (structureSheaf (StackInGroupoids.toSchPseudofunctor (StackOver.X X)))
local notation "Inv(" X "," L ")" => TauCeti.SheafOfModules.IsInvertible
  (R := structureSheaf (StackInGroupoids.toSchPseudofunctor (StackOver.X X))) L
/-- Two maps of stacks are isomorphic. -/
local notation "Cell(" X "," Z ";" f "," g ")" => Nonempty (@Iso
  (StackInGroupoids.toSchPseudofunctor (StackOver.X X) ⟶ StackInGroupoids.toSchPseudofunctor (StackOver.X Z))
  Pseudofunctor.StrongTrans.homCategory f g)

/-- The graph of a map of stacks over a third one is proper. -/
theorem exists_isProperStack_graph {A B C : StackOver S₀} (hA : IsSeparatedDMFiniteType A)
    (hB : IsSeparatedDMFiniteType B) (hC : IsSeparatedDMFiniteType C) (i : StackOver.Hom A B)
    (f : StackOver.Hom B C) (k : StackOver.Hom A C) (h : Cell(A,C;i.left.vcomp f.left,k.left)) :
    ∃ Γ : StackOver.Hom A (StackOver.twoFibreProduct k f), IsProperStack Γ.left ∧
      Cell(A,B;Γ.left.vcomp (StackOver.twoFibreProductSnd k f).left,i.left) := by
  obtain ⟨e⟩ := h
  let kL : A.X.toSchPseudofunctor ⟶ C.X.toSchPseudofunctor := k.left
  let θ : 𝟙 A.X.toSchPseudofunctor ≫ kL ≅ i.left ≫ f.left := λ_ kL ≪≫ e.symm
  obtain ⟨δ, eA, eB, hcoh, hδ⟩ := relativeDiagonal_isProper_of_separated hB hC f
  have hΓ := graphIsProperStack_of_diagonal_isProper (A := A.X) k.left f.left i.left θ δ eA eB hcoh hδ
  let L := StackOver.twoFibreProductLiftWithCells k f (𝟙 A.toOver) i θ
  refine ⟨L.1, ?_, ⟨L.2.2⟩⟩
  rw [StackOver.twoFibreProductLiftWithCells_left]
  exact hΓ

/-- A map whose composite with a map of separated Deligne-Mumford stacks of finite type is proper is proper. -/
theorem isProper_of_comp {A B C : StackOver S₀} (hA : IsSeparatedDMFiniteType A) (hB : IsSeparatedDMFiniteType B)
    (hC : IsSeparatedDMFiniteType C) (i : StackOver.Hom A B) (f : StackOver.Hom B C) (k : StackOver.Hom A C)
    (h : Cell(A,C;i.left.vcomp f.left,k.left)) (hk : IsProperMorphismDMStacks hA hC k) :
    IsProperMorphismDMStacks hA hB i := by
  obtain ⟨Γ, hΓ, ⟨e⟩⟩ := exists_isProperStack_graph hA hB hC i f k h
  have hP : IsSeparatedDMFiniteType (StackOver.twoFibreProduct k f) := twoFibreProduct_dmFiniteType hB hC hA f k
  have h₁ : IsProperMorphismDMStacks hA hP Γ := representableProperDM_morphism hA hP Γ hΓ
  have h₂ : IsProperMorphismDMStacks hP hB (StackOver.twoFibreProductSnd k f) :=
    isProperMorphismDMStacks_of_isTwoCartesian hA hC hP hB hk
      (g' := StackOver.twoFibreProductFst k f) (stackTwoFibreProductCartesianCell k.left f.left).1
  exact dmStacks_iso_transfer_proper hA hB e (dmStackProperComposition hA hP hB Γ _ h₁ h₂)

end HodgeAtoms.Stack
