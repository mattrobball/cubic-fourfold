module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change_public.twoFibreProductFst
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
import TauCeti.AlgebraicGeometry.Stack.Basic
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.dm_twoFibreProductFst_proper_steps

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans


namespace HodgeAtoms.Stack

universe u

/-- The first projection of a 2-fibre product is proper when the second leg is proper. -/
@[blueprint "dmStacks_twoFibreProductFst_isProper"]
theorem dmStacks_twoFibreProductFst_isProper {B : Scheme.{u}} {X Y Z : StackOver B}
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (hZ : IsDeligneMumford Z.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Z ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Z)
    (p : StackOver.Hom X Y) (g : StackOver.Hom Z Y)
    (hXZ : IsDeligneMumford (StackOver.twoFibreProduct p g).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (StackOver.twoFibreProduct p g) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (StackOver.twoFibreProduct p g))
    (hg : IsProperMorphismDMStacks hZ hY g) :
    IsProperMorphismDMStacks hXZ hX (StackOver.twoFibreProductFst p g) := by
  refine ⟨dmStacks_twoFibreProductFst_isProper_compact p g hX hY hZ hg,
    dmStacks_twoFibreProductFst_isProper_lft p g hX hY hZ hg,
    dmStacks_twoFibreProductFst_isProper_diagonal p g hX hY hZ hg,
    dmStacks_twoFibreProductFst_isProper_closed p g hX hY hZ hg⟩

end HodgeAtoms.Stack
