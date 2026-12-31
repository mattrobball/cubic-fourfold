module

public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.selectedCoarseDenseAffineOpen
import all HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.selectedCoarseDenseAffineOpen
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.coarse_moduli_space_exists
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.closedSubstack_inherits_stack_properties

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- The coarse space chosen by `selectedCoarseDenseAffineOpen` is separated as a stack. -/
theorem selectedCoarseDenseAffineOpen_isSeparatedStack_fst {S : Scheme.{u}} [S.IsSeparated]
    [CompactSpace S] [IsLocallyNoetherian S] (X : StackOver S)
    (W : IntegralClosedSubstack X) :
    dmFiniteTypeProperStacks.IsSeparatedStack
      (StackOver.ofAlgSpace (selectedCoarseDenseAffineOpen X W).1) := by
  have hSubstack := closedSubstack_inherits_stack_properties X W
  have hCoarseExist := coarseModuliSpace_exists (W.W.toStackOver X)
    hSubstack.1 hSubstack.2.1 hSubstack.2.2
  exact (Classical.choose_spec (Classical.choose_spec hCoarseExist)).1

/-- The coarse space chosen by `selectedCoarseDenseAffineOpen` is of finite type as a stack. -/
theorem selectedCoarseDenseAffineOpen_isFiniteTypeStack_fst {S : Scheme.{u}} [S.IsSeparated]
    [CompactSpace S] [IsLocallyNoetherian S] (X : StackOver S)
    (W : IntegralClosedSubstack X) :
    dmFiniteTypeProperStacks.IsFiniteTypeStack
      (StackOver.ofAlgSpace (selectedCoarseDenseAffineOpen X W).1) := by
  have hSubstack := closedSubstack_inherits_stack_properties X W
  have hCoarseExist := coarseModuliSpace_exists (W.W.toStackOver X)
    hSubstack.1 hSubstack.2.1 hSubstack.2.2
  exact (Classical.choose_spec (Classical.choose_spec hCoarseExist)).2.1

end HodgeAtoms.Stack
