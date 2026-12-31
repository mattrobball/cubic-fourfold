module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.relative_algebraic_space
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Equalizer
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.isom_space

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The relative Isom presheaf of a pair represented by an algebraic space is an algebraic
space. -/
@[blueprint "relative_diagonal_test_isom_space_algebraic"]
theorem relativeDiagonalTest_isomSpace_algebraic {F : SchPseudofunctor.{u}}
    {T : Scheme.{u}}
    {v w : (schemeStack T).toSchPseudofunctor ⟶ F}
    (V : SpaceRep v w) : IsAlgebraicSpace V.isomSpace := by
  let ι := equalizer.ι V.toSource V.toBase
  have hι : yoneda.relativelyRepresentable ι :=
    MorphismProperty.of_isPullback (P := yoneda.relativelyRepresentable)
      (isPullback_equalizer_prod V.toSource V.toBase).flip
      (representableDiagonal_iff_diag.mp (RepresentableDiagonal.yoneda_obj T))
  apply isAlgebraicSpace_of_relative ι V.isAlgebraicSpace
  intro Z z
  exact ⟨_, hι.fst z, _, hι.isPullback z, IsAlgebraicSpace.yoneda_obj _⟩

end HodgeAtoms.Stack
