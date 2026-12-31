module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack
public import HodgeAtoms.Nodes.«def».stack_layer.of_alg_space
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Category
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.LocallyDiscrete
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.etale_atlas
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.artin_stack

/-!
# Algebraic spaces as Artin and Deligne--Mumford stacks

Split out of `dm_stack_qcoh_derived_category.lean` (moved verbatim; names and statements unchanged)
so that its users do not rebuild when the lemmas there change.
-/

@[expose] public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory


/-- Every algebraic space, regarded as a stack, is a Deligne--Mumford stack. -/
@[blueprint "def.stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.algebraic_space_is_dm"]
theorem algebraicSpace_isDeligneMumford (V : AlgSpace.{u}) : IsDeligneMumford (ofAlgSpace V) :=
  ⟨algebraicSpace_isArtinStack V, algebraicSpace_hasEtaleAtlas V⟩

end HodgeAtoms.Stack
