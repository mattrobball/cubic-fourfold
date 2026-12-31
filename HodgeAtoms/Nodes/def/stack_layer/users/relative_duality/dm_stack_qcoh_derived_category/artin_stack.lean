module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.of_alg_space
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Category
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.LocallyDiscrete
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.etale_atlas
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.qcqs_algebraic_space_agreement
import HodgeAtoms.Nodes.def.stack_layer.users.prestable_curves.pullback_is_algebraic_space
public import HodgeAtoms.Nodes.«def».stack_layer.algebraic_stack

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

/-- The discrete pseudofunctor of an algebraic space `V`, regarded as a stack, is an algebraic
stack. -/
@[blueprint "def.stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.artin_stack"]
theorem algebraicSpace_isArtinStack (V : AlgSpace.{u}) : IsAlgebraicStack (ofAlgSpace V) := by
  have hG : ∀ A : AlgSpace.{u}, IsGroupoidValued (ofAlgSpace A).toSchPseudofunctor :=
    fun A T => (ofAlgSpace A).isGroupoid T
  refine ⟨fun U a => ⟨hG (AlgSpace.ofScheme.obj U), hG V, fun T t => ?_⟩, ?_⟩
  · obtain ⟨R, -, -⟩ := exists_spaceRep_toBase_eq (X := AlgSpace.ofScheme.obj U) (Y := V)
      (m := a) (t := t)
      (pullback_is_algebraic_space (AlgSpace.ofScheme.obj U).property V.property
        (homOfStrongTrans a) T (homOfStrongTrans t))
      (IsPullback.of_hasPullback _ _)
    exact ⟨R, trivial⟩
  · obtain ⟨U, p, hE, hS⟩ := algebraicSpace_hasEtaleAtlas V
    refine ⟨⟨U, p, ⟨hE.1, hE.2.1, fun T t => ?_⟩, hS⟩⟩
    obtain ⟨R, hR⟩ := hE.2.2 T t
    obtain ⟨π, hπ⟩ := (holdsViaSome_iff_exists R.toBase).1 hR
    haveI := hπ
    exact ⟨R, (holdsViaSome_iff_exists R.toBase).2 ⟨π, inferInstance⟩⟩


end HodgeAtoms.Stack
