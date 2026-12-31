module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stabilizer_preserving
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.EtaleEquivRel
public import TauCeti.CategoryTheory.EquivalenceRelation
public import HodgeAtoms.Nodes.«def».stack_layer.algebraic_stack
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
public import HodgeAtoms.Nodes.«def».stack_layer.of_alg_space
public import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.pt
public import HodgeAtoms.Nodes.«def».stack_layer.separated_space_hom
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
import HodgeAtoms.Nodes.«def».stack_layer.of_alg_space.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.artin_stack
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.artin_stack

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory

namespace HodgeAtoms.Stack

universe u

/-- The 2-fibre product of the double chart `W i ×_X W j` and a scheme `B` over `M i j`
(along the initial chart map `ψij` and a morphism `b : B ⟶ M i j`) is an algebraic stack:
a 2-fibre product of algebraic stacks over an algebraic stack is algebraic, and scheme
stacks are algebraic. -/
@[blueprint "glue_well_nigh_affine_coarse_spaces_glued_space_relation_groupoid_triple_initial_base_change_affine_presentation_algebraic"]
theorem glue_wellNighAffine_coarseSpaces_gluedSpace_relation_groupoid_tripleInitial_baseChange_affine_presentation_algebraic
    (X : StackInGroupoids.{u}) (hX : IsAlgebraicStack X)
    {I : Type u}
    (W : I → StackInGroupoids.{u}) (hW : ∀ i, IsAlgebraicStack (W i))
    (f : ∀ i, StackInGroupoids.Hom (W i) X)
    (M : I → I → Scheme.{u}) {i j : I} {B : Scheme.{u}} {b : B ⟶ M i j}
    (ψij : Pseudofunctor.StrongTrans (TauCeti.Stack.twoFiberProduct.{u + 1, u} (f i) (f j))
      (schemeStack (M i j)).toSchPseudofunctor) :
    IsAlgebraicStack (twoFibreProductStack (show StackInGroupoids.Hom (twoFibreProductStack (f i) (f j)) (schemeStack (M i j)) from ψij)
      (show StackInGroupoids.Hom (schemeStack B) (schemeStack (M i j)) from HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map b).hom)) := by
  have hWij : IsAlgebraicStack (twoFibreProductStack (f i) (f j)) :=
    twoFibreProduct_isAlgebraicStack (f i) (f j) (hW i) hX (hW j)
  have hM : IsAlgebraicStack (schemeStack (M i j)) := by
    rw [← ofAlgSpace_ofScheme_eq_schemeStack (M i j)]
    exact algebraicSpace_isArtinStack _
  have hB : IsAlgebraicStack (schemeStack B) := by
    rw [← ofAlgSpace_ofScheme_eq_schemeStack B]
    exact algebraicSpace_isArtinStack _
  exact twoFibreProduct_isAlgebraicStack
    (show StackInGroupoids.Hom (twoFibreProductStack (f i) (f j)) (schemeStack (M i j)) from ψij)
    (show StackInGroupoids.Hom (schemeStack B) (schemeStack (M i j)) from HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map b).hom)
    hWij hM hB

end HodgeAtoms.Stack
