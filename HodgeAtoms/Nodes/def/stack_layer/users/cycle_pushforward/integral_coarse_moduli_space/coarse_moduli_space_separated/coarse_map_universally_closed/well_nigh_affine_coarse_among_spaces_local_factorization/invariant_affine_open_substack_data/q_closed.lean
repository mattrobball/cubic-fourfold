module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.algebraic_stack
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».stack_layer.of_alg_space
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.Integral
public import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.LocallyDiscrete
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
public import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.pt
public import HodgeAtoms.Nodes.«def».stack_layer.spec_of_field
public import Mathlib.CategoryTheory.Bicategory.Functor.Cat.ObjectProperty
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.well_nigh_affine_coarse_among_spaces_local_factorization.invariant_affine_open_substack_data.q

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] CategoryTheory.uliftCategory

universe u

/-- The property `invariantAffineOpenQ` is preserved by the pullback functors of `W'`:
restricting an object satisfying it along any morphism of schemes gives an object satisfying
it. -/
@[blueprint "well_nigh_affine_coarse_among_spaces_local_factorization_invariant_affine_open_substack_data_q_closed"]
theorem invariantAffineOpenQ_isClosedUnderMapObj (W' : StackInGroupoids.{u}) (P : Scheme.{u})
    (pW' : StackInGroupoids.Hom (schemeStack P) W') (V0 : Scheme.{u}) (o : V0 ⟶ P) :
    (invariantAffineOpenQ W' P pW' V0 o).IsClosedUnderMapObj := by
  constructor
  intro a b x hx f
  rw [invariantAffineOpenQ_prop] at hx ⊢
  intro S g u hug
  obtain ⟨e⟩ := hug
  -- `f` is the locally discrete morphism over `b.as.unop ⟶ a.as.unop`.
  let t : b.as.unop ⟶ a.as.unop := f.as.unop
  have hfg : f ≫ g.op.toLoc = (g ≫ t).op.toLoc := by rfl
  let ecomp := W'.toSchPseudofunctor.mapComp' f g.op.toLoc (g ≫ t).op.toLoc hfg
  let erestrict := (Cat.Hom.toNatIso ecomp).app x
  exact hx S (g ≫ t) u ⟨erestrict ≪≫ e⟩

end HodgeAtoms.Stack
