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

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] CategoryTheory.uliftCategory

universe u

/-- The object property of `W'` cut out by a scheme `P` over `W'`, a morphism
`pW' : schemeStack P ⟶ W'` and an open immersion `o : V0 ⟶ P`: an object over a scheme `T`
satisfies the property when every lift of every restriction of it to `P`, over every scheme
`S` mapping to `T`, factors through `o`. -/
@[blueprint "well_nigh_affine_coarse_among_spaces_local_factorization_invariant_affine_open_substack_data_q"]
def invariantAffineOpenQ (W' : StackInGroupoids.{u}) (P : Scheme.{u})
    (pW' : StackInGroupoids.Hom (schemeStack P) W') (V0 : Scheme.{u}) (o : V0 ⟶ P) :
    W'.toSchPseudofunctor.ObjectProperty where
  prop a := fun x => ∀ (S : Scheme.{u}) (g : S ⟶ a.as.unop) (u : S ⟶ P),
    Nonempty (((W'.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj x) ≅
      (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map u)).vcomp pW').app
        ⟨op S⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 S)))) →
    ∃ w : S ⟶ V0, w ≫ o = u

/-- Unfolding equation for `invariantAffineOpenQ`: an object satisfies the property exactly
when every lift of every restriction of it to `P` factors through `o`. -/
theorem invariantAffineOpenQ_prop {W' : StackInGroupoids.{u}} {P : Scheme.{u}}
    {pW' : StackInGroupoids.Hom (schemeStack P) W'} {V0 : Scheme.{u}} {o : V0 ⟶ P}
    {a : LocallyDiscrete Scheme.{u}ᵒᵖ} {x : W'.toSchPseudofunctor.obj a} :
    (invariantAffineOpenQ W' P pW' V0 o).prop a x ↔
      ∀ (S : Scheme.{u}) (g : S ⟶ a.as.unop) (u : S ⟶ P),
        Nonempty (((W'.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj x) ≅
          (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map u)).vcomp pW').app
            ⟨op S⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 S)))) →
        ∃ w : S ⟶ V0, w ≫ o = u :=
  Iff.rfl

end HodgeAtoms.Stack
