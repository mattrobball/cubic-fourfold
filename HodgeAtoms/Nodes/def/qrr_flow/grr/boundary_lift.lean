module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.two_fibre_action_squares

public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
open Stack

/-- In a 2-Cartesian square of stacks in groupoids over the stack of a scheme `S`, an
arrow between two points over a test scheme `T` is determined by, and lifts a pair of
arrows between, its images in the two sides of the square. -/
theorem qrrMatchingLift {U X Y : TauCeti.AlgebraicGeometry.StackInGroupoids.{0}} {S : Scheme.{0}}
    {a : TauCeti.AlgebraicGeometry.StackInGroupoids.Hom U X} {b : TauCeti.AlgebraicGeometry.StackInGroupoids.Hom U Y}
    {x : TauCeti.AlgebraicGeometry.StackInGroupoids.Hom X (schemeStack S)} {y : TauCeti.AlgebraicGeometry.StackInGroupoids.Hom Y (schemeStack S)}
    (cart : IsTwoCartesian a b x y)
    (T : Scheme.{0}) (v w : U.toSchPseudofunctor.obj ⟨op T⟩)
    (l : (a.app ⟨op T⟩).toFunctor.obj v ⟶ (a.app ⟨op T⟩).toFunctor.obj w)
    (r : (b.app ⟨op T⟩).toFunctor.obj v ⟶ (b.app ⟨op T⟩).toFunctor.obj w) :
    ∃! f : v ⟶ w, (a.app ⟨op T⟩).toFunctor.map f = l ∧
      (b.app ⟨op T⟩).toFunctor.map f = r := by
  obtain ⟨cell, hequiv⟩ := cart.exists_lift_isEquivalence
  haveI : ((TauCeti.Stack.twoFiberProduct.lift x y a b cell).app ⟨op T⟩).toFunctor.IsEquivalence :=
    hequiv (op T)
  have ⟨pairHom, hpfst, hpsnd⟩ :
      ∃ φ : ((TauCeti.Stack.twoFiberProduct.lift x y a b cell).app ⟨op T⟩).toFunctor.obj v ⟶
        ((TauCeti.Stack.twoFiberProduct.lift x y a b cell).app ⟨op T⟩).toFunctor.obj w,
        φ.fst = l ∧ φ.snd = r :=
    ⟨{ fst := l, snd := r, w := schemeStack_hom_subsingleton _ _ _ }, rfl, rfl⟩
  have hl : (a.app ⟨op T⟩).toFunctor.map
      (((TauCeti.Stack.twoFiberProduct.lift x y a b cell).app ⟨op T⟩).toFunctor.preimage
        pairHom) = l :=
    (congrArg CategoricalPullback.Hom.fst (Functor.map_preimage _ pairHom)).trans hpfst
  have hr : (b.app ⟨op T⟩).toFunctor.map
      (((TauCeti.Stack.twoFiberProduct.lift x y a b cell).app ⟨op T⟩).toFunctor.preimage
        pairHom) = r :=
    (congrArg CategoricalPullback.Hom.snd (Functor.map_preimage _ pairHom)).trans hpsnd
  refine ⟨_, ⟨hl, hr⟩, fun g hg => ?_⟩
  apply CategoryTheory.Functor.map_injective
    (((TauCeti.Stack.twoFiberProduct.lift x y a b cell).app ⟨op T⟩).toFunctor)
  rw [Functor.map_preimage]
  apply CategoricalPullback.hom_ext
  · rw [hpfst]
    exact (TauCeti.Stack.twoFiberProduct.liftApp_map_fst x y a b cell ⟨op T⟩ g).trans hg.1
  · rw [hpsnd]
    exact (TauCeti.Stack.twoFiberProduct.liftApp_map_snd x y a b cell ⟨op T⟩ g).trans hg.2

end HodgeAtoms
