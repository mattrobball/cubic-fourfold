module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom
public import HodgeAtoms.Nodes.«def».stack_layer.of_alg_space
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory
public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo

import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.homOfEq
import TauCeti.AlgebraicGeometry.Stack.Yoneda

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- In a 2-Cartesian square of stacks over an algebraic space `N`, two morphisms
`p₁, p₂ : schemeStack V ⟶ W` whose composites into `X` are related by a modification and
whose composites into `schemeStack U` induce the same scheme morphism `V ⟶ U` are related
by a modification `p₁ ⟶ p₂`. -/
@[blueprint "HodgeAtoms.Stack.modification_lift_of_isTwoCartesian"]
theorem modification_lift_of_isTwoCartesian
    {W X : StackInGroupoids.{u}} {U : Scheme.{u}} {N : AlgSpace.{u}}
    (g : StackInGroupoids.Hom W X)
    (w : StackInGroupoids.Hom W (schemeStack U))
    (π : StackInGroupoids.Hom X (ofAlgSpace N))
    (f : StackInGroupoids.Hom (schemeStack U) (ofAlgSpace N))
    (hcart : IsTwoCartesian g w π f)
    {V : Scheme.{u}}
    (p₁ p₂ : StackInGroupoids.Hom (schemeStack V) W)
    (hX : Nonempty (Pseudofunctor.StrongTrans.Modification (p₁.vcomp g) (p₂.vcomp g)))
    (hU : yoneda.preimage (homOfStrongTrans (p₁.vcomp w)) =
      yoneda.preimage (homOfStrongTrans (p₂.vcomp w))) :
    Nonempty (Pseudofunctor.StrongTrans.Modification p₁ p₂) := by
  classical
  rcases hcart with ⟨⟨_, _, _, apex, fst, snd, comm, hEq⟩, hapex, hfst, hsnd⟩
  subst hapex
  have hfst' : g = fst := (eq_of_heq hfst).symm
  have hsnd' : w = snd := (eq_of_heq hsnd).symm
  rcases hfst' with rfl
  rcases hsnd' with rfl
  let E := StackInGroupoids.yonedaEquiv V W
  let x₁ : W.toSchPseudofunctor.obj ⟨op V⟩ := E.functor.obj p₁
  let x₂ : W.toSchPseudofunctor.obj ⟨op V⟩ := E.functor.obj p₂
  obtain ⟨μX⟩ := hX
  let α : (g.app ⟨op V⟩).toFunctor.obj x₁ ⟶ (g.app ⟨op V⟩).toFunctor.obj x₂ :=
    (μX.app ⟨op V⟩).toNatTrans.app
      (show ULift.{u + 1} (Discrete (V ⟶ V)) from ⟨⟨𝟙 V⟩⟩)
  have hptU : ∀ p : StackInGroupoids.Hom (schemeStack V) W,
      pt (yoneda.obj U) ((w.app ⟨op V⟩).toFunctor.obj (E.functor.obj p)) =
        yoneda.preimage (homOfStrongTrans (p.vcomp w)) := fun p => by
    have hy := yoneda.map_preimage (homOfStrongTrans (p.vcomp w))
    have hc := congrArg (fun k : yoneda.obj V ⟶ yoneda.obj U => k.app (op V) (𝟙 V)) hy
    exact hc.symm.trans (show 𝟙 V ≫ _ = _ from Category.id_comp _)
  have hEqU : pt (yoneda.obj U) ((w.app ⟨op V⟩).toFunctor.obj x₁) =
      pt (yoneda.obj U) ((w.app ⟨op V⟩).toFunctor.obj x₂) :=
    (hptU p₁).trans (hU.trans (hptU p₂).symm)
  let β : (w.app ⟨op V⟩).toFunctor.obj x₁ ⟶ (w.app ⟨op V⟩).toFunctor.obj x₂ :=
    homOfEq (yoneda.obj U) hEqU
  let F := (CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback
      (π.app ⟨op V⟩).toFunctor (f.app ⟨op V⟩).toFunctor (W.toSchPseudofunctor.obj ⟨op V⟩)).obj
    ({ fst := (g.app ⟨op V⟩).toFunctor
       snd := (w.app ⟨op V⟩).toFunctor
       iso := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp comm ⟨op V⟩) } :
      CategoricalPullback.CatCommSqOver (π.app ⟨op V⟩).toFunctor (f.app ⟨op V⟩).toFunctor
        (W.toSchPseudofunctor.obj ⟨op V⟩))
  have : F.IsEquivalence := hEq (op V)
  let φ : F.obj x₁ ⟶ F.obj x₂ :=
    { fst := α
      snd := β
      w := Subsingleton.elim _ _ }
  let γ : x₁ ⟶ x₂ := F.preimage φ
  let m := E.fullyFaithfulFunctor.preimage (X := p₁) (Y := p₂) γ
  exact ⟨m.as⟩

end HodgeAtoms.Stack
