module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.pt

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u v

/-- The canonical invertible 2-cell induced on representable stacks by a
Cartesian square of schemes. -/
def schemeStackSquareCell {C S C' S' : Scheme.{u}}
    (f : C ⟶ S) (g : S' ⟶ S) (f' : C' ⟶ S') (g' : C' ⟶ C)
    (sq : IsPullback g' f' f g) :
    @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := (schemeStack C').toSchPseudofunctor) (G := (schemeStack S).toSchPseudofunctor))
      ((schemeStackMap g').vcomp (schemeStackMap f))
      ((schemeStackMap f').vcomp (schemeStackMap g)) :=
  eqToIso ((schemeStackMap_comp_eq g' f).symm.trans
    ((congrArg schemeStackMap sq.w).trans (schemeStackMap_comp_eq f' g)))

attribute [local instance] CategoryTheory.uliftCategory

section ComparisonHelpers

open Limits Opposite




example {C S : Scheme.{u}} (f : C ⟶ S) (T : Scheme.{u}) (y : (schemeStack C).toSchPseudofunctor.obj ⟨op T⟩) :
    pt (yoneda.obj S) (((schemeStackMap f).app ⟨op T⟩).toFunctor.obj y) = pt (yoneda.obj C) y ≫ f := rfl






end ComparisonHelpers


end HodgeAtoms.Stack
