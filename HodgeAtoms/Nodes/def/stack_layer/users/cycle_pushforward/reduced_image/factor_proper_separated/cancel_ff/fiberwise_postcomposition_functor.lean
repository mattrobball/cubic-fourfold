module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic

public section

open CategoryTheory Bicategory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open CategoryTheory.Limits
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The functor induced on categorical pullbacks by postcomposition with `g`. -/
@[blueprint "reduced_image.factor_proper_separated.cancel_ff.fiberwise_postcomposition_functor"]
def twoFibreProductPostcompositionFunctor
    {F G H : SchPseudofunctor.{u}} {T : Scheme.{u}}
    (δ : F ⟶ G) (g : G ⟶ H) (t : (schemeStack T).toSchPseudofunctor.StrongTrans G)
    (b : LocallyDiscrete Scheme.{u}ᵒᵖ) :
    CategoricalPullback (δ.app b).toFunctor (t.app b).toFunctor ⥤
      CategoricalPullback ((δ ≫ g).app b).toFunctor ((t ≫ g).app b).toFunctor := by
  exact {
    obj := fun x => ⟨x.fst, x.snd, (g.app b).toFunctor.mapIso x.iso⟩
    map := fun {x y} f => ⟨f.fst, f.snd, by
      change (g.app b).toFunctor.map ((δ.app b).toFunctor.map f.fst) ≫
          (g.app b).toFunctor.map y.iso.hom =
        (g.app b).toFunctor.map x.iso.hom ≫
          (g.app b).toFunctor.map ((t.app b).toFunctor.map f.snd)
      rw [← Functor.map_comp, ← Functor.map_comp]
      exact congrArg (g.app b).toFunctor.map f.w⟩
  }

end HodgeAtoms.Stack
