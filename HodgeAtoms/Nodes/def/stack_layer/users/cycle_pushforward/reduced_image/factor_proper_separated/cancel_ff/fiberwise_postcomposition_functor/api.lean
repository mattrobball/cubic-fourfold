module

public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.factor_proper_separated.cancel_ff.fiberwise_postcomposition_functor
import all HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.factor_proper_separated.cancel_ff.fiberwise_postcomposition_functor

public section

open CategoryTheory Bicategory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open CategoryTheory.Limits
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The object of the postcomposition functor on a pullback object. -/
theorem twoFibreProductPostcompositionFunctor_obj
    {F G H : SchPseudofunctor.{u}} {T : Scheme.{u}}
    (δ : F ⟶ G) (g : G ⟶ H) (t : (schemeStack T).toSchPseudofunctor.StrongTrans G)
    (b : LocallyDiscrete Scheme.{u}ᵒᵖ)
    (x : CategoricalPullback (δ.app b).toFunctor (t.app b).toFunctor) :
    (twoFibreProductPostcompositionFunctor δ g t b).obj x =
      ⟨x.fst, x.snd, (g.app b).toFunctor.mapIso x.iso⟩ := by
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The first component of the postcomposition functor on a morphism. -/
theorem twoFibreProductPostcompositionFunctor_map_fst
    {F G H : SchPseudofunctor.{u}} {T : Scheme.{u}}
    (δ : F ⟶ G) (g : G ⟶ H) (t : (schemeStack T).toSchPseudofunctor.StrongTrans G)
    (b : LocallyDiscrete Scheme.{u}ᵒᵖ)
    {x y : CategoricalPullback (δ.app b).toFunctor (t.app b).toFunctor}
    (f : x ⟶ y) :
    ((twoFibreProductPostcompositionFunctor δ g t b).map f).fst =
      eqToHom (congrArg CategoricalPullback.fst (twoFibreProductPostcompositionFunctor_obj δ g t b x)) ≫
        f.fst ≫
        eqToHom (congrArg CategoricalPullback.fst (twoFibreProductPostcompositionFunctor_obj δ g t b y)).symm := by
  simp
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The second component of the postcomposition functor on a morphism. -/
theorem twoFibreProductPostcompositionFunctor_map_snd
    {F G H : SchPseudofunctor.{u}} {T : Scheme.{u}}
    (δ : F ⟶ G) (g : G ⟶ H) (t : (schemeStack T).toSchPseudofunctor.StrongTrans G)
    (b : LocallyDiscrete Scheme.{u}ᵒᵖ)
    {x y : CategoricalPullback (δ.app b).toFunctor (t.app b).toFunctor}
    (f : x ⟶ y) :
    ((twoFibreProductPostcompositionFunctor δ g t b).map f).snd =
      eqToHom (congrArg CategoricalPullback.snd (twoFibreProductPostcompositionFunctor_obj δ g t b x)) ≫
        f.snd ≫
        eqToHom (congrArg CategoricalPullback.snd (twoFibreProductPostcompositionFunctor_obj δ g t b y)).symm := by
  simp
  rfl

end HodgeAtoms.Stack
