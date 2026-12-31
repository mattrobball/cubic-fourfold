module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.pt
public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct

/-! # Actions of the groupoid `h_U ×_G h_U` on a scheme over `U`

For a morphism `p : h_U ⟶ G` from a scheme to a pseudofunctor on schemes and a morphism of schemes
`q : U' ⟶ U`, an action of the groupoid `h_U ×_G h_U ⇉ h_U` on `U'` over `U`, written on points.
It is a descent datum on `U'` relative to `p`.
-/

public section

open CategoryTheory Opposite AlgebraicGeometry Limits TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- An action of the groupoid `h_U ×_G h_U ⇉ h_U` of `p : h_U ⟶ G` on `q : U' ⟶ U`: for every
scheme `T`, every point `w = (a, b, φ : p(a) ≅ p(b))` of `h_U ×_G h_U` over `T` and every `T`-point
`t` of `U'` over `a`, a `T`-point `act w t` of `U'` over `b`, compatible with restriction, with
identities and with composition. -/
@[blueprint "def.stack_layer.users.chow_quotient.normalization_from_coarse_affine_source_descent_cover_action"]
structure AtlasAction {G : SchPseudofunctor.{u}} {U U' : Scheme.{u}}
    (p : (schemeStack U).toSchPseudofunctor.StrongTrans G) (q : U' ⟶ U) where
  /-- The point of `U'` over `b` obtained from a point of `U'` over `a` and `φ : p(a) ≅ p(b)`. -/
  act {T : Scheme.{u}}
    (w : CategoricalPullback (p.app ⟨op T⟩).toFunctor (p.app ⟨op T⟩).toFunctor)
    (t : T ⟶ U') (ht : t ≫ q = pt (yoneda.obj U) w.fst) : T ⟶ U'
  act_comp {T : Scheme.{u}}
    (w : CategoricalPullback (p.app ⟨op T⟩).toFunctor (p.app ⟨op T⟩).toFunctor)
    (t : T ⟶ U') (ht : t ≫ q = pt (yoneda.obj U) w.fst) :
    act w t ht ≫ q = pt (yoneda.obj U) w.snd
  act_id {T : Scheme.{u}} (a : (schemeStack U).toSchPseudofunctor.obj ⟨op T⟩)
    (t : T ⟶ U') (ht : t ≫ q = pt (yoneda.obj U) a) :
    act ⟨a, a, Iso.refl _⟩ t ht = t
  act_act {T : Scheme.{u}} (a b c : (schemeStack U).toSchPseudofunctor.obj ⟨op T⟩)
    (φ : (p.app ⟨op T⟩).toFunctor.obj a ≅ (p.app ⟨op T⟩).toFunctor.obj b)
    (ψ : (p.app ⟨op T⟩).toFunctor.obj b ≅ (p.app ⟨op T⟩).toFunctor.obj c)
    (t : T ⟶ U') (ht : t ≫ q = pt (yoneda.obj U) a) :
    act ⟨b, c, ψ⟩ (act ⟨a, b, φ⟩ t ht) (act_comp ⟨a, b, φ⟩ t ht) = act ⟨a, c, φ ≪≫ ψ⟩ t ht
  act_naturality {T T' : Scheme.{u}} (g : T' ⟶ T)
    (w : CategoricalPullback (p.app ⟨op T⟩).toFunctor (p.app ⟨op T⟩).toFunctor)
    (t : T ⟶ U') (ht : t ≫ q = pt (yoneda.obj U) w.fst) :
    act ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} p p g.op).obj w) (g ≫ t)
      ((Category.assoc g t q).trans (congrArg (g ≫ ·) ht)) = g ≫ act w t ht

end HodgeAtoms.Stack
