module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.CategoryTheory.Sites.Descent.Discrete
public import Mathlib.CategoryTheory.Bicategory.NaturalTransformation.Pseudo

/-! # The morphism of presheaves underlying a map of discrete pseudofunctors

For presheaves of sets `X`, `Y` on any category `C`, a strong transformation
`m : Pseudofunctor.ofPresheaf X ⟶ Pseudofunctor.ofPresheaf Y` of their discrete pseudofunctors has an
underlying morphism of presheaves `X ⟶ Y`: a section `x` of `X` over `T` goes to the point of `Y(T)`
that the component functor of `m` over `T` sends `x` to.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite

namespace HodgeAtoms.Stack

universe w v u

/-- The morphism of presheaves `X ⟶ Y` underlying a strong transformation of the discrete
pseudofunctors of two presheaves of sets on a category `C`. Naturality holds because the
naturality 2-cells of `m` are morphisms in the discrete fibres of `Y`, hence equalities. -/
@[blueprint "def.stack_layer.discrete_hom"]
def homOfStrongTrans {C : Type u} [Category.{v} C] {X Y : Cᵒᵖ ⥤ Type w}
    (m : (Pseudofunctor.ofPresheaf.{w + 1} X).StrongTrans (Pseudofunctor.ofPresheaf.{w + 1} Y)) : X ⟶ Y where
  app c := TypeCat.ofHom fun x =>
    Pseudofunctor.ofPresheaf.objEquiv c ((m.app (.mk c)).toFunctor.obj ⟨⟨x⟩⟩)
  naturality c c' u := by
    ext x
    exact Pseudofunctor.ofPresheaf.eq_of_hom ((m.naturality u.toLoc).hom.toNatTrans.app ⟨⟨x⟩⟩)

end HodgeAtoms.Stack
