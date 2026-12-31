module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Basic
public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct

/-! # A representation of a 2-fibre product `F ×_G h_T` by an algebraic space

For pseudofunctors `F G` on all schemes (TauCeti's `SchPseudofunctor`), a strong transformation
`f : F ⟶ G`, a scheme `T` and `t : h_T ⟶ G`, the data exhibiting the 2-fibre product
`F ×_G h_T` (fibres: Mathlib's categorical pullbacks of `f_b` and `t_b`) as an algebraic space.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry Limits TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- A representation of the full 2-fibre product `F ×_G h_T` by an algebraic space `X`: for every
scheme `b` an equivalence from the discrete category on `X(b)` to the categorical pullback of
`f_b` and `t_b`, compatible with restriction up to natural isomorphism. When both inputs are
maps from `h_T`, this represents the full iso-comma product; the relative isomorphism presheaf is
the equalizer of its two projections to `h_T`. -/
@[blueprint "def.stack_layer.space_representation"]
structure SpaceRep {F G : SchPseudofunctor.{u}} (f : F.StrongTrans G) {T : Scheme.{u}}
    (t : (schemeStack T).toSchPseudofunctor.StrongTrans G) where
  /-- the representing algebraic space, a presheaf of sets on schemes -/
  space : SchemePresheaf.{u}
  isAlgebraicSpace : IsAlgebraicSpace space
  /-- the comparison functor on the fibre over `b` -/
  equiv : ∀ b : Scheme.{u}ᵒᵖ, (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} space).obj ⟨b⟩ ⥤
    CategoricalPullback (f.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor
  isEquivalence : ∀ b : Scheme.{u}ᵒᵖ, (equiv b).IsEquivalence
  /-- compatibility with restriction along `u : b ⟶ b'`, up to natural isomorphism -/
  naturality : ∀ {b b' : Scheme.{u}ᵒᵖ} (u : b ⟶ b'),
    ((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} space).map u.toLoc).toFunctor ⋙ equiv b' ≅
      equiv b ⋙ TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f t u

end HodgeAtoms.Stack
