module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.pushforward_functor
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_public.sliceQuotientObjects

/-!
# The functor `h(φ)_U : [B/A](U) ⥤ [B'/A'](U)` on fibres

For a chain map `φ = (φ₀, φ₁)` from `d : A ⟶ B` to `d' : A' ⟶ B'` of sheaves of abelian groups and
an object `U` of the site, `h(φ)_U` is the functor `QuotientObject.pushforward` of the slice site
`J.over U` applied to the restrictions of `φ₀` and `φ₁` to `C/U`.

This restates, on TauCeti's torsors, the project's old `slice_pushforward`.
-/

@[expose] public section

universe w v u

open CategoryTheory Opposite

namespace HodgeAtoms.Stack

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {A B A' B' : Sheaf J AddCommGrpCat.{w}}

/-- `h(φ)_U : [B/A](U) ⥤ [B'/A'](U)`, the push-forward functor of the slice site `C/U` applied to
the restriction of the chain map `φ` to `C/U`. -/
@[blueprint "def.stack_layer.users.normal_cone.slice_pushforward"]
noncomputable def QuotientObject.slicePushforward {d : A ⟶ B} {d' : A' ⟶ B'} (φ₀ : A ⟶ A')
    (φ₁ : B ⟶ B') (comm : d ≫ φ₁ = φ₀ ≫ d') (U : C)
    [HasWeakSheafify (J.over U) (Type w)] [(J.over U).WEqualsLocallyBijective (Type w)] :
    sliceQuotientObjects J A B d U ⥤ sliceQuotientObjects J A' B' d' U :=
  QuotientObject.pushforward (J := J.over U) ((J.overPullback AddCommGrpCat U).map φ₀)
    ((J.overPullback AddCommGrpCat U).map φ₁)
    (by rw [← Functor.map_comp, ← Functor.map_comp, comm])

end HodgeAtoms.Stack
