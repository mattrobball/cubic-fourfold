module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.algebraic_stack

/-! # Deligne–Mumford stacks

A Deligne–Mumford stack over all schemes of a universe `u`: an algebraic stack (TauCeti's
`StackInGroupoids`, any universe, no base) that has an étale atlas, i.e. a scheme `U` with a map
`h_U ⟶ X` representable by algebraic spaces, étale and surjective (Stacks Project, Tag 03YO, with
base `Spec ℤ`). Name: TauCeti's planned `IsDeligneMumford`, in this project's namespace.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms

universe u

open Stack in
/-- A stack in groupoids `X` over all schemes is a Deligne–Mumford stack: it is an algebraic
stack and there are a scheme `U` and a strong transformation `h_U ⟶ X` from the stack of `U`
that is representable by algebraic spaces with étale projections and with surjective
projections, each read on étale presentations. -/
@[blueprint "def.stack_layer.deligne_mumford_stack"]
structure IsDeligneMumford (X : StackInGroupoids.{u}) : Prop where
  /-- `X` is an algebraic stack. -/
  isAlgebraicStack : IsAlgebraicStack X
  /-- `X` has an étale surjective atlas from a scheme. -/
  exists_etale_atlas : ∃ (U : Scheme.{u}) (p : StackInGroupoids.Hom (schemeStack U) X),
    IsRepresentableWith (HoldsViaSome @Etale) p ∧ IsRepresentableWith (HoldsViaSome @Surjective) p

end HodgeAtoms
