module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack

/-! # Smooth surjective morphisms of Deligne–Mumford stacks

New-layer restatement (over all schemes of a universe `u`, no base) of the old node
`…smooth_surjective_dm_morphism_definition` (stated there over `Spec ℂ` at universe 0).
-/

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- For Deligne–Mumford stacks `X'` and `X` and any morphism of stacks `g : X' ⟶ X`, `g` is
smooth and surjective when there are a scheme `U` and an étale surjective atlas `p : h_U ⟶ X'`
(representable by algebraic spaces with étale and with surjective projections) such that
`p ≫ g` is representable by algebraic spaces with smooth and with surjective projections, each
read on étale presentations. No representability assumption is made on `g` itself. -/
@[blueprint "def.stack_layer.users.relative_duality.smooth_surjective_dm_morphism_definition"]
def SmoothSurjectiveDMStackHom {X' X : StackInGroupoids.{u}}
    (_hX' : IsDeligneMumford X') (_hX : IsDeligneMumford X)
    (g : StackInGroupoids.Hom X' X) : Prop :=
  ∃ (U : Scheme.{u}) (p : StackInGroupoids.Hom (schemeStack U) X'),
    IsRepresentableWith (HoldsViaSome @Etale) p ∧
    IsRepresentableWith (HoldsViaSome @Surjective) p ∧
    IsRepresentableWith (HoldsViaSome @Smooth) (p.vcomp g) ∧
    IsRepresentableWith (HoldsViaSome @Surjective) (p.vcomp g)

end HodgeAtoms.Stack
