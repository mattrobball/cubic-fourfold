module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import TauCeti.AlgebraicGeometry.Scheme.Normal

/-! # Normal Deligne–Mumford stacks

Normality of a stack on all schemes (any universe, no base), tested on every étale surjective
scheme atlas.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack.IntegralSubstack

universe u

/-- A (Deligne–Mumford) stack `Y` on all schemes is normal when every scheme `U` with a map
`h_U ⟶ Y` that is representable by algebraic spaces, étale and surjective (each read on étale
presentations) is a normal scheme: every local ring of `U` is an integrally closed domain. The
condition is imposed on all such atlases, not on a chosen one. -/
@[blueprint "def.stack_layer.users.concepts.is_normal_dm_stack"]
def IsNormalDMStack (Y : SchPseudofunctor.{u}) : Prop :=
  ∀ (U : Scheme.{u}) (p : (schemeStack U).toSchPseudofunctor.StrongTrans Y),
    IsRepresentableWith (HoldsViaSome @Etale) p →
      IsRepresentableWith (HoldsViaSome @Surjective) p →
        IsNormalScheme U

end HodgeAtoms.Stack.IntegralSubstack
