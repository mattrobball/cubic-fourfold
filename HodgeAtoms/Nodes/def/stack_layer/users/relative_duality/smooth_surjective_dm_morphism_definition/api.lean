module

public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.smooth_surjective_dm_morphism_definition
import all HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.smooth_surjective_dm_morphism_definition

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- `SmoothSurjectiveDMStackHom hX' hX g` holds exactly when there are a scheme `U` and an
étale surjective atlas `p : h_U ⟶ X'` such that `p ≫ g` is representable by algebraic spaces
with smooth projections and with surjective projections, each read on étale presentations. -/
theorem smoothSurjectiveDMStackHom_iff {X' X : StackInGroupoids.{u}}
    (hX' : IsDeligneMumford X') (hX : IsDeligneMumford X)
    (g : StackInGroupoids.Hom X' X) :
    SmoothSurjectiveDMStackHom hX' hX g ↔
      ∃ (U : Scheme.{u}) (p : StackInGroupoids.Hom (schemeStack U) X'),
        IsRepresentableWith (HoldsViaSome @Etale) p ∧
        IsRepresentableWith (HoldsViaSome @Surjective) p ∧
        IsRepresentableWith (HoldsViaSome @Smooth) (p.vcomp g) ∧
        IsRepresentableWith (HoldsViaSome @Surjective) (p.vcomp g) :=
  Iff.rfl

end HodgeAtoms.Stack
