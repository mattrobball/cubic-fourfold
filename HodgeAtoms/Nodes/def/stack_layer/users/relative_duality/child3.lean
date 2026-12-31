module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.smooth_surjective_dm_morphism_definition
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.child3.atlas_implies_representable
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.child3.representable_implies_atlas

/-! # Smooth surjective morphisms of Deligne–Mumford stacks: atlas form and representable form agree

New-layer restatement (over all schemes of a universe `u`, no base) of the old node
`…smooth_surjective_dm_morphism_definition.child3` (stated there for pseudofunctors on schemes
over `Spec ℂ` at universe 0).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Let `g : X' ⟶ X` be a morphism of Deligne–Mumford stacks that is representable by algebraic
spaces. Then the atlas definition of "smooth and surjective" (some étale surjective atlas
`p : h_U ⟶ X'` from a scheme with `p ≫ g` smooth and surjective) agrees with the representable
definition (`g` representable by algebraic spaces with smooth and with surjective projections,
read on étale presentations). -/
@[blueprint "def.stack_layer.users.relative_duality.child3"]
theorem smoothSurjectiveDMStackHom_representable_agreement {X' X : StackInGroupoids.{u}}
    (hX' : IsDeligneMumford X') (hX : IsDeligneMumford X)
    (g : StackInGroupoids.Hom X' X)
    (hrep : IsRepresentableWith (fun _ _ _ => True) g) :
    (SmoothSurjectiveDMStackHom hX' hX g ↔
      (IsRepresentableWith (fun _ _ _ => True) g ∧
       IsRepresentableWith (HoldsViaSome @Smooth) g ∧
       IsRepresentableWith (HoldsViaSome @Surjective) g)) := by
  constructor
  · exact smoothSurjectiveDMStackHom_atlas_implies_representable hX' hX g hrep
  · intro hproperties
    exact smoothSurjectiveDMStackHom_representable_implies_atlas hX' hX g hrep
      hproperties.2.1 hproperties.2.2

end HodgeAtoms.Stack
