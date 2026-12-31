module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_ring_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.morphism_pair
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.ringed_inverse_direct_adjunction

/-!
# The induced morphism of small étale ringed topoi

New-layer restatement (stacks over all schemes of a universe `u`, no base) of the old
`inducedEtaleRingedToposMorphism` (stated there over `Spec ℂ` at universe 0; nothing in it uses
the complex numbers). The ringed-topos morphism notion and the inverse-image/direct-image
adjunction for sheaves of commutative rings are general category theory and are used as they are.
-/

@[expose] public noncomputable section

open CategoryTheory TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The canonical induced étale ringed-topos morphism of a morphism `g : X' ⟶ X` of
Deligne–Mumford stacks: its geometric component is the induced geometric morphism `g_et`
(`f_u` of the section-pair functor) and its structure map `g_et⁻¹ O_X ⟶ O_{X'}` is the adjoint
transpose of the structure-sheaf ring map `β_g : O_X ⟶ g_et,* O_{X'}`. -/
@[blueprint "def.stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism"]
def inducedEtaleRingedToposMorphism {X X' : StackInGroupoids.{u}} (g : StackInGroupoids.Hom X' X)
    (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X') :
    Sheaf.RingedToposMorphism (structureSheafCommRing X.toSchPseudofunctor)
      (structureSheafCommRing X'.toSchPseudofunctor) := by
  let geom := inducedEtaleGeometricMorphism g hX hX'
  exact {
    geometric := geom
    structureMap :=
      (Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction geom).homEquiv
        (structureSheafCommRing X.toSchPseudofunctor)
        (structureSheafCommRing X'.toSchPseudofunctor) |>.symm
        (structureSheafRingMap g hX hX') }

end HodgeAtoms.Stack
