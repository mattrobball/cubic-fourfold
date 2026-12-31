module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_identity_inverse_image_compatibility
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.invertible_two_morphism
@[expose] public noncomputable section

open CategoryTheory Opposite TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

open CategoryTheory.Limits TauCeti.AlgebraicGeometry.Spaces
open Bicategory
open scoped Bicategory

set_option quotPrecheck false in
local notation "Site(" X ")" => AlgebraicSpaceEtaleObject (X).toSchPseudofunctor
set_option quotPrecheck false in
local notation "J(" X ")" => etaleTopology (X).toSchPseudofunctor
local notation "SpaceMap" => HodgeAtoms.Stack.ofPresheafHom

variable {X Y Z : StackInGroupoids.{u}}

/-- The induced comparison of ringed étale topoi for identity. -/
@[blueprint "etale_ringed_topos_identity_iso"]
def etaleRingedToposIdentityIso
    (X : StackInGroupoids.{u}) (hX : IsDeligneMumford X) :
    Sheaf.RingedToposMorphism.Iso
      (inducedEtaleRingedToposMorphism (Pseudofunctor.StrongTrans.id X.toSchPseudofunctor) hX hX)
      (Sheaf.RingedToposMorphism.id
        (structureSheafCommRing X.toSchPseudofunctor)) :=
  Sheaf.RingedToposMorphism.Iso.mk (Sheaf.RingedToposMorphism.geometricIsoFromInverseImage (etaleIdentityInverseImageIso hX))
    (private_decl% (etaleIdentityInverseImageIso_compatibility hX))

end HodgeAtoms.Stack
