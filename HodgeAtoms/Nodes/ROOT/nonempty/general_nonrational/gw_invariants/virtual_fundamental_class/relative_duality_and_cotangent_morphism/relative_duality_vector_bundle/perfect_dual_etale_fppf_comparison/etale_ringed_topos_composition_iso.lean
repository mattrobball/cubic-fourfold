module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_composition_inverse_image_compatibility
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.invertible_two_morphism
public noncomputable section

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

/-- The induced comparison of ringed étale topoi for composition. -/
@[blueprint "etale_ringed_topos_composition_iso"]
def etaleRingedToposCompositionIso
    (f : StackInGroupoids.Hom Y X) (g : StackInGroupoids.Hom Z Y)
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y) (hZ : IsDeligneMumford Z) :
    Sheaf.RingedToposMorphism.Iso
      (inducedEtaleRingedToposMorphism (g.vcomp f) hX hZ)
      ((inducedEtaleRingedToposMorphism f hX hY).comp
        (inducedEtaleRingedToposMorphism g hY hZ)) :=
  Sheaf.RingedToposMorphism.Iso.mk (Sheaf.RingedToposMorphism.geometricIsoFromInverseImage
      (etaleCompositionGeometricInverseImageIso f g hX hY hZ))
    (private_decl% (etaleCompositionInverseImageIso_compatibility f g hX hY hZ))

end HodgeAtoms.Stack
