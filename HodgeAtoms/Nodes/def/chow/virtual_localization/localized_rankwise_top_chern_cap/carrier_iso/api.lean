module

public import HodgeAtoms.Nodes.«def».chow.virtual_localization.localized_rankwise_top_chern_cap.carrier_iso
import all HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.to_etale_iso_of_carrier_iso

public noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack

namespace HodgeAtoms

universe u

/-- The hom component of the étale sheaf isomorphism induced by a carrier isomorphism is the map of `toEtaleMap`. -/
theorem stackFiniteLocallyFree_toEtaleIso_of_carrierIso_hom
    {Y : StackInGroupoids.{u}} {A B : StackFiniteLocallyFreeModule Y} (e : A.carrier ≅ B.carrier) :
    (stackFiniteLocallyFree_toEtaleIso_of_carrierIso e).hom = stackFiniteLocallyFree_toEtaleMap e.hom := by
  rfl

/-- The inverse component of the étale sheaf isomorphism induced by a carrier isomorphism is the map of `toEtaleMap`. -/
theorem stackFiniteLocallyFree_toEtaleIso_of_carrierIso_inv
    {Y : StackInGroupoids.{u}} {A B : StackFiniteLocallyFreeModule Y} (e : A.carrier ≅ B.carrier) :
    (stackFiniteLocallyFree_toEtaleIso_of_carrierIso e).inv = stackFiniteLocallyFree_toEtaleMap e.inv := by
  rfl

/-- The hom component of the pulled-back carrier isomorphism is the pullback map. -/
theorem stackFiniteLocallyFree_pullbackCarrierIso_hom {W Z : StackInGroupoids.{u}}
    (p : StackInGroupoids.Hom W Z) {A B : StackFiniteLocallyFreeModule Z}
    (e : A.carrier ≅ B.carrier) :
    (stackFiniteLocallyFree_pullbackCarrierIso p e).hom =
      stackFiniteLocallyFree_pullbackMap p e.hom := by
  rfl

/-- The inverse component of the pulled-back carrier isomorphism is the pullback map. -/
theorem stackFiniteLocallyFree_pullbackCarrierIso_inv {W Z : StackInGroupoids.{u}}
    (p : StackInGroupoids.Hom W Z) {A B : StackFiniteLocallyFreeModule Z}
    (e : A.carrier ≅ B.carrier) :
    (stackFiniteLocallyFree_pullbackCarrierIso p e).inv =
      stackFiniteLocallyFree_pullbackMap p e.inv := by
  rfl

end HodgeAtoms
