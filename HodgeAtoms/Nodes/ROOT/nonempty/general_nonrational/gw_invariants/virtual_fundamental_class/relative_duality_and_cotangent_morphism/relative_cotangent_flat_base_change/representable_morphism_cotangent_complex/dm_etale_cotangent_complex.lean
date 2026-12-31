module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_complex_public.cotangentCochainComplexOfSheafMap
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Biproducts
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Monoidal

@[expose] public noncomputable section

open CategoryTheory TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u

local notation "EtaleRing" X:max =>
  ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X))

/-- The cotangent complex of the induced morphism of small étale ringed topoi.
For algebraic spaces this is the small-étale construction of the full relative
cotangent complex. -/
@[blueprint "dm_etale_cotangent_complex"]
def dmEtaleCotangentComplex {X S : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom X S) (hX : IsDeligneMumford X) (hS : IsDeligneMumford S)
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (EtaleRing X))] :
    DerivedCategory (SheafOfModules.{u + 1} (EtaleRing X)) :=
  ringedToposCotangentComplex.{u + 1}
    (A := structureSheafCommRing S.toSchPseudofunctor)
    (B := structureSheafCommRing X.toSchPseudofunctor)
    (inducedEtaleRingedToposMorphism f hS hX)

end HodgeAtoms.Stack
