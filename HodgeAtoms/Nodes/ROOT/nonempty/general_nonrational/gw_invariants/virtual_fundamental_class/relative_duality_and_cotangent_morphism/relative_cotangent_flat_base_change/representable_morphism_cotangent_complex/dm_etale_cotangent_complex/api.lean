module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_etale_cotangent_complex
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_complex_public.cotangentCochainComplexOfSheafMap.api

public section

open CategoryTheory TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u

/-- `dmEtaleCotangentComplex` is the image in the derived category of the cotangent cochain
complex of the structure map of the induced morphism of small etale ringed topoi. -/
theorem dmEtaleCotangentComplex_eq {X S : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom X S) (hX : IsDeligneMumford X) (hS : IsDeligneMumford S)
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X))))] :
    dmEtaleCotangentComplex f hX hS =
      DerivedCategory.Q.obj (cotangentCochainComplexOfSheafMap.{u + 1}
        (inducedEtaleRingedToposMorphism f hS hX).structureMap) :=
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The small-étale cotangent complex of a morphism of Deligne–Mumford stacks
has no cohomology in positive degrees. -/
theorem dmEtaleCotangentComplex_isLE {X S : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom X S) (hX : IsDeligneMumford X) (hS : IsDeligneMumford S)
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X))))] :
    (dmEtaleCotangentComplex f hX hS).IsLE 0 := by
  rw [dmEtaleCotangentComplex_eq]
  exact ringedToposCotangentComplex_isLE (inducedEtaleRingedToposMorphism f hS hX)

end HodgeAtoms.Stack
