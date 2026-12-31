module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
public import Mathlib.Algebra.Homology.Monoidal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_derived_pullback_oplax_monoidal_public.localizationMonoidal

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry HomologicalComplex MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms

universe u w

attribute [local instance] HasDerivedCategory.standard

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

namespace SchemeFlatCochain




/-- The cochain-level monoidal localization over a ringed site with the standard derived
category. -/
@[instance_reducible]
def ringedSiteLocalizationMonoidal {C : Type u} [SmallCategory C]
    {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify J AddCommGrpCat.{u}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    (R : Sheaf J CommRingCat.{u}) :
    let A := SheafOfModules.{u} (ringCatSheaf R)
    letI : HasDerivedCategory.{u + 1} A := HasDerivedCategory.standard A
    letI := (sourceData R).monoidal
    letI : (sourceData R).flatKFlat.IsMonoidal := flat_kflat_monoidal_closure R
    letI := derived_monoidal_structure R
    (localizationData R).functor.Monoidal :=
  localizationMonoidal R


end SchemeFlatCochain


end HodgeAtoms
