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





/-- The localization monoidal structure on the restriction of `DerivedCategory.Q` over a ringed site. -/
@[instance_reducible]
def quotientMonoidal {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify J AddCommGrpCat.{u}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    (R : Sheaf J CommRingCat.{u})
    [HasDerivedCategory.{w} (SheafOfModules.{u} (ringCatSheaf R))] :
    let A := SheafOfModules.{u} (ringCatSheaf R)
    letI := (sourceData R).monoidal
    letI : (sourceData R).flatKFlat.IsMonoidal := flat_kflat_monoidal_closure R
    letI := derived_monoidal_structure R
    ((sourceData R).flatKFlat.ι ⋙ DerivedCategory.Q).Monoidal := by
  let A := SheafOfModules.{u} (ringCatSheaf R)
  letI := (sourceData R).monoidal
  letI : (sourceData R).flatKFlat.IsMonoidal := private_decl% (flat_kflat_monoidal_closure R)
  letI : MonoidalCategory (DerivedCategory A) := derived_monoidal_structure R
  let L := (localizationData R).functor
  letI : L.Monoidal := localizationMonoidal R
  let e : L ≅ (sourceData R).flatKFlat.ι ⋙ DerivedCategory.Q :=
    Functor.isoWhiskerLeft (sourceData R).flatKFlat.ι (DerivedCategory.quotientCompQhIso A)
  exact Functor.Monoidal.transport e

end SchemeFlatCochain


end HodgeAtoms
