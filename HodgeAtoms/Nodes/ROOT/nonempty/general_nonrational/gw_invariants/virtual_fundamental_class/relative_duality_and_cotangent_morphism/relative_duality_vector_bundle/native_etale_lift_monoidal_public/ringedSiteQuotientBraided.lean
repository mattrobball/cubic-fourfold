module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_derived_pullback_oplax_monoidal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_symmetric_monoidal_tensor
public import TauCeti.Algebra.Homology.Monoidal.Braiding
public import StacksFrontier.CategoryTheory.Monoidal.BraidedFunctorTransport
public import Mathlib.CategoryTheory.Localization.Monoidal.Braided

public noncomputable section

open CategoryTheory MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms

set_option synthInstance.maxSize 512

/-- The flat-term K-flat quotient functor into the derived category of `R`-modules is braided
for the canonical Koszul braiding and `derived_symmetric_monoidal_tensor R`. -/
@[instance_reducible]
def ringedSiteQuotientBraided.{u, w}
    {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify J AddCommGrpCat.{u}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    (R : Sheaf J CommRingCat.{u})
    [HasDerivedCategory.{w} (SheafOfModules.{u} (ringCatSheaf R))] :
    let A := SheafOfModules.{u} (ringCatSheaf R)
    letI : MonoidalPreadditive A := TauCeti.SheafOfModules.monoidalPreadditive R
    letI : MonoidalCategory (DerivedCategory A) := derived_monoidal_structure R
    letI : SymmetricCategory (DerivedCategory A) := derived_symmetric_monoidal_tensor R
    letI : MonoidalCategory (CochainComplex A ℤ) := (SchemeFlatCochain.sourceData R).monoidal
    letI : SymmetricCategory (CochainComplex A ℤ) := TauCeti.koszulSymmetricCategory A
    let S := (SchemeFlatCochain.sourceData R).flatKFlat
    letI : S.IsMonoidal := flat_kflat_monoidal_closure R
    letI : (S.ι ⋙ DerivedCategory.Q (C := A)).Monoidal := SchemeFlatCochain.quotientMonoidal R
    (S.ι ⋙ DerivedCategory.Q (C := A)).Braided := by
  let A := SheafOfModules.{u} (ringCatSheaf R)
  letI : MonoidalPreadditive A := TauCeti.SheafOfModules.monoidalPreadditive R
  letI : MonoidalCategory (DerivedCategory A) := derived_monoidal_structure R
  letI : SymmetricCategory (DerivedCategory A) := derived_symmetric_monoidal_tensor R
  letI : MonoidalCategory (CochainComplex A ℤ) := (SchemeFlatCochain.sourceData R).monoidal
  letI : SymmetricCategory (CochainComplex A ℤ) := TauCeti.koszulSymmetricCategory A
  let S := (SchemeFlatCochain.sourceData R).flatKFlat
  letI : S.IsMonoidal := flat_kflat_monoidal_closure R
  let L := (SchemeFlatCochain.localizationData R).functor
  let W := (SchemeFlatCochain.localizationData R).weakEquivalences
  letI : W.IsMonoidal := flat_kflat_quasi_isomorphisms_monoidal R
  letI : L.IsLocalization W := (SchemeFlatCochain.localizationData R).isLocalization
  let Q : S.FullSubcategory ⥤ DerivedCategory A := S.ι ⋙ DerivedCategory.Q
  let e : L ≅ Q := Functor.isoWhiskerLeft S.ι (DerivedCategory.quotientCompQhIso A)
  letI : L.Monoidal := SchemeFlatCochain.localizationMonoidal R
  letI : Q.Monoidal := SchemeFlatCochain.quotientMonoidal R
  letI : L.Braided :=
    show (CategoryTheory.Localization.Monoidal.toMonoidalCategory L W
      (Iso.refl _)).Braided from inferInstance
  exact Stacks.CategoryTheory.Functor.Braided.transport e

end HodgeAtoms
