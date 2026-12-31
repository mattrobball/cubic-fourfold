module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_symmetric_monoidal_tensor.derived_monoidal_structure
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_derived_pullback_oplax_monoidal_public.localizationData


@[expose] public noncomputable section

open CategoryTheory
open TauCeti.SheafOfModules (ringCatSheaf)

set_option synthInstance.maxSize 512

namespace HodgeAtoms

open SchemeFlatCochain

universe u w

@[blueprint "derived_tensor_kflat_model_monoidal_lift", instance_reducible]
def derivedTensorKFlatModelMonoidalLift
    {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    (R : Sheaf J CommRingCat.{u})
    [HasDerivedCategory.{w} (SheafOfModules.{u} (ringCatSheaf R))]
    (P : CochainComplex (SheafOfModules.{u} (ringCatSheaf R)) ℤ) [P.IsKFlat]
    (hP : ∀ n, Flat R (P.X n)) :
    letI := (sourceData R).monoidal
    letI : (sourceData R).flatKFlat.IsMonoidal := flat_kflat_monoidal_closure R
    let L := (localizationData R).functor
    let W := (localizationData R).weakEquivalences
    let X : (sourceData R).flatKFlat.FullSubcategory := ⟨P,
      ⟨(show CochainComplex.IsKFlat P from inferInstance), hP⟩⟩
    letI := derived_monoidal_structure R
    Localization.Lifting L W
      (MonoidalCategory.tensorLeft X ⋙ L)
      (MonoidalCategory.tensorLeft (L.obj X)) := by
  letI := (sourceData R).monoidal
  letI : (sourceData R).flatKFlat.IsMonoidal := private_decl% (flat_kflat_monoidal_closure R)
  let L := (localizationData R).functor
  let W := (localizationData R).weakEquivalences
  let X : (sourceData R).flatKFlat.FullSubcategory := ⟨P,
    ⟨(show CochainComplex.IsKFlat P from inferInstance), hP⟩⟩
  letI : W.IsMonoidal := private_decl% (flat_kflat_quasi_isomorphisms_monoidal R)
  letI : L.IsLocalization W := private_decl% (flatCochainLocalization R)
  letI := derived_monoidal_structure R
  exact Localization.Monoidal.instLiftingLocalizedMonoidalToMonoidalCategoryCompTensorLeftObjFunctorTensorBifunctor
    L W (Iso.refl _) X

end HodgeAtoms
