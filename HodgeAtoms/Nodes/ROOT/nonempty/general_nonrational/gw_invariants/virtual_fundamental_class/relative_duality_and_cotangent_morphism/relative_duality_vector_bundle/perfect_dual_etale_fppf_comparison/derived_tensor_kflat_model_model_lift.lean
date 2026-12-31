module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Homology.Monoidal.KFlat.DerivedTensor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_symmetric_monoidal_tensor.derived_monoidal_structure
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_derived_pullback_oplax_monoidal_public.localizationData

@[expose] public noncomputable section

open CategoryTheory HomologicalComplex MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)

set_option synthInstance.maxSize 512

namespace HodgeAtoms

universe u w

@[blueprint "derived_tensor_kflat_model_model_lift"]
theorem derivedTensorKFlatModelModelLift
    {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    (R : Sheaf J CommRingCat.{u})
    [HasDerivedCategory.{w} (SheafOfModules.{u} (ringCatSheaf R))]
    (P : CochainComplex (SheafOfModules.{u} (ringCatSheaf R)) ℤ) [P.IsKFlat]
    (hP : ∀ n, Flat R (P.X n)) :
    letI := (SchemeFlatCochain.sourceData R).monoidal
    let Pc := (SchemeFlatCochain.sourceData R).flatKFlat
    let L := (SchemeFlatCochain.localizationData R).functor
    let W := (SchemeFlatCochain.localizationData R).weakEquivalences
    let X : Pc.FullSubcategory := ⟨P, ⟨inferInstanceAs P.IsKFlat, hP⟩⟩
    letI : Pc.IsMonoidal := flat_kflat_monoidal_closure R
    letI : W.IsMonoidal := flat_kflat_quasi_isomorphisms_monoidal R
    letI : L.IsLocalization W := flatCochainLocalization R
    letI := derived_monoidal_structure R
    Nonempty (L ⋙ CochainComplex.kFlatTensor P ≅ MonoidalCategory.tensorLeft X ⋙ L) := by
  letI := (SchemeFlatCochain.sourceData R).monoidal
  let Pc := (SchemeFlatCochain.sourceData R).flatKFlat
  let L := (SchemeFlatCochain.localizationData R).functor
  let W := (SchemeFlatCochain.localizationData R).weakEquivalences
  let X : Pc.FullSubcategory := ⟨P, ⟨inferInstanceAs P.IsKFlat, hP⟩⟩
  letI : Pc.IsMonoidal := flat_kflat_monoidal_closure R
  letI : W.IsMonoidal := flat_kflat_quasi_isomorphisms_monoidal R
  letI : L.IsLocalization W := flatCochainLocalization R
  letI := derived_monoidal_structure R
  let A := SheafOfModules.{u} (ringCatSheaf R)
  let eL : L ≅ Pc.ι ⋙ DerivedCategory.Q :=
    Functor.isoWhiskerLeft Pc.ι (DerivedCategory.quotientCompQhIso A)
  have hTensor : MonoidalCategory.tensorLeft X ⋙ Pc.ι ≅
      Pc.ι ⋙ MonoidalCategory.tensorLeft P := Iso.refl _
  exact ⟨Functor.isoWhiskerRight eL (CochainComplex.kFlatTensor P) ≪≫
    (Functor.associator Pc.ι DerivedCategory.Q (CochainComplex.kFlatTensor P)).symm ≪≫
    Functor.isoWhiskerLeft Pc.ι P.kFlatTensorModelIso ≪≫
    (Functor.associator Pc.ι (MonoidalCategory.tensorLeft P) DerivedCategory.Q) ≪≫
    Functor.isoWhiskerRight hTensor.symm DerivedCategory.Q ≪≫
    (Functor.associator (MonoidalCategory.tensorLeft X) Pc.ι DerivedCategory.Q).symm ≪≫
    Functor.isoWhiskerLeft (MonoidalCategory.tensorLeft X) eL.symm⟩

end HodgeAtoms
