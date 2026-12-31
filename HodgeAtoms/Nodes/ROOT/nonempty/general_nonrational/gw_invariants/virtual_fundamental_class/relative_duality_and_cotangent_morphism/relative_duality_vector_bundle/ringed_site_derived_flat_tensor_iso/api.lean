module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.ringed_site_derived_flat_tensor_iso
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.ringed_site_derived_flat_tensor_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_derived_pullback_oplax_monoidal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_derived_pullback_oplax_monoidal_public.sourceData

public section

open CategoryTheory MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms

set_option synthInstance.maxSize 512 in
/-- Naturality of the localization tensorator on flat-term K-flat complexes. -/
theorem ringedSiteDerivedFlatTensorIso_naturality.{u, w} {C : Type u} [SmallCategory C]
    {J : GrothendieckTopology C} [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify J AddCommGrpCat.{u}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    (R : Sheaf J CommRingCat.{u})
    [HasDerivedCategory.{w} (SheafOfModules.{u} (ringCatSheaf R))]
    {K M K' M' : CochainComplex (SheafOfModules.{u} (ringCatSheaf R)) ℤ}
    (f : K ⟶ K') (g : M ⟶ M') :
    let A := SheafOfModules.{u} (ringCatSheaf R)
    letI : MonoidalPreadditive A := TauCeti.SheafOfModules.monoidalPreadditive R
    letI : MonoidalCategory (DerivedCategory A) := derived_monoidal_structure R
    ∀ (hK : K.IsKFlat ∧ ∀ i, _root_.Flat R (K.X i))
      (hM : M.IsKFlat ∧ ∀ i, _root_.Flat R (M.X i))
      (hK' : K'.IsKFlat ∧ ∀ i, _root_.Flat R (K'.X i))
      (hM' : M'.IsKFlat ∧ ∀ i, _root_.Flat R (M'.X i)),
    (DerivedCategory.Q.map f ⊗ₘ DerivedCategory.Q.map g) ≫
        (ringedSiteDerivedFlatTensorIso R K' M' hK' hM').hom =
      (ringedSiteDerivedFlatTensorIso R K M hK hM).hom ≫
        DerivedCategory.Q.map (HomologicalComplex.tensorHom f g) := by
  intro A hK hM hK' hM'
  letI : MonoidalCategory (DerivedCategory A) := derived_monoidal_structure R
  letI : MonoidalCategory (CochainComplex A ℤ) := (SchemeFlatCochain.sourceData R).monoidal
  let S := (SchemeFlatCochain.sourceData R).flatKFlat
  letI : S.IsMonoidal := flat_kflat_monoidal_closure R
  let Q : S.FullSubcategory ⥤ DerivedCategory A := S.ι ⋙ DerivedCategory.Q
  letI : Q.Monoidal := SchemeFlatCochain.quotientMonoidal.{u, w} R
  let a : (⟨K, hK⟩ : S.FullSubcategory) ⟶ ⟨K', hK'⟩ := S.homMk f
  let b : (⟨M, hM⟩ : S.FullSubcategory) ⟶ ⟨M', hM'⟩ := S.homMk g
  exact Functor.LaxMonoidal.μ_natural Q a b


set_option synthInstance.maxSize 512 in
/-- Associator coherence for the localization tensorator on flat-term K-flat complexes. -/
theorem ringedSiteDerivedFlatTensorIso_assoc_coherence.{u, w} {C : Type u} [SmallCategory C]
    {J : GrothendieckTopology C} [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify J AddCommGrpCat.{u}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    (R : Sheaf J CommRingCat.{u})
    [HasDerivedCategory.{w} (SheafOfModules.{u} (ringCatSheaf R))]
    {K M P : CochainComplex (SheafOfModules.{u} (ringCatSheaf R)) ℤ}
    (hK : K.IsKFlat ∧ ∀ i, _root_.Flat R (K.X i))
    (hM : M.IsKFlat ∧ ∀ i, _root_.Flat R (M.X i))
    (hP : P.IsKFlat ∧ ∀ i, _root_.Flat R (P.X i))
    (hKM : CochainComplex.IsKFlat (HomologicalComplex.tensorObj K M) ∧
      ∀ i, _root_.Flat R ((HomologicalComplex.tensorObj K M).X i))
    (hMP : CochainComplex.IsKFlat (HomologicalComplex.tensorObj M P) ∧
      ∀ i, _root_.Flat R ((HomologicalComplex.tensorObj M P).X i)) :
    let A := SheafOfModules.{u} (ringCatSheaf R)
    letI : MonoidalPreadditive A := TauCeti.SheafOfModules.monoidalPreadditive R
    letI : MonoidalCategory (DerivedCategory A) := derived_monoidal_structure R
    letI : MonoidalCategory (CochainComplex (SheafOfModules.{u} (ringCatSheaf R)) ℤ) := (SchemeFlatCochain.sourceData R).monoidal
    ((ringedSiteDerivedFlatTensorIso R K M hK hM).hom ⊗ₘ
        𝟙 (DerivedCategory.Q.obj P)) ≫
        (ringedSiteDerivedFlatTensorIso R (HomologicalComplex.tensorObj K M) P hKM hP).hom ≫
        DerivedCategory.Q.map (α_ K M P).hom =
      (α_ (DerivedCategory.Q.obj K) (DerivedCategory.Q.obj M)
          (DerivedCategory.Q.obj P)).hom ≫
        (𝟙 (DerivedCategory.Q.obj K) ⊗ₘ
          (ringedSiteDerivedFlatTensorIso R M P hM hP).hom) ≫
        (ringedSiteDerivedFlatTensorIso R K (HomologicalComplex.tensorObj M P) hK hMP).hom := by
  letI : MonoidalCategory (DerivedCategory (SheafOfModules.{u} (ringCatSheaf R))) :=
    derived_monoidal_structure R
  letI : MonoidalCategory (CochainComplex (SheafOfModules.{u} (ringCatSheaf R)) ℤ) :=
    (SchemeFlatCochain.sourceData R).monoidal
  letI : (SchemeFlatCochain.sourceData R).flatKFlat.IsMonoidal :=
    flat_kflat_monoidal_closure R
  letI : (((SchemeFlatCochain.sourceData R).flatKFlat).ι ⋙
      DerivedCategory.Q).Monoidal := SchemeFlatCochain.quotientMonoidal.{u, w} R
  convert (Functor.CoreMonoidal.ofLaxMonoidal
    (((SchemeFlatCochain.sourceData R).flatKFlat).ι ⋙ DerivedCategory.Q)).associativity
      ⟨K, hK⟩ ⟨M, hM⟩ ⟨P, hP⟩ using 1 <;>
    simp only [ringedSiteDerivedFlatTensorIso, Functor.Monoidal.μIso_hom, tensorHom_id,
      Functor.CoreMonoidal.ofLaxMonoidal, CategoryTheory.asIso_hom,
      SchemeFlatCochain.sourceData, Functor.comp_obj, ObjectProperty.ι, inducedFunctor_obj,
      ← id_tensorHom] <;> rfl


set_option synthInstance.maxSize 512 in
/-- Left unitor coherence for the localization tensorator on flat-term K-flat complexes. -/
theorem ringedSiteDerivedFlatTensorIso_leftUnitor_coherence.{u, w} {C : Type u} [SmallCategory C]
    {J : GrothendieckTopology C} [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify J AddCommGrpCat.{u}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    (R : Sheaf J CommRingCat.{u})
    [HasDerivedCategory.{w} (SheafOfModules.{u} (ringCatSheaf R))]
    {K : CochainComplex (SheafOfModules.{u} (ringCatSheaf R)) ℤ}
    (hK : K.IsKFlat ∧ ∀ i, _root_.Flat R (K.X i))
    (h1K : CochainComplex.IsKFlat (HomologicalComplex.tensorUnit
        (SheafOfModules.{u} (ringCatSheaf R)) (ComplexShape.up ℤ)) ∧
      ∀ i, _root_.Flat R ((HomologicalComplex.tensorUnit
        (SheafOfModules.{u} (ringCatSheaf R)) (ComplexShape.up ℤ)).X i))
    (h1 : CochainComplex.IsKFlat (HomologicalComplex.tensorObj
        (HomologicalComplex.tensorUnit (SheafOfModules.{u} (ringCatSheaf R))
          (ComplexShape.up ℤ)) K) ∧
      ∀ i, _root_.Flat R ((HomologicalComplex.tensorObj (HomologicalComplex.tensorUnit
        (SheafOfModules.{u} (ringCatSheaf R)) (ComplexShape.up ℤ)) K).X i)) :
    let A := SheafOfModules.{u} (ringCatSheaf R)
    letI : MonoidalPreadditive A := TauCeti.SheafOfModules.monoidalPreadditive R
    letI : MonoidalCategory (DerivedCategory A) := derived_monoidal_structure R
    letI : MonoidalCategory (CochainComplex A ℤ) := (SchemeFlatCochain.sourceData R).monoidal
    letI : (SchemeFlatCochain.sourceData R).flatKFlat.IsMonoidal :=
      flat_kflat_monoidal_closure R
    letI : (((SchemeFlatCochain.sourceData R).flatKFlat).ι ⋙ DerivedCategory.Q).Monoidal :=
      SchemeFlatCochain.quotientMonoidal.{u, w} R
    (λ_ (DerivedCategory.Q.obj K)).hom =
      (Functor.Monoidal.εIso (((SchemeFlatCochain.sourceData R).flatKFlat).ι ⋙
          DerivedCategory.Q)).hom ▷ DerivedCategory.Q.obj K ≫
        (ringedSiteDerivedFlatTensorIso R (HomologicalComplex.tensorUnit A
          (ComplexShape.up ℤ)) K h1K hK).hom ≫
        DerivedCategory.Q.map (λ_ K).hom := by
  letI : MonoidalCategory (DerivedCategory (SheafOfModules.{u} (ringCatSheaf R))) :=
    derived_monoidal_structure R
  letI : MonoidalCategory (CochainComplex (SheafOfModules.{u} (ringCatSheaf R)) ℤ) :=
    (SchemeFlatCochain.sourceData R).monoidal
  letI : (SchemeFlatCochain.sourceData R).flatKFlat.IsMonoidal :=
    flat_kflat_monoidal_closure R
  letI : (((SchemeFlatCochain.sourceData R).flatKFlat).ι ⋙
      DerivedCategory.Q).Monoidal := SchemeFlatCochain.quotientMonoidal.{u, w} R
  convert (Functor.CoreMonoidal.ofLaxMonoidal
    (((SchemeFlatCochain.sourceData R).flatKFlat).ι ⋙ DerivedCategory.Q)).left_unitality
      ⟨K, hK⟩ using 1 <;>
    simp only [ringedSiteDerivedFlatTensorIso, Functor.Monoidal.μIso_hom, tensorHom_id,
      Functor.CoreMonoidal.ofLaxMonoidal, CategoryTheory.asIso_hom, Functor.Monoidal.εIso_hom,
      SchemeFlatCochain.sourceData, Functor.comp_obj, ObjectProperty.ι, inducedFunctor_obj,
      ← id_tensorHom] <;> rfl

set_option synthInstance.maxSize 512 in
/-- Right unitor coherence for the localization tensorator on flat-term K-flat complexes. -/
theorem ringedSiteDerivedFlatTensorIso_rightUnitor_coherence.{u, w} {C : Type u} [SmallCategory C]
    {J : GrothendieckTopology C} [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify J AddCommGrpCat.{u}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    (R : Sheaf J CommRingCat.{u})
    [HasDerivedCategory.{w} (SheafOfModules.{u} (ringCatSheaf R))]
    {K : CochainComplex (SheafOfModules.{u} (ringCatSheaf R)) ℤ}
    (hK : K.IsKFlat ∧ ∀ i, _root_.Flat R (K.X i))
    (h1K : CochainComplex.IsKFlat (HomologicalComplex.tensorUnit
        (SheafOfModules.{u} (ringCatSheaf R)) (ComplexShape.up ℤ)) ∧
      ∀ i, _root_.Flat R ((HomologicalComplex.tensorUnit
        (SheafOfModules.{u} (ringCatSheaf R)) (ComplexShape.up ℤ)).X i))
    (hK1 : CochainComplex.IsKFlat (HomologicalComplex.tensorObj K
        (HomologicalComplex.tensorUnit (SheafOfModules.{u} (ringCatSheaf R))
          (ComplexShape.up ℤ))) ∧
      ∀ i, _root_.Flat R ((HomologicalComplex.tensorObj K (HomologicalComplex.tensorUnit
        (SheafOfModules.{u} (ringCatSheaf R)) (ComplexShape.up ℤ))).X i)) :
    let A := SheafOfModules.{u} (ringCatSheaf R)
    letI : MonoidalPreadditive A := TauCeti.SheafOfModules.monoidalPreadditive R
    letI : MonoidalCategory (DerivedCategory A) := derived_monoidal_structure R
    letI : MonoidalCategory (CochainComplex A ℤ) := (SchemeFlatCochain.sourceData R).monoidal
    letI : (SchemeFlatCochain.sourceData R).flatKFlat.IsMonoidal :=
      flat_kflat_monoidal_closure R
    letI : (((SchemeFlatCochain.sourceData R).flatKFlat).ι ⋙ DerivedCategory.Q).Monoidal :=
      SchemeFlatCochain.quotientMonoidal.{u, w} R
    (ρ_ (DerivedCategory.Q.obj K)).hom =
      DerivedCategory.Q.obj K ◁
          (Functor.Monoidal.εIso (((SchemeFlatCochain.sourceData R).flatKFlat).ι ⋙
            DerivedCategory.Q)).hom ≫
        (ringedSiteDerivedFlatTensorIso R K (HomologicalComplex.tensorUnit A
          (ComplexShape.up ℤ)) hK h1K).hom ≫
        DerivedCategory.Q.map (ρ_ K).hom := by
  letI : MonoidalCategory (DerivedCategory (SheafOfModules.{u} (ringCatSheaf R))) :=
    derived_monoidal_structure R
  letI : MonoidalCategory (CochainComplex (SheafOfModules.{u} (ringCatSheaf R)) ℤ) :=
    (SchemeFlatCochain.sourceData R).monoidal
  letI : (SchemeFlatCochain.sourceData R).flatKFlat.IsMonoidal :=
    flat_kflat_monoidal_closure R
  letI : (((SchemeFlatCochain.sourceData R).flatKFlat).ι ⋙
      DerivedCategory.Q).Monoidal := SchemeFlatCochain.quotientMonoidal.{u, w} R
  convert (Functor.CoreMonoidal.ofLaxMonoidal
    (((SchemeFlatCochain.sourceData R).flatKFlat).ι ⋙ DerivedCategory.Q)).right_unitality
      ⟨K, hK⟩ using 1 <;>
    simp only [ringedSiteDerivedFlatTensorIso, Functor.Monoidal.μIso_hom, tensorHom_id,
      Functor.CoreMonoidal.ofLaxMonoidal, CategoryTheory.asIso_hom, Functor.Monoidal.εIso_hom,
      SchemeFlatCochain.sourceData, Functor.comp_obj, ObjectProperty.ι, inducedFunctor_obj,
      ← id_tensorHom] <;> rfl

set_option synthInstance.maxSize 512 in
/-- The localization tensor isomorphism is the tensor comparison of the localization functor on
flat-term K-flat complexes, for its localization monoidal structure. -/
theorem ringedSiteDerivedFlatTensorIso_hom.{u, w} {C : Type u} [SmallCategory C]
    {J : GrothendieckTopology C} [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify J AddCommGrpCat.{u}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    (R : Sheaf J CommRingCat.{u})
    [HasDerivedCategory.{w} (SheafOfModules.{u} (ringCatSheaf R))]
    (K M : CochainComplex (SheafOfModules.{u} (ringCatSheaf R)) ℤ) :
    let A := SheafOfModules.{u} (ringCatSheaf R)
    letI : MonoidalPreadditive A := TauCeti.SheafOfModules.monoidalPreadditive R
    letI : MonoidalCategory (DerivedCategory A) := derived_monoidal_structure R
    letI : MonoidalCategory (CochainComplex A ℤ) := (SchemeFlatCochain.sourceData R).monoidal
    let S := (SchemeFlatCochain.sourceData R).flatKFlat
    letI : S.IsMonoidal := flat_kflat_monoidal_closure R
    let Q : S.FullSubcategory ⥤ DerivedCategory A := S.ι ⋙ DerivedCategory.Q
    letI : Q.Monoidal := SchemeFlatCochain.quotientMonoidal.{u, w} R
    ∀ (hK : K.IsKFlat ∧ ∀ i, _root_.Flat R (K.X i))
      (hM : M.IsKFlat ∧ ∀ i, _root_.Flat R (M.X i)),
      (ringedSiteDerivedFlatTensorIso R K M hK hM).hom =
        Functor.LaxMonoidal.μ Q ⟨K, hK⟩ ⟨M, hM⟩ := by
  intros
  rfl

end HodgeAtoms
