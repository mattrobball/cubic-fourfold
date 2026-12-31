module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.flat_pairing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.ringed_site_derived_flat_tensor_iso.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child4.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child4_epsilon.api

public noncomputable section

open CategoryTheory HomologicalComplex MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)

set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

universe w

namespace CategoryTheory.Sheaf

/-- The underlying cochain map of the unit comparison of the flat-term K-flat
cochain pullback is an isomorphism. -/
theorem flatKFlatCochainPullbackEpsilon_hom_isIso
    {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify K AddCommGrpCat.{w}]
    [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    (R : Sheaf J CommRingCat.{w}) (S : Sheaf K CommRingCat.{w})
    (φ : Sheaf.RingedToposMorphism R S)
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))] :
    let PcR := (HodgeAtoms.SchemeFlatCochain.sourceData R).flatKFlat
    let PcS := (HodgeAtoms.SchemeFlatCochain.sourceData S).flatKFlat
    letI : PcR.IsMonoidal := flat_kflat_monoidal_closure R
    letI : PcS.IsMonoidal := flat_kflat_monoidal_closure S
    let F := Sheaf.flatKFlatCochainPullback R S φ
    IsIso (Sheaf.flatKFlatCochainPullbackEpsilon R S φ).hom := by
  intro PcR PcS F
  haveI : PcR.IsMonoidal := flat_kflat_monoidal_closure R
  haveI : PcS.IsMonoidal := flat_kflat_monoidal_closure S
  letI : MonoidalCategory (DerivedCategory (SheafOfModules.{w} (ringCatSheaf S))) :=
    derived_monoidal_structure S
  letI : F.Monoidal := Sheaf.flatKFlatCochainPullbackMonoidal R S φ
  have hε : Functor.LaxMonoidal.ε F = Sheaf.flatKFlatCochainPullbackEpsilon R S φ :=
    Sheaf.flatKFlatCochainPullbackMonoidal_ε R S φ
  haveI hIso : IsIso (Sheaf.flatKFlatCochainPullbackEpsilon R S φ) := by
    rw [← hε]
    exact Iso.isIso_hom (Functor.Monoidal.εIso F)
  exact Functor.map_isIso PcS.ι (Sheaf.flatKFlatCochainPullbackEpsilon R S φ)

attribute [local instance] flatKFlatCochainPullbackEpsilon_hom_isIso

/-- The tensorator of the total left derived pullback is compatible with the
localization tensor isomorphism and the cochain pullback comparison on flat-term
K-flat complexes. -/
theorem totalLeftPullback_μ_flatTensorIso
    {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify K AddCommGrpCat.{w}]
    [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    (R₀ : Sheaf J CommRingCat.{w}) (R₁ : Sheaf K CommRingCat.{w})
    (φ : Sheaf.RingedToposMorphism R₀ R₁)
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R₀))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R₁))]
    (X Y : CochainComplex (SheafOfModules.{w} (ringCatSheaf R₀)) ℤ)
    (hX : X.IsKFlat ∧ ∀ i, Flat R₀ (X.X i))
    (hY : Y.IsKFlat ∧ ∀ i, Flat R₀ (Y.X i)) :
    letI := derived_monoidal_structure R₀
    letI := derived_monoidal_structure R₁
    letI := (Sheaf.pullback_symmetric_monoidal R₀ R₁ φ).toMonoidal
    letI : (Sheaf.modulePullback R₀ R₁ φ).Additive :=
      (Sheaf.modulePullback_preserves_kflat_and_quasi_iso R₀ R₁ φ).choose
    let hXY := (flat_kflat_monoidal_closure R₀).prop_tensor X Y hX hY
    let X' := ((Sheaf.modulePullback R₀ R₁ φ).mapHomologicalComplex (ComplexShape.up ℤ)).obj X
    let Y' := ((Sheaf.modulePullback R₀ R₁ φ).mapHomologicalComplex (ComplexShape.up ℤ)).obj Y
    let hX' := ((Sheaf.flatKFlatCochainPullback R₀ R₁ φ).obj ⟨X, hX⟩).property
    let hY' := ((Sheaf.flatKFlatCochainPullback R₀ R₁ φ).obj ⟨Y, hY⟩).property
    let Lφ := Sheaf.ringedToposTotalLeftPullback R₀ R₁ φ
    let c := Sheaf.ringedToposPullbackCochainComparison R₀ R₁ φ
    Functor.LaxMonoidal.μ Lφ (DerivedCategory.Q.obj X) (DerivedCategory.Q.obj Y) ≫
      Lφ.map (HodgeAtoms.ringedSiteDerivedFlatTensorIso R₀ X Y hX hY).hom ≫
      c.app (HomologicalComplex.tensorObj X Y) =
    (c.app X ⊗ₘ c.app Y) ≫
      (HodgeAtoms.ringedSiteDerivedFlatTensorIso R₁ X' Y' hX' hY').hom ≫
      DerivedCategory.Q.map
        (Sheaf.flatKFlatCochainPullbackMu R₀ R₁ φ ⟨X, hX⟩ ⟨Y, hY⟩).hom := by
  let AR := SheafOfModules.{w} (ringCatSheaf R₀)
  let AS := SheafOfModules.{w} (ringCatSheaf R₁)
  letI : MonoidalCategory (DerivedCategory AR) := derived_monoidal_structure R₀
  letI : MonoidalCategory (DerivedCategory AS) := derived_monoidal_structure R₁
  letI : (Sheaf.modulePullback R₀ R₁ φ).Additive :=
    (Sheaf.modulePullback_preserves_kflat_and_quasi_iso R₀ R₁ φ).choose
  let PcR := (HodgeAtoms.SchemeFlatCochain.sourceData R₀).flatKFlat
  let PcS := (HodgeAtoms.SchemeFlatCochain.sourceData R₁).flatKFlat
  letI : PcR.IsMonoidal := flat_kflat_monoidal_closure R₀
  letI : PcS.IsMonoidal := flat_kflat_monoidal_closure R₁
  let x : PcR.FullSubcategory := ⟨X, hX⟩
  let y : PcR.FullSubcategory := ⟨Y, hY⟩
  let L := Sheaf.ringedToposTotalLeftPullback R₀ R₁ φ
  let F := Sheaf.flatKFlatCochainPullback R₀ R₁ φ
  let c := Sheaf.ringedToposPullbackCochainComparison R₀ R₁ φ
  let qR : PcR.FullSubcategory ⥤ DerivedCategory AR := PcR.ι ⋙ DerivedCategory.Q
  let qS : PcS.FullSubcategory ⥤ DerivedCategory AS := PcS.ι ⋙ DerivedCategory.Q
  letI : qR.Monoidal := HodgeAtoms.SchemeFlatCochain.quotientMonoidal R₀
  letI : qS.Monoidal := HodgeAtoms.SchemeFlatCochain.quotientMonoidal R₁
  letI : F.Monoidal := Sheaf.flatKFlatCochainPullbackMonoidal R₀ R₁ φ
  letI : L.Monoidal := (Sheaf.pullback_symmetric_monoidal R₀ R₁ φ).toMonoidal
  have hmain := Sheaf.ringedToposTotalLeftPullback_μ_flatKFlat R₀ R₁ φ x y
  have hΩ : Functor.LaxMonoidal.μ qR x y =
      (HodgeAtoms.ringedSiteDerivedFlatTensorIso R₀ X Y hX hY).hom := by
    exact (HodgeAtoms.ringedSiteDerivedFlatTensorIso_hom R₀ X Y hX hY).symm
  have hΩ' : Functor.LaxMonoidal.μ qS (F.obj x) (F.obj y) =
      (HodgeAtoms.ringedSiteDerivedFlatTensorIso R₁
        (F.obj x).obj (F.obj y).obj
        (F.obj x).property (F.obj y).property).hom := by
    exact (HodgeAtoms.ringedSiteDerivedFlatTensorIso_hom R₁ _ _ _ _).symm
  have hF : Functor.LaxMonoidal.μ F x y =
      Sheaf.flatKFlatCochainPullbackMu R₀ R₁ φ x y :=
    Sheaf.flatKFlatCochainPullbackMonoidal_μ R₀ R₁ φ x y
  have hmap : qS.map (Functor.LaxMonoidal.μ F x y) =
      DerivedCategory.Q.map
        (Sheaf.flatKFlatCochainPullbackMu R₀ R₁ φ ⟨X, hX⟩ ⟨Y, hY⟩).hom := by
    rw [hF]
    rfl
  rw [hΩ, hΩ', hmap] at hmain
  exact hmain

/-- The unit comparison of the total left derived pullback is compatible with the
localization unit isomorphisms and the cochain pullback comparison. -/
theorem totalLeftPullback_η_unitIso
    {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify K AddCommGrpCat.{w}]
    [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    (R₀ : Sheaf J CommRingCat.{w}) (R₁ : Sheaf K CommRingCat.{w})
    (φ : Sheaf.RingedToposMorphism R₀ R₁)
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R₀))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R₁))] :
    letI := derived_monoidal_structure R₀
    letI := derived_monoidal_structure R₁
    letI := (Sheaf.pullback_symmetric_monoidal R₀ R₁ φ).toMonoidal
    letI : (Sheaf.modulePullback R₀ R₁ φ).Additive :=
      (Sheaf.modulePullback_preserves_kflat_and_quasi_iso R₀ R₁ φ).choose
    let I₀ := HomologicalComplex.tensorUnit (SheafOfModules.{w} (ringCatSheaf R₀))
      (ComplexShape.up ℤ)
    let I₁ := HomologicalComplex.tensorUnit (SheafOfModules.{w} (ringCatSheaf R₁))
      (ComplexShape.up ℤ)
    let Lφ := Sheaf.ringedToposTotalLeftPullback R₀ R₁ φ
    let c := Sheaf.ringedToposPullbackCochainComparison R₀ R₁ φ
    let PcR := (HodgeAtoms.SchemeFlatCochain.sourceData R₀).flatKFlat
    let PcS := (HodgeAtoms.SchemeFlatCochain.sourceData R₁).flatKFlat
    letI : PcR.IsMonoidal := flat_kflat_monoidal_closure R₀
    letI : PcS.IsMonoidal := flat_kflat_monoidal_closure R₁
    c.app I₀ ≫
      DerivedCategory.Q.map (inv (Sheaf.flatKFlatCochainPullbackEpsilon R₀ R₁ φ).hom) ≫
      ((DerivedCategory.quotientCompQhIso (SheafOfModules.{w} (ringCatSheaf R₁))).app I₁).inv =
    Lφ.map ((DerivedCategory.quotientCompQhIso
        (SheafOfModules.{w} (ringCatSheaf R₀))).app I₀).inv ≫
      Functor.OplaxMonoidal.η Lφ := by
  let AR := SheafOfModules.{w} (ringCatSheaf R₀)
  let AS := SheafOfModules.{w} (ringCatSheaf R₁)
  letI : MonoidalCategory (DerivedCategory AR) := derived_monoidal_structure R₀
  letI : MonoidalCategory (DerivedCategory AS) := derived_monoidal_structure R₁
  letI : (Sheaf.modulePullback R₀ R₁ φ).Additive :=
    (Sheaf.modulePullback_preserves_kflat_and_quasi_iso R₀ R₁ φ).choose
  let PcR := (HodgeAtoms.SchemeFlatCochain.sourceData R₀).flatKFlat
  let PcS := (HodgeAtoms.SchemeFlatCochain.sourceData R₁).flatKFlat
  letI : PcR.IsMonoidal := flat_kflat_monoidal_closure R₀
  letI : PcS.IsMonoidal := flat_kflat_monoidal_closure R₁
  let qR : PcR.FullSubcategory ⥤ DerivedCategory AR := PcR.ι ⋙ DerivedCategory.Q
  let qS : PcS.FullSubcategory ⥤ DerivedCategory AS := PcS.ι ⋙ DerivedCategory.Q
  letI : qR.Monoidal := HodgeAtoms.SchemeFlatCochain.quotientMonoidal R₀
  letI : qS.Monoidal := HodgeAtoms.SchemeFlatCochain.quotientMonoidal R₁
  let F := Sheaf.flatKFlatCochainPullback R₀ R₁ φ
  letI : F.Monoidal := Sheaf.flatKFlatCochainPullbackMonoidal R₀ R₁ φ
  let L := Sheaf.ringedToposTotalLeftPullback R₀ R₁ φ
  letI : L.Monoidal := (Sheaf.pullback_symmetric_monoidal R₀ R₁ φ).toMonoidal
  let c := Sheaf.ringedToposPullbackCochainComparison R₀ R₁ φ
  let I₀ := HomologicalComplex.tensorUnit AR (ComplexShape.up ℤ)
  let I₁ := HomologicalComplex.tensorUnit AS (ComplexShape.up ℤ)
  let eR : (HodgeAtoms.SchemeFlatCochain.localizationData R₀).functor ≅ qR :=
    Functor.isoWhiskerLeft PcR.ι (DerivedCategory.quotientCompQhIso AR)
  let eS : (HodgeAtoms.SchemeFlatCochain.localizationData R₁).functor ≅ qS :=
    Functor.isoWhiskerLeft PcS.ι (DerivedCategory.quotientCompQhIso AS)
  let LR := (HodgeAtoms.SchemeFlatCochain.localizationData R₀).functor
  let LS := (HodgeAtoms.SchemeFlatCochain.localizationData R₁).functor
  letI : LR.Monoidal := HodgeAtoms.SchemeFlatCochain.localizationMonoidal R₀
  letI : LS.Monoidal := HodgeAtoms.SchemeFlatCochain.localizationMonoidal R₁
  have hmain := Sheaf.ringedToposTotalLeftPullback_η_flatKFlat R₀ R₁ φ
  have hFε : Functor.LaxMonoidal.ε F = Sheaf.flatKFlatCochainPullbackEpsilon R₀ R₁ φ :=
    Sheaf.flatKFlatCochainPullbackMonoidal_ε R₀ R₁ φ
  have hFmap : qS.map (Functor.OplaxMonoidal.η F) =
      DerivedCategory.Q.map (inv (Sheaf.flatKFlatCochainPullbackEpsilon R₀ R₁ φ).hom) := by
    have hqε : qS.map (Functor.LaxMonoidal.ε F) =
        DerivedCategory.Q.map (Sheaf.flatKFlatCochainPullbackEpsilon R₀ R₁ φ).hom := by
      rw [hFε]
      rfl
    have hcomp : DerivedCategory.Q.map
          (Sheaf.flatKFlatCochainPullbackEpsilon R₀ R₁ φ).hom ≫
        qS.map (Functor.OplaxMonoidal.η F) = 𝟙 _ := by
      rw [← hqε, ← Functor.map_comp, Functor.Monoidal.ε_η F, Functor.map_id]
      rfl
    have hiso : IsIso (DerivedCategory.Q.map
        (Sheaf.flatKFlatCochainPullbackEpsilon R₀ R₁ φ).hom) :=
      Functor.map_isIso DerivedCategory.Q
        (Sheaf.flatKFlatCochainPullbackEpsilon R₀ R₁ φ).hom
    have hinv : inv (DerivedCategory.Q.map
          (Sheaf.flatKFlatCochainPullbackEpsilon R₀ R₁ φ).hom) =
        qS.map (Functor.OplaxMonoidal.η F) :=
      IsIso.inv_eq_of_hom_inv_id hcomp
    rw [← hinv]
    exact (Functor.map_inv DerivedCategory.Q
      (Sheaf.flatKFlatCochainPullbackEpsilon R₀ R₁ φ).hom).symm
  have hηLR : Functor.OplaxMonoidal.η LR = 𝟙 _ := rfl
  have hηLS : Functor.OplaxMonoidal.η LS = 𝟙 _ := rfl
  have hqR : Functor.OplaxMonoidal.η qR =
      ((DerivedCategory.quotientCompQhIso AR).app I₀).inv := by
    have h := Functor.Monoidal.transport_η eR
    rw [h, hηLR, Category.comp_id]
    rfl
  have hqS : Functor.OplaxMonoidal.η qS =
      ((DerivedCategory.quotientCompQhIso AS).app I₁).inv := by
    have h := Functor.Monoidal.transport_η eS
    rw [h, hηLS, Category.comp_id]
    rfl
  dsimp only
  rw [← hFmap, ← hqS, ← hqR]
  exact hmain

end CategoryTheory.Sheaf
