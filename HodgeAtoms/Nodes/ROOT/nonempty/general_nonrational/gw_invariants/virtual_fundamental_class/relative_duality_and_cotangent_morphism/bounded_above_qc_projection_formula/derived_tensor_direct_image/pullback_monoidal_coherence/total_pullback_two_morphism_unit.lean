module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_monoidal_coherence.child5_public.totalPullbackTwoMorphismComparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_monoidal_coherence.child5_public.totalPullbackTwoMorphismComparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child2_ring_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.adj_map_laws
public noncomputable section

open CategoryTheory
open CategoryTheory.Functor.LaxMonoidal
open MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)

set_option synthInstance.maxSize 512

universe w

namespace CategoryTheory.Sheaf

attribute [local instance]
  derived_monoidal_structure
  derived_symmetric_monoidal_tensor
  flatCochainLocalization
  flatKFlatCochainPullbackMonoidal
  totalLeftPullbackFlatKFlatLifting

variable
    {C D : Type w} [Category.{w} C] [Category.{w} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    {f f' : RingedToposMorphism R S}
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]
    [(modulePullback R S f).Additive]
    [Functor.HasLeftDerivedFunctor
      ((modulePullback R S f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))]
    [(modulePullback R S f').Additive]
    [Functor.HasLeftDerivedFunctor
      ((modulePullback R S f').mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))]

private lemma homEquiv_comp_of_conjugate
    {A B : Type*} [Category* A] [Category* B]
    {F F' : A ⥤ B} {G G' : B ⥤ A} (adj : F ⊣ G) (adj' : F' ⊣ G')
    (α : F ⟶ F') (X : A) (Y : B) (h : F'.obj X ⟶ Y) :
    adj.homEquiv X Y (α.app X ≫ h) =
      adj'.homEquiv X Y h ≫ (conjugateEquiv adj' adj α).app Y := by
  rw [conjugateEquiv_apply_app, Adjunction.homEquiv_unit, Adjunction.homEquiv_unit,
    ← Category.assoc (adj'.unit.app X ≫ G'.map h)]
  erw [adj.unit.naturality (adj'.unit.app X ≫ G'.map h)]
  simp only [Functor.comp_obj, Functor.comp_map, Category.assoc, ← G.map_comp]
  rw [α.naturality_assoc, F'.map_comp_assoc]
  erw [adj'.counit.naturality]
  simp only [Functor.id_obj, Functor.id_map, adj'.left_triangle_components_assoc]

private lemma conjugateIso_ε_of_right_ε
    {A B : Type*} [Category* A] [Category* B] [MonoidalCategory A] [MonoidalCategory B]
    {F F' : A ⥤ B} {G G' : B ⥤ A} (adj : F ⊣ G) (adj' : F' ⊣ G')
    [G.LaxMonoidal] [G'.LaxMonoidal] [F.Monoidal] [F'.Monoidal]
    (hη : Functor.OplaxMonoidal.η F = @Functor.OplaxMonoidal.η _ _ _ _ _ _ F adj.leftAdjointOplaxMonoidal)
    (hη' : Functor.OplaxMonoidal.η F' = @Functor.OplaxMonoidal.η _ _ _ _ _ _ F' adj'.leftAdjointOplaxMonoidal)
    (e : G' ≅ G)
    (he : ε G' ≫ e.hom.app (𝟙_ B) = ε G) :
    ε F ≫ ((conjugateIsoEquiv adj' adj).symm e).hom.app (𝟙_ A) = ε F' := by
  have hη_eq : ((conjugateIsoEquiv adj' adj).symm e).hom.app (𝟙_ A) ≫ Functor.OplaxMonoidal.η F' =
      Functor.OplaxMonoidal.η F := by
    apply (adj.homEquiv (𝟙_ A) (𝟙_ B)).injective
    rw [homEquiv_comp_of_conjugate adj adj']
    have hconj : conjugateEquiv adj' adj ((conjugateIsoEquiv adj' adj).symm e).hom = e.hom := by
      simp [conjugateIsoEquiv]
    rw [hconj, hη, hη', Adjunction.leftAdjointOplaxMonoidal_η, Adjunction.leftAdjointOplaxMonoidal_η,
      Equiv.apply_symm_apply, Equiv.apply_symm_apply, he]
  have h1 := congrArg (fun u => ε F ≫ u ≫ ε F') hη_eq
  rw [Category.assoc, Functor.Monoidal.η_ε, Category.comp_id, ← Category.assoc,
    Functor.Monoidal.ε_η, Category.id_comp] at h1
  exact h1

omit [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]
  [(modulePullback R S f).Additive]
  [Functor.HasLeftDerivedFunctor
    ((modulePullback R S f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
    (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))]
  [(modulePullback R S f').Additive]
  [Functor.HasLeftDerivedFunctor
    ((modulePullback R S f').mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
    (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))] in
private lemma directImageTwoIso_ε
    (a : RingedToposMorphism.Iso f f') :
    (moduleDirectImageLaxMonoidal R S f').ε ≫
      (moduleDirectImageTwoIso a).hom.app (𝟙_ (SheafOfModules.{w} (ringCatSheaf S))) =
    (moduleDirectImageLaxMonoidal R S f).ε := by
  have hAdj := ringedDirectImage_adjMap_laws.2.2 a
  have hAdjInv :
      (sheafCompose J (forget CommRingCat.{w})).map
          ((RingedToposMorphism.ringedInverseDirectAdjunction f'.geometric).homEquiv R S
            f'.structureMap) ≫
        a.toGeometricIso.beta.inv.app ((sheafCompose K (forget CommRingCat.{w})).obj S) =
      (sheafCompose J (forget CommRingCat.{w})).map
          ((RingedToposMorphism.ringedInverseDirectAdjunction f.geometric).homEquiv R S
            f.structureMap) := by
    rw [← hAdj]
    erw [Category.assoc, a.toGeometricIso.beta.hom_inv_id_app, Category.comp_id]
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro V
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro r
  change (a.toGeometricIso.beta.inv.app ((sheafCompose K (forget CommRingCat.{w})).obj S)).hom.app V
      ((moduleDirectImageRingMap f').hom.app V r) =
    (moduleDirectImageRingMap f).hom.app V r
  rw [moduleDirectImageRingMap_def, moduleDirectImageRingMap_def]
  exact ConcreteCategory.congr_hom (CC := fun X => X)
    (NatTrans.congr_app (congrArg InducedCategory.Hom.hom hAdjInv) V) r

omit [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]
  [(modulePullback R S f).Additive]
  [Functor.HasLeftDerivedFunctor
    ((modulePullback R S f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
    (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))]
  [(modulePullback R S f').Additive]
  [Functor.HasLeftDerivedFunctor
    ((modulePullback R S f').mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
    (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))] in
private lemma pullbackTwoIso_ε
    (a : RingedToposMorphism.Iso f f') :
    letI := modulePullbackMonoidal R S f
    letI := modulePullbackMonoidal R S f'
    ε (modulePullback R S f) ≫
      (modulePullbackTwoIso a).hom.app (𝟙_ (SheafOfModules.{w} (ringCatSheaf R))) =
    ε (modulePullback R S f') := by
  rw [modulePullbackTwoIso_def]
  exact @conjugateIso_ε_of_right_ε _ _ _ _ _ _ _ _ _ _
    (modulePullbackDirectImageAdjunction R S f)
    (modulePullbackDirectImageAdjunction R S f')
    (moduleDirectImageLaxMonoidal R S f)
    (moduleDirectImageLaxMonoidal R S f')
    (modulePullbackMonoidal R S f)
    (modulePullbackMonoidal R S f')
    rfl rfl (moduleDirectImageTwoIso a) (directImageTwoIso_ε a)

set_option backward.isDefEq.respectTransparency false in
omit [(modulePullback R S f).Additive]
  [Functor.HasLeftDerivedFunctor
    ((modulePullback R S f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
    (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))]
  [(modulePullback R S f').Additive]
  [Functor.HasLeftDerivedFunctor
    ((modulePullback R S f').mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
    (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))] in
private lemma totalLeftPullback_ε_eq (g : RingedToposMorphism R S) :
    let AR := SheafOfModules.{w} (ringCatSheaf R)
    let AS := SheafOfModules.{w} (ringCatSheaf S)
    let PR : ObjectProperty (HomotopyCategory AR (ComplexShape.up ℤ)) :=
      fun X => CochainComplex.IsKFlat X.as ∧ ∀ n, Flat R (X.as.X n)
    let qR : CochainComplex AR ℤ ⥤ HomotopyCategory AR (ComplexShape.up ℤ) :=
      HomotopyCategory.quotient AR (ComplexShape.up ℤ)
    let PcR := PR.inverseImage qR
    let qpR : PcR.FullSubcategory ⥤ PR.FullSubcategory :=
      PR.lift (PcR.ι ⋙ qR) (fun X => X.property)
    let LhR := PR.ι ⋙ DerivedCategory.Qh
    let LR := qpR ⋙ LhR
    let WR := (HomologicalComplex.quasiIso AR (ComplexShape.up ℤ)).inverseImage PcR.ι
    let PS : ObjectProperty (HomotopyCategory AS (ComplexShape.up ℤ)) :=
      fun X => CochainComplex.IsKFlat X.as ∧ ∀ n, Flat S (X.as.X n)
    let qS : CochainComplex AS ℤ ⥤ HomotopyCategory AS (ComplexShape.up ℤ) :=
      HomotopyCategory.quotient AS (ComplexShape.up ℤ)
    let PcS := PS.inverseImage qS
    let qpS : PcS.FullSubcategory ⥤ PS.FullSubcategory :=
      PS.lift (PcS.ι ⋙ qS) (fun X => X.property)
    let LhS := PS.ι ⋙ DerivedCategory.Qh
    let LS := qpS ⋙ LhS
    let WS := (HomologicalComplex.quasiIso AS (ComplexShape.up ℤ)).inverseImage PcS.ι
    letI : PcR.IsMonoidal := flat_kflat_monoidal_closure R
    letI : WR.IsMonoidal := flat_kflat_quasi_isomorphisms_monoidal R
    letI : LR.Monoidal :=
      inferInstanceAs (Localization.Monoidal.toMonoidalCategory LR WR (Iso.refl _)).Monoidal
    letI : PcS.IsMonoidal := flat_kflat_monoidal_closure S
    letI : WS.IsMonoidal := flat_kflat_quasi_isomorphisms_monoidal S
    letI : LS.Monoidal :=
      inferInstanceAs (Localization.Monoidal.toMonoidalCategory LS WS (Iso.refl _)).Monoidal
    letI : (ringedToposTotalLeftPullback R S g).LaxMonoidal :=
      (pullback_symmetric_monoidal R S g).toLaxMonoidal
    ε (ringedToposTotalLeftPullback R S g) =
      ε (flatKFlatCochainPullback R S g ⋙ LS) ≫
        (Localization.Lifting.iso LR WR (flatKFlatCochainPullback R S g ⋙ LS)
          (ringedToposTotalLeftPullback R S g)).inv.app (𝟙_ PcR.FullSubcategory) ≫
        (ringedToposTotalLeftPullback R S g).map (Functor.OplaxMonoidal.η LR) := by
  intro AR AS PR qR PcR qpR LhR LR WR PS qS PcS qpS LhS LS WS
  let _ : PcR.IsMonoidal := flat_kflat_monoidal_closure R
  let _ : WR.IsMonoidal := flat_kflat_quasi_isomorphisms_monoidal R
  let _ : LR.Monoidal :=
    inferInstanceAs (Localization.Monoidal.toMonoidalCategory LR WR (Iso.refl _)).Monoidal
  let _ : PcS.IsMonoidal := flat_kflat_monoidal_closure S
  let _ : WS.IsMonoidal := flat_kflat_quasi_isomorphisms_monoidal S
  let _ : LS.Monoidal :=
    inferInstanceAs (Localization.Monoidal.toMonoidalCategory LS WS (Iso.refl _)).Monoidal
  let _ : (ringedToposTotalLeftPullback R S g).Monoidal :=
    Localization.Monoidal.functorMonoidalOfComp LR WR
      (ringedToposTotalLeftPullback R S g) (flatKFlatCochainPullback R S g ⋙ LS)
  exact Localization.Monoidal.functorMonoidalOfComp_ε LR WR
    (ringedToposTotalLeftPullback R S g) (flatKFlatCochainPullback R S g ⋙ LS)

set_option backward.isDefEq.respectTransparency false in
/-- The selected total derived pullback comparison for an invertible ring-compatible 2-morphism
preserves the monoidal unit map. -/
@[blueprint "total_pullback_two_morphism_unit"]
theorem totalPullbackTwoMorphismComparison_unit
    (a : RingedToposMorphism.Iso f f') :
    letI : (ringedToposTotalLeftPullback R S f).LaxMonoidal :=
      (pullback_symmetric_monoidal R S f).toLaxMonoidal
    letI : (ringedToposTotalLeftPullback R S f').LaxMonoidal :=
      (pullback_symmetric_monoidal R S f').toLaxMonoidal
    ε (ringedToposTotalLeftPullback R S f) ≫
        (totalPullbackTwoMorphismComparison a).hom.app
          (𝟙_ (DerivedCategory (SheafOfModules.{w} (ringCatSheaf R)))) =
      ε (ringedToposTotalLeftPullback R S f') := by
  let AR := SheafOfModules.{w} (ringCatSheaf R)
  let AS := SheafOfModules.{w} (ringCatSheaf S)
  let PR : ObjectProperty (HomotopyCategory AR (ComplexShape.up ℤ)) :=
    fun X => CochainComplex.IsKFlat X.as ∧ ∀ n, Flat R (X.as.X n)
  let qR : CochainComplex AR ℤ ⥤ HomotopyCategory AR (ComplexShape.up ℤ) :=
    HomotopyCategory.quotient AR (ComplexShape.up ℤ)
  let PcR := PR.inverseImage qR
  let qpR : PcR.FullSubcategory ⥤ PR.FullSubcategory :=
    PR.lift (PcR.ι ⋙ qR) (fun X => X.property)
  let LhR := PR.ι ⋙ DerivedCategory.Qh
  let LR := qpR ⋙ LhR
  let WR := (HomologicalComplex.quasiIso AR (ComplexShape.up ℤ)).inverseImage PcR.ι
  let PS : ObjectProperty (HomotopyCategory AS (ComplexShape.up ℤ)) :=
    fun X => CochainComplex.IsKFlat X.as ∧ ∀ n, Flat S (X.as.X n)
  let qS : CochainComplex AS ℤ ⥤ HomotopyCategory AS (ComplexShape.up ℤ) :=
    HomotopyCategory.quotient AS (ComplexShape.up ℤ)
  let PcS := PS.inverseImage qS
  let qpS : PcS.FullSubcategory ⥤ PS.FullSubcategory :=
    PS.lift (PcS.ι ⋙ qS) (fun X => X.property)
  let LhS := PS.ι ⋙ DerivedCategory.Qh
  let LS := qpS ⋙ LhS
  let WS := (HomologicalComplex.quasiIso AS (ComplexShape.up ℤ)).inverseImage PcS.ι
  let _ : PcR.IsMonoidal := flat_kflat_monoidal_closure R
  let _ : WR.IsMonoidal := flat_kflat_quasi_isomorphisms_monoidal R
  let _ : LR.Monoidal :=
    inferInstanceAs (Localization.Monoidal.toMonoidalCategory LR WR (Iso.refl _)).Monoidal
  let _ : PcS.IsMonoidal := flat_kflat_monoidal_closure S
  let _ : WS.IsMonoidal := flat_kflat_quasi_isomorphisms_monoidal S
  let _ : LS.Monoidal :=
    inferInstanceAs (Localization.Monoidal.toMonoidalCategory LS WS (Iso.refl _)).Monoidal
  let F := ringedToposTotalLeftPullback R S f
  let F' := ringedToposTotalLeftPullback R S f'
  let P := flatKFlatCochainPullback R S f
  let P' := flatKFlatCochainPullback R S f'
  let _ : F.LaxMonoidal := (pullback_symmetric_monoidal R S f).toLaxMonoidal
  let _ : F'.LaxMonoidal := (pullback_symmetric_monoidal R S f').toLaxMonoidal
  let e := Localization.Lifting.iso LR WR (P ⋙ LS) F
  let e' := Localization.Lifting.iso LR WR (P' ⋙ LS) F'
  let τ : F ⟶ F' := (totalPullbackTwoMorphismComparison a).hom
  let fUnit : P.obj (𝟙_ PcR.FullSubcategory) ⟶ P'.obj (𝟙_ PcR.FullSubcategory) :=
    ObjectProperty.homMk
      ((NatIso.mapHomologicalComplex (modulePullbackTwoIso a) (ComplexShape.up ℤ)).hom.app
        (𝟙_ PcR.FullSubcategory).obj)
  have hCochainUnit : ε P ≫ fUnit = ε P' := by
    apply InducedCategory.hom_ext
    apply HomologicalComplex.from_single_hom_ext
    have h0 :
        ((flatKFlatCochainPullbackEpsilon R S f).hom ≫ fUnit.hom).f 0 =
        (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) (0 : ℤ) (𝟙_ AS)).hom ≫
          (letI := modulePullbackMonoidal R S f
           ε (modulePullback R S f) ≫ (modulePullbackTwoIso a).hom.app (𝟙_ AR)) ≫
          (modulePullback R S f').map
            (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) (0 : ℤ) (𝟙_ AR)).inv := by
      simp only [HomologicalComplex.comp_f, flatKFlatCochainPullbackEpsilon, fUnit,
        ObjectProperty.homMk_hom, HomologicalComplex.mkHomFromSingle_f, Category.assoc]
      change (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) (0 : ℤ) (𝟙_ AS)).hom ≫
        (letI := modulePullbackMonoidal R S f; ε (modulePullback R S f)) ≫
        (modulePullback R S f).map (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) (0 : ℤ) (𝟙_ AR)).inv ≫
        (modulePullbackTwoIso a).hom.app ((𝟙_ PcR.FullSubcategory).obj.X 0) = _
      erw [(modulePullbackTwoIso a).hom.naturality]
    change ((flatKFlatCochainPullbackEpsilon R S f).hom ≫ fUnit.hom).f 0 =
      (flatKFlatCochainPullbackEpsilon R S f').hom.f 0
    rw [h0, pullbackTwoIso_ε a]
    simp only [flatKFlatCochainPullbackEpsilon, ObjectProperty.homMk_hom,
      HomologicalComplex.mkHomFromSingle_f]
    rfl
  have he_τ : τ.app (LR.obj (𝟙_ PcR.FullSubcategory)) ≫ e'.hom.app (𝟙_ PcR.FullSubcategory) =
      e.hom.app (𝟙_ PcR.FullSubcategory) ≫ LS.map fUnit := by
    have hspec := totalPullbackTwoMorphismComparison_hom_app_counit a
      (𝟙_ PcR.FullSubcategory).obj
    have hfactors :
        (((modulePullback R S f).mapHomotopyCategoryFactors (ComplexShape.up ℤ)).inv.app
          (𝟙_ PcR.FullSubcategory).obj) ≫ qS.map fUnit.hom = qS.map fUnit.hom := by
      simp [Functor.mapHomotopyCategoryFactors]
    have hfactors' :
        DerivedCategory.Qh.map
            (((modulePullback R S f').mapHomotopyCategoryFactors (ComplexShape.up ℤ)).inv.app
              (𝟙_ PcR.FullSubcategory).obj) = 𝟙 _ := by
      simp [Functor.mapHomotopyCategoryFactors]
    change τ.app (LR.obj (𝟙_ PcR.FullSubcategory)) ≫
        (totalLeftPullbackFlatKFlatComparison R S f').app (𝟙_ PcR.FullSubcategory) =
      (totalLeftPullbackFlatKFlatComparison R S f).app (𝟙_ PcR.FullSubcategory) ≫
        DerivedCategory.Qh.map (qS.map fUnit.hom)
    dsimp only [totalLeftPullbackFlatKFlatComparison]
    rw [Category.assoc, ← DerivedCategory.Qh.map_comp, hfactors, hfactors']
    erw [Category.comp_id]
    exact hspec
  have hinv_τ : e.inv.app (𝟙_ PcR.FullSubcategory) ≫ τ.app (LR.obj (𝟙_ PcR.FullSubcategory)) =
      LS.map fUnit ≫ e'.inv.app (𝟙_ PcR.FullSubcategory) := by
    rw [← cancel_mono (e'.hom.app (𝟙_ PcR.FullSubcategory)), Category.assoc, Category.assoc,
      he_τ, ← Category.assoc, Iso.inv_hom_id_app, Category.id_comp, Iso.inv_hom_id_app]
    exact (Category.comp_id _).symm
  have hεF : ε F = ε (P ⋙ LS) ≫ e.inv.app (𝟙_ PcR.FullSubcategory) ≫
      F.map (Functor.OplaxMonoidal.η LR) :=
    totalLeftPullback_ε_eq f
  have hεF' : ε F' = ε (P' ⋙ LS) ≫ e'.inv.app (𝟙_ PcR.FullSubcategory) ≫
      F'.map (Functor.OplaxMonoidal.η LR) :=
    totalLeftPullback_ε_eq f'
  have hnat : F.map (Functor.OplaxMonoidal.η LR) ≫ τ.app (𝟙_ (DerivedCategory AR)) =
      τ.app (LR.obj (𝟙_ PcR.FullSubcategory)) ≫ F'.map (Functor.OplaxMonoidal.η LR) :=
    τ.naturality (Functor.OplaxMonoidal.η LR)
  change ε F ≫ τ.app (𝟙_ (DerivedCategory AR)) = ε F'
  rw [hεF, hεF', Category.assoc, Category.assoc, hnat, ← Category.assoc (e.inv.app _), hinv_τ]
  simp only [Functor.LaxMonoidal.comp_ε, Category.assoc, ← LS.map_comp_assoc, hCochainUnit]

end CategoryTheory.Sheaf
