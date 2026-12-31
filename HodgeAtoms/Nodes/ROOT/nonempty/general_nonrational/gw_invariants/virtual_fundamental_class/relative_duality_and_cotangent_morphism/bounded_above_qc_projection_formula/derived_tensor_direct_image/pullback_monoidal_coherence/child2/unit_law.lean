module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_monoidal_coherence.child1_public.totalPullbackIdentityComparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_monoidal_coherence.child1
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.modulePullbackIdIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.adj_map_laws
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child2_ring_map.api

import HodgeAtoms.Nodes.Concepts.monoidal_adjunction.left_adjoint_id_iso_unit

public noncomputable section

open CategoryTheory MonoidalCategory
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

private lemma directImageIdIso_ε
    {C : Type w} [Category.{w} C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    (R : Sheaf J CommRingCat.{w}) :
    (moduleDirectImageLaxMonoidal R R (RingedToposMorphism.id R)).ε ≫
      (moduleDirectImageIdIso R).hom.app (𝟙_ (SheafOfModules.{w} (ringCatSheaf R))) =
    𝟙 (𝟙_ (SheafOfModules.{w} (ringCatSheaf R))) := by
  have hAdj := ringedDirectImage_adjMap_laws.1 R
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro V
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro r
  change ((moduleDirectImageRingMap (RingedToposMorphism.id R)).hom.app V) r = r
  rw [moduleDirectImageRingMap_def, sheafCompose_map_hom, Functor.whiskerRight_app]
  have hV := congrArg (fun h => h.hom.app V r) hAdj
  simp only [sheafCompose_map_hom, Functor.whiskerRight_app,
    ObjectProperty.FullSubcategory.id_hom, NatTrans.id_app] at hV
  exact hV

private lemma pullbackIdIso_ε
    {C : Type w} [Category.{w} C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    (R : Sheaf J CommRingCat.{w}) :
    letI := modulePullbackMonoidal R R (RingedToposMorphism.id R)
    Functor.LaxMonoidal.ε (modulePullback R R (RingedToposMorphism.id R)) ≫
      (modulePullbackIdIso R).hom.app (𝟙_ (SheafOfModules.{w} (ringCatSheaf R))) =
    𝟙 (𝟙_ (SheafOfModules.{w} (ringCatSheaf R))) := by
  rw [modulePullbackIdIso]
  exact @Adjunction.leftAdjointIdIso_ε_of_right_ε _ _ _ _ _
    (modulePullbackDirectImageAdjunction R R (RingedToposMorphism.id R))
    (moduleDirectImageLaxMonoidal R R (RingedToposMorphism.id R))
    (modulePullbackMonoidal R R (RingedToposMorphism.id R))
    rfl (moduleDirectImageIdIso R) (directImageIdIso_ε R)

set_option backward.isDefEq.respectTransparency false in
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_monoidal_coherence.child2.unit_law"]
theorem totalPullbackIdentityComparison_unit_law :
    ∀ {C : Type w} [Category.{w} C] {J : GrothendieckTopology C}
        [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
        [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
        (R : Sheaf J CommRingCat.{w})
        [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
        [(modulePullback R R (RingedToposMorphism.id R)).Additive]
        [Functor.HasLeftDerivedFunctor
          ((modulePullback R R (RingedToposMorphism.id R)).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
            DerivedCategory.Qh)
          (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))],
        letI : (ringedToposTotalLeftPullback R R (RingedToposMorphism.id R)).LaxMonoidal :=
          (pullback_symmetric_monoidal R R (RingedToposMorphism.id R)).toLaxMonoidal
        letI : (𝟭 (DerivedCategory (SheafOfModules.{w} (ringCatSheaf R)))).LaxMonoidal := inferInstance
        Functor.LaxMonoidal.ε (ringedToposTotalLeftPullback R R (RingedToposMorphism.id R)) ≫
          (totalPullbackIdentityComparison R).hom.app
            (MonoidalCategoryStruct.tensorUnit
              (DerivedCategory (SheafOfModules.{w} (ringCatSheaf R)))) =
          Functor.LaxMonoidal.ε
            (𝟭 (DerivedCategory (SheafOfModules.{w} (ringCatSheaf R)))) := by
  intro C _ J _ _ _ R _ hAdd hLeft
  let φ := RingedToposMorphism.id R
  let AR := SheafOfModules.{w} (ringCatSheaf R)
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
  let _ : PcR.IsMonoidal := flat_kflat_monoidal_closure R
  let _ : WR.IsMonoidal := flat_kflat_quasi_isomorphisms_monoidal R
  let _ : LR.Monoidal :=
    inferInstanceAs (Localization.Monoidal.toMonoidalCategory LR WR (Iso.refl _)).Monoidal
  let F := ringedToposTotalLeftPullback R R φ
  let P := flatKFlatCochainPullback R R φ
  let _ : F.Monoidal := Localization.Monoidal.functorMonoidalOfComp LR WR F (P ⋙ LR)
  let e := Localization.Lifting.iso LR WR (P ⋙ LR) F
  let τ := (totalPullbackIdentityComparison R).hom
  let fUnit : P.obj (𝟙_ PcR.FullSubcategory) ⟶ 𝟙_ PcR.FullSubcategory :=
    ObjectProperty.homMk
      ((NatIso.mapHomologicalComplex (modulePullbackIdIso R) (ComplexShape.up ℤ)).hom.app
          (𝟙_ PcR.FullSubcategory).obj ≫
        (Functor.mapHomologicalComplexIdIso AR (ComplexShape.up ℤ)).hom.app
          (𝟙_ PcR.FullSubcategory).obj)
  have hCochainUnit : Functor.LaxMonoidal.ε P ≫ fUnit = 𝟙 (𝟙_ PcR.FullSubcategory) := by
    apply InducedCategory.hom_ext
    apply HomologicalComplex.from_single_hom_ext
    have h0 :
        ((flatKFlatCochainPullbackEpsilon R R φ).hom ≫ fUnit.hom).f 0 =
        (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) (0 : ℤ) (𝟙_ AR)).hom ≫
          (letI := modulePullbackMonoidal R R φ
           Functor.LaxMonoidal.ε (modulePullback R R φ) ≫
             (modulePullbackIdIso R).hom.app (𝟙_ AR)) ≫
          (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) (0 : ℤ) (𝟙_ AR)).inv := by
      simp only [HomologicalComplex.comp_f, flatKFlatCochainPullbackEpsilon, fUnit,
        ObjectProperty.homMk_hom, HomologicalComplex.mkHomFromSingle_f, Category.assoc]
      change (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) (0 : ℤ) (𝟙_ AR)).hom ≫
        (letI := modulePullbackMonoidal R R φ; Functor.LaxMonoidal.ε (modulePullback R R φ)) ≫
        (modulePullback R R φ).map (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) (0 : ℤ) (𝟙_ AR)).inv ≫
        (modulePullbackIdIso R).hom.app ((𝟙_ PcR.FullSubcategory).obj.X 0) ≫ 𝟙 _ = _
      rw [Category.comp_id]
      erw [(modulePullbackIdIso R).hom.naturality]
      rfl
    change ((flatKFlatCochainPullbackEpsilon R R φ).hom ≫ fUnit.hom).f 0 =
      𝟙 ((𝟙_ PcR.FullSubcategory).obj.X 0)
    rw [h0, pullbackIdIso_ε R, Category.id_comp, Iso.hom_inv_id]
    rfl
  have he_τ : e.hom.app (𝟙_ PcR.FullSubcategory) ≫ LR.map fUnit =
      τ.app (LR.obj (𝟙_ PcR.FullSubcategory)) := by
    have hcounit := totalPullbackIdentityComparison_counit R (𝟙_ PcR.FullSubcategory).obj
    have hfactors :
        (((modulePullback R R φ).mapHomotopyCategoryFactors (ComplexShape.up ℤ)).inv.app
          (𝟙_ PcR.FullSubcategory).obj) ≫ qR.map fUnit.hom = qR.map fUnit.hom := by
      simp [Functor.mapHomotopyCategoryFactors]
    change (totalLeftPullbackFlatKFlatComparison R R φ).app (𝟙_ PcR.FullSubcategory) ≫
        DerivedCategory.Qh.map (qR.map fUnit.hom) = _
    dsimp only [totalLeftPullbackFlatKFlatComparison]
    rw [Category.assoc, ← DerivedCategory.Qh.map_comp, hfactors]
    exact hcounit
  have hinv_τ : e.inv.app (𝟙_ PcR.FullSubcategory) ≫ τ.app (LR.obj (𝟙_ PcR.FullSubcategory)) =
      LR.map fUnit := by
    rw [← he_τ, ← Category.assoc, Iso.inv_hom_id_app, Category.id_comp]
  have hεF : Functor.LaxMonoidal.ε F =
      Functor.LaxMonoidal.ε (P ⋙ LR) ≫ e.inv.app (𝟙_ PcR.FullSubcategory) ≫
        F.map (Functor.OplaxMonoidal.η LR) :=
    Localization.Monoidal.functorMonoidalOfComp_ε LR WR F (P ⋙ LR)
  have hnat : F.map (Functor.OplaxMonoidal.η LR) ≫ τ.app (𝟙_ (DerivedCategory AR)) =
      τ.app (LR.obj (𝟙_ PcR.FullSubcategory)) ≫ Functor.OplaxMonoidal.η LR :=
    τ.naturality (Functor.OplaxMonoidal.η LR)
  change Functor.LaxMonoidal.ε F ≫ τ.app (𝟙_ (DerivedCategory AR)) =
    Functor.LaxMonoidal.ε (𝟭 (DerivedCategory AR))
  rw [hεF, Category.assoc, Category.assoc, hnat, ← Category.assoc (e.inv.app _), hinv_τ]
  simp only [Functor.LaxMonoidal.comp_ε, Category.assoc, ← LR.map_comp_assoc, hCochainUnit]
  rw [LR.map_id, Category.id_comp, Functor.Monoidal.ε_η]
  rfl

end CategoryTheory.Sheaf
