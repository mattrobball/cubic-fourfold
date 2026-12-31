module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_monoidal_coherence.child1_public.totalPullbackIdentityComparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_monoidal_coherence.child1
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.modulePullbackIdIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.moduleDirectImageIdIso.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child2_mu_bilinear_fun.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child2_bilinear.api.app_tmul
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child4_mu.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child4_mu_app.api

import HodgeAtoms.Nodes.Concepts.monoidal_adjunction.left_adjoint_id_iso_tensor

public noncomputable section

open CategoryTheory MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)

set_option synthInstance.maxSize 512

universe w

namespace CategoryTheory.Sheaf

section GeometricId

attribute [local instance high] SemiCartesianMonoidalCategory.toMonoidalCategory

private lemma geometricId_μ_eq_id
    {C : Type w} [Category.{w} C] {J : GrothendieckTopology C}
    (X Y : Sheaf J (Type w)) :
    letI : Limits.PreservesLimitsOfSize.{0, 0} (GeometricMorphism.id J).R :=
      (GeometricMorphism.id J).adj.rightAdjoint_preservesLimits
    letI : Limits.PreservesFiniteProducts (GeometricMorphism.id J).R := inferInstance
    letI : (GeometricMorphism.id J).R.Monoidal :=
      Functor.Monoidal.ofChosenFiniteProducts (GeometricMorphism.id J).R
    Functor.LaxMonoidal.μ (GeometricMorphism.id J).R X Y = 𝟙 (X ⊗ Y) := by
  let _ : Limits.PreservesLimitsOfSize.{0, 0} (GeometricMorphism.id J).R :=
    (GeometricMorphism.id J).adj.rightAdjoint_preservesLimits
  let _ : Limits.PreservesFiniteProducts (GeometricMorphism.id J).R := inferInstance
  let _ : (GeometricMorphism.id J).R.Monoidal :=
    Functor.Monoidal.ofChosenFiniteProducts (GeometricMorphism.id J).R
  apply (cancel_epi (Functor.OplaxMonoidal.δ (GeometricMorphism.id J).R X Y)).1
  rw [Functor.Monoidal.δ_μ]
  symm
  refine (Category.comp_id _).trans ?_
  apply CartesianMonoidalCategory.hom_ext
  · erw [Functor.OplaxMonoidal.δ_fst]
  · erw [Functor.OplaxMonoidal.δ_snd]

set_option backward.isDefEq.respectTransparency false in
private lemma muBilinearFun_id_eq
    {C : Type w} [Category.{w} C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    (R : Sheaf J CommRingCat.{w})
    (M N : SheafOfModules.{w} (ringCatSheaf R))
    (V : Cᵒᵖ)
    (m : ((moduleDirectImage (RingedToposMorphism.id R)).obj M).val.obj V)
    (n : ((moduleDirectImage (RingedToposMorphism.id R)).obj N).val.obj V) :
    moduleDirectImageLaxMonoidalMuBilinearFun (RingedToposMorphism.id R) M N V m n =
      (moduleTensorBilinearSheafMap R M N).hom.app V (m, n) := by
  rw [moduleDirectImageLaxMonoidalMuBilinearFun_eq (RingedToposMorphism.id R) M N V m n]
  erw [geometricId_μ_eq_id, Category.id_comp]
  rfl

end GeometricId

section DirectImageIdMu

set_option backward.isDefEq.respectTransparency false

private lemma adj_left_map_eq_homEquiv_symm
    {C D : Type*} [Category* C] [Category* D]
    {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R) {X Y : C} (f : X ⟶ Y) :
    L.map f = (adj.homEquiv X (L.obj Y)).symm (f ≫ adj.unit.app Y) := by
  apply (adj.homEquiv X (L.obj Y)).injective
  rw [Equiv.apply_symm_apply, Adjunction.homEquiv_unit]
  exact (adj.unit.naturality f).symm

private lemma homEquiv_symm_comp_eq_map
    {C D : Type*} [Category* C] [Category* D]
    {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R)
    {X X' : C} {Y : D} (p : X ⟶ R.obj Y) (g : Y ⟶ L.obj X') (h : X ⟶ X')
    (hp : p ≫ R.map g = h ≫ adj.unit.app X') :
    (adj.homEquiv X Y).symm p ≫ g = L.map h := by
  rw [← adj.homEquiv_naturality_right_symm, hp]
  exact (adj_left_map_eq_homEquiv_symm adj h).symm

attribute [local irreducible] moduleDirectImageIdIso

private lemma directImage_μ_pt
    {C : Type w} [Category.{w} C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {R : Sheaf J CommRingCat.{w}} (φ : RingedToposMorphism R R)
    (M N : SheafOfModules.{w} (ringCatSheaf R))
    (eM : (moduleDirectImage φ).obj M ⟶ M)
    (eN : (moduleDirectImage φ).obj N ⟶ N)
    (eMN : (moduleDirectImage φ).obj (M ⊗ N) ⟶ M ⊗ N)
    (V : Cᵒᵖ)
    (hBilin : ∀ m n,
      (eMN.val.app V).hom (moduleDirectImageLaxMonoidalMuBilinearFun φ M N V m n) =
      (moduleTensorBilinearSheafMap R M N).hom.app V
        ((eM.val.app V).hom m, (eN.val.app V).hom n))
    (m : ((moduleDirectImage φ).obj M).val.obj V)
    (n : ((moduleDirectImage φ).obj N).val.obj V) :
    let adj := PresheafOfModules.sheafificationAdjunction (𝟙 (ringCatSheaf R).obj)
    ((moduleDirectImageLaxMonoidalMuPresheafApp φ M N V ≫
        ((SheafOfModules.forget (ringCatSheaf R) ⋙
          PresheafOfModules.restrictScalars (𝟙 (ringCatSheaf R).obj)).map
          (eMN ≫ (M.tensorUnderlyingIso N).hom)).app V).hom)
      (m ⊗ₜ[↑(R.obj.obj V)] n) =
    (((eM.val ⊗ₘ eN.val).app V ≫
        (adj.unit.app (M.val ⊗ N.val)).app V).hom)
      (m ⊗ₜ[↑(R.obj.obj V)] n) := by
  intro adj
  have hApp := PresheafOfModulesOfCommRing.tensorHom_app eM.val eN.val V
  have hRightApp {P Q : SheafOfModules.{w} (ringCatSheaf R)} (ψ : P ⟶ Q) (x : P.val.obj V) :
      (((SheafOfModules.forget (ringCatSheaf R) ⋙
          PresheafOfModules.restrictScalars (𝟙 (ringCatSheaf R).obj)).map ψ).app V).hom x =
        (ψ.val.app V).hom x := rfl
  have hLift :
      (TensorProduct.lift (moduleDirectImageLaxMonoidalMuBilinear φ M N V))
          (m ⊗ₜ[↑(R.obj.obj V)] n) =
        moduleDirectImageLaxMonoidalMuBilinearFun φ M N V m n := rfl
  have hInvHom : ∀ z,
      (((M.tensorUnderlyingIso N).hom.val.app V).hom)
        ((((M.tensorUnderlyingIso N).inv.val.app V).hom) z) = z := fun z =>
    congrArg (fun u => (u.val.app V).hom z) (M.tensorUnderlyingIso N).inv_hom_id
  have hLHS :
      ((moduleDirectImageLaxMonoidalMuPresheafApp φ M N V ≫
          ((SheafOfModules.forget (ringCatSheaf R) ⋙
            PresheafOfModules.restrictScalars (𝟙 (ringCatSheaf R).obj)).map
            (eMN ≫ (M.tensorUnderlyingIso N).hom)).app V).hom)
        (m ⊗ₜ[↑(R.obj.obj V)] n) =
      ((adj.unit.app (M.val ⊗ N.val)).app V).hom
        ((eM.val.app V).hom m ⊗ₜ[↑(R.obj.obj V)] (eN.val.app V).hom n) := by
    simp only [moduleDirectImageLaxMonoidalMuPresheafApp, ModuleCat.hom_comp,
      ModuleCat.hom_ofHom, LinearMap.comp_apply]
    erw [hLift, hRightApp]
    simp only [SheafOfModules.comp_val, PresheafOfModules.comp_app, ModuleCat.hom_comp,
      LinearMap.comp_apply]
    rw [hBilin m n, moduleTensorBilinearSheafMap_app_tmul R M N V, hInvHom]
  have hRHS_pt :
      (((eM.val ⊗ₘ eN.val).app V ≫
          (adj.unit.app (M.val ⊗ N.val)).app V).hom)
        (m ⊗ₜ[↑(R.obj.obj V)] n) =
      ((adj.unit.app (M.val ⊗ N.val)).app V).hom
        ((eM.val.app V).hom m ⊗ₜ[↑(R.obj.obj V)] (eN.val.app V).hom n) := by
    simp only [hApp, ModuleCat.hom_comp, LinearMap.comp_apply]
    have hT :
        (ModuleCat.Hom.hom
            (PresheafOfModules.Hom.app' eM.val V ⊗ₘ PresheafOfModules.Hom.app' eN.val V))
          (m ⊗ₜ[↑(R.obj.obj V)] n) =
        (ModuleCat.Hom.hom (eM.val.app V) m) ⊗ₜ[↑(R.obj.obj V)]
          (ModuleCat.Hom.hom (eN.val.app V) n) := rfl
    erw [hT]
    rfl
  exact hLHS.trans hRHS_pt.symm

private lemma directImage_μ_of_bilin
    {C : Type w} [Category.{w} C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {R : Sheaf J CommRingCat.{w}} (φ : RingedToposMorphism R R)
    (M N : SheafOfModules.{w} (ringCatSheaf R))
    (eM : (moduleDirectImage φ).obj M ⟶ M)
    (eN : (moduleDirectImage φ).obj N ⟶ N)
    (eMN : (moduleDirectImage φ).obj (M ⊗ N) ⟶ M ⊗ N)
    (hBilin : ∀ (V : Cᵒᵖ) m n,
      (eMN.val.app V).hom (moduleDirectImageLaxMonoidalMuBilinearFun φ M N V m n) =
      (moduleTensorBilinearSheafMap R M N).hom.app V
        ((eM.val.app V).hom m, (eN.val.app V).hom n)) :
    moduleDirectImageLaxMonoidalMu φ M N ≫ eMN =
    eM ⊗ₘ eN := by
  rw [← cancel_mono (M.tensorUnderlyingIso N).hom, Category.assoc,
    _root_.SheafOfModules.tensorUnderlyingIso_naturality eM eN,
    moduleDirectImageLaxMonoidalMu, Category.assoc]
  rw [cancel_epi (((moduleDirectImage φ).obj M).tensorUnderlyingIso
    ((moduleDirectImage φ).obj N)).hom]
  refine homEquiv_symm_comp_eq_map
    (PresheafOfModules.sheafificationAdjunction (𝟙 (ringCatSheaf R).obj)) _ _ _ ?_
  apply PresheafOfModules.hom_ext
  intro V
  simp only [PresheafOfModules.comp_app]
  apply ModuleCat.MonoidalCategory.tensor_ext
  intro m n
  exact directImage_μ_pt φ M N eM eN eMN V (hBilin V) m n

/-- The direct-image identity comparison respects the tensor product. -/
@[blueprint "_private.HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_monoidal_coherence.child2.tensor_law.0.CategoryTheory.Sheaf.directImageIdIso_μ"]
theorem directImageIdIso_μ
    {C : Type w} [Category.{w} C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    (R : Sheaf J CommRingCat.{w})
    (M N : SheafOfModules.{w} (ringCatSheaf R)) :
    (moduleDirectImageLaxMonoidal R R (RingedToposMorphism.id R)).μ M N ≫
      (moduleDirectImageIdIso R).hom.app (M ⊗ N) =
    (moduleDirectImageIdIso R).hom.app M ⊗ₘ (moduleDirectImageIdIso R).hom.app N := by
  refine directImage_μ_of_bilin (RingedToposMorphism.id R) M N
    ((moduleDirectImageIdIso R).hom.app M)
    ((moduleDirectImageIdIso R).hom.app N)
    ((moduleDirectImageIdIso R).hom.app (M ⊗ N)) ?_
  intro V m n
  have hM := moduleDirectImageIdIso_hom_app_apply R M V m
  have hN := moduleDirectImageIdIso_hom_app_apply R N V n
  have hMN := moduleDirectImageIdIso_hom_app_apply R (M ⊗ N) V
    (moduleDirectImageLaxMonoidalMuBilinearFun (RingedToposMorphism.id R) M N V m n)
  erw [hMN, hM, hN]
  exact muBilinearFun_id_eq R M N V m n

end DirectImageIdMu

attribute [local instance]
  derived_monoidal_structure
  derived_symmetric_monoidal_tensor
  flatCochainLocalization
  flatKFlatCochainPullbackMonoidal
  totalLeftPullbackFlatKFlatLifting

private lemma pullbackIdIso_μ
    {C : Type w} [Category.{w} C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    (R : Sheaf J CommRingCat.{w})
    (M N : SheafOfModules.{w} (ringCatSheaf R)) :
    letI := modulePullbackMonoidal R R (RingedToposMorphism.id R)
    Functor.LaxMonoidal.μ (modulePullback R R (RingedToposMorphism.id R)) M N ≫
      (modulePullbackIdIso R).hom.app (M ⊗ N) =
    (modulePullbackIdIso R).hom.app M ⊗ₘ (modulePullbackIdIso R).hom.app N := by
  rw [modulePullbackIdIso]
  exact @Adjunction.leftAdjointIdIso_μ_of_right_μ _ _ _ _ _
    (modulePullbackDirectImageAdjunction R R (RingedToposMorphism.id R))
    (moduleDirectImageLaxMonoidal R R (RingedToposMorphism.id R))
    (modulePullbackMonoidal R R (RingedToposMorphism.id R))
    (fun _ _ => rfl) (moduleDirectImageIdIso R) (directImageIdIso_μ R) M N

set_option backward.isDefEq.respectTransparency false in
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_monoidal_coherence.child2.tensor_law"]
theorem totalPullbackIdentityComparison_tensor_law :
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
        ∀ (X Y : DerivedCategory (SheafOfModules.{w} (ringCatSheaf R))),
          Functor.LaxMonoidal.μ
              (ringedToposTotalLeftPullback R R (RingedToposMorphism.id R)) X Y ≫
            (totalPullbackIdentityComparison R).hom.app
              (MonoidalCategoryStruct.tensorObj X Y) =
          MonoidalCategoryStruct.tensorHom
              ((totalPullbackIdentityComparison R).hom.app X)
              ((totalPullbackIdentityComparison R).hom.app Y) ≫
            Functor.LaxMonoidal.μ
              (𝟭 (DerivedCategory (SheafOfModules.{w} (ringCatSheaf R)))) X Y := by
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
  let G := 𝟭 (DerivedCategory AR)
  let P := flatKFlatCochainPullback R R φ
  let _ : F.Monoidal := Localization.Monoidal.functorMonoidalOfComp LR WR F (P ⋙ LR)
  let e := Localization.Lifting.iso LR WR (P ⋙ LR) F
  let τ : F ⟶ G := (totalPullbackIdentityComparison R).hom
  let fObj : ∀ x : PcR.FullSubcategory, P.obj x ⟶ x := fun x =>
    ObjectProperty.homMk
      ((NatIso.mapHomologicalComplex (modulePullbackIdIso R) (ComplexShape.up ℤ)).hom.app x.obj ≫
        (Functor.mapHomologicalComplexIdIso AR (ComplexShape.up ℤ)).hom.app x.obj)
  have hCochainMu : ∀ x y : PcR.FullSubcategory,
      Functor.LaxMonoidal.μ P x y ≫ fObj (x ⊗ y) = fObj x ⊗ₘ fObj y := by
    intro x y
    apply InducedCategory.hom_ext
    apply HomologicalComplex.hom_ext
    intro n
    apply HomologicalComplex.mapBifunctor.hom_ext
    intro p q hpq
    simp only [ObjectProperty.FullSubcategory.comp_hom, HomologicalComplex.comp_f]
    change HomologicalComplex.ιTensorObj ((P.obj x).obj) ((P.obj y).obj) p q n hpq ≫
        ((flatKFlatCochainPullbackMu R R φ x y).hom.f n ≫ (fObj (x ⊗ y)).hom.f n) =
      HomologicalComplex.ιTensorObj ((P.obj x).obj) ((P.obj y).obj) p q n hpq ≫
        ((fObj x ⊗ₘ fObj y).hom).f n
    erw [flatKFlatCochainPullbackMu_eq R R φ x y]
    dsimp only [ObjectProperty.homMk_hom]
    simp only [flatKFlatCochainPullbackMuApp_eq]
    erw [HomologicalComplex.ι_mapBifunctorDesc_assoc]
    have hLHS :
        (letI := modulePullbackMonoidal R R φ; Functor.LaxMonoidal.μ (modulePullback R R φ) (x.obj.X p) (y.obj.X q)) ≫
          (modulePullback R R φ).map (HomologicalComplex.ιTensorObj x.obj y.obj p q n hpq) ≫
          (fObj (x ⊗ y)).hom.f n =
        ((modulePullbackIdIso R).hom.app (x.obj.X p) ⊗ₘ (modulePullbackIdIso R).hom.app (y.obj.X q)) ≫
          HomologicalComplex.ιTensorObj x.obj y.obj p q n hpq := by
      have hf : (fObj (x ⊗ y)).hom.f n = (modulePullbackIdIso R).hom.app ((x ⊗ y).obj.X n) := by
        simp [fObj]
      rw [hf]
      erw [(modulePullbackIdIso R).hom.naturality]
      rw [← Category.assoc, pullbackIdIso_μ R (x.obj.X p) (y.obj.X q)]
      rfl
    have hRHS :
        HomologicalComplex.ιTensorObj ((P.obj x).obj) ((P.obj y).obj) p q n hpq ≫
            ((fObj x ⊗ₘ fObj y).hom).f n =
          ((modulePullbackIdIso R).hom.app (x.obj.X p) ⊗ₘ (modulePullbackIdIso R).hom.app (y.obj.X q)) ≫
            HomologicalComplex.ιTensorObj x.obj y.obj p q n hpq := by
      have htx : (fObj x).hom.f p = (modulePullbackIdIso R).hom.app (x.obj.X p) := by simp [fObj]
      have hty : (fObj y).hom.f q = (modulePullbackIdIso R).hom.app (y.obj.X q) := by simp [fObj]
      erw [HomologicalComplex.ι_mapBifunctorMap]
      rw [htx, hty]
      rfl
    rw [Category.assoc, hLHS, hRHS]
  have hinv_τ : ∀ x : PcR.FullSubcategory, e.inv.app x ≫ τ.app (LR.obj x) = LR.map (fObj x) := by
    intro x
    have he_τ : e.hom.app x ≫ LR.map (fObj x) = τ.app (LR.obj x) := by
      have hcounit := totalPullbackIdentityComparison_counit R x.obj
      have hfactors :
          (((modulePullback R R φ).mapHomotopyCategoryFactors (ComplexShape.up ℤ)).inv.app x.obj) ≫
            qR.map (fObj x).hom = qR.map (fObj x).hom := by
        simp [Functor.mapHomotopyCategoryFactors]
      change (totalLeftPullbackFlatKFlatComparison R R φ).app x ≫
          DerivedCategory.Qh.map (qR.map (fObj x).hom) = _
      dsimp only [totalLeftPullbackFlatKFlatComparison]
      rw [Category.assoc, ← DerivedCategory.Qh.map_comp, hfactors]
      exact hcounit
    rw [← he_τ, ← Category.assoc, Iso.inv_hom_id_app, Category.id_comp]
  have hImage : ∀ x y : PcR.FullSubcategory,
      Functor.LaxMonoidal.μ F (LR.obj x) (LR.obj y) ≫ τ.app (LR.obj x ⊗ LR.obj y) =
        (τ.app (LR.obj x) ⊗ₘ τ.app (LR.obj y)) ≫ Functor.LaxMonoidal.μ G (LR.obj x) (LR.obj y) := by
    intro x y
    have hμF := Localization.Monoidal.functorMonoidalOfComp_μ LR WR F (P ⋙ LR) x y
    have hnat : F.map (Functor.OplaxMonoidal.δ LR x y) ≫ τ.app (LR.obj x ⊗ LR.obj y) =
        τ.app (LR.obj (x ⊗ y)) ≫ Functor.OplaxMonoidal.δ LR x y :=
      τ.naturality (Functor.OplaxMonoidal.δ LR x y)
    rw [hμF, Category.assoc, Category.assoc, Category.assoc, hnat,
      ← Category.assoc (e.inv.app _), hinv_τ (x ⊗ y)]
    simp only [Functor.LaxMonoidal.comp_μ, Category.assoc, ← LR.map_comp_assoc, hCochainMu x y]
    rw [← Functor.LaxMonoidal.μ_natural_assoc, Functor.Monoidal.μ_δ, Category.comp_id,
      tensorHom_comp_tensorHom]
    have hx : e.hom.app x ≫ LR.map (fObj x) = τ.app (LR.obj x) := by
      rw [← hinv_τ x, ← Category.assoc, Iso.hom_inv_id_app, Category.id_comp]
    have hy : e.hom.app y ≫ LR.map (fObj y) = τ.app (LR.obj y) := by
      rw [← hinv_τ y, ← Category.assoc, Iso.hom_inv_id_app, Category.id_comp]
    rw [hx, hy]
    change (τ.app (LR.obj x) ⊗ₘ τ.app (LR.obj y)) =
      (τ.app (LR.obj x) ⊗ₘ τ.app (LR.obj y)) ≫ 𝟙 _
    exact (Category.comp_id _).symm
  have hRedLeft : ∀ (Y : DerivedCategory AR)
      (_ : ∀ x : PcR.FullSubcategory,
        Functor.LaxMonoidal.μ F (LR.obj x) Y ≫ τ.app (LR.obj x ⊗ Y) =
          (τ.app (LR.obj x) ⊗ₘ τ.app Y) ≫ Functor.LaxMonoidal.μ G (LR.obj x) Y),
      ∀ X : DerivedCategory AR,
        Functor.LaxMonoidal.μ F X Y ≫ τ.app (X ⊗ Y) =
          (τ.app X ⊗ₘ τ.app Y) ≫ Functor.LaxMonoidal.μ G X Y := by
    intro Y m X
    let α : F ⋙ tensorRight (F.obj Y) ⟶ tensorRight Y ⋙ G :=
      { app := fun X => Functor.LaxMonoidal.μ F X Y ≫ τ.app (X ⊗ Y)
        naturality := by
          intro X X' u
          change (F.map u ▷ F.obj Y) ≫ Functor.LaxMonoidal.μ F X' Y ≫ τ.app (X' ⊗ Y) =
            (Functor.LaxMonoidal.μ F X Y ≫ τ.app (X ⊗ Y)) ≫ G.map (u ▷ Y)
          rw [Functor.LaxMonoidal.μ_natural_left_assoc, τ.naturality, Category.assoc] }
    let β : F ⋙ tensorRight (F.obj Y) ⟶ tensorRight Y ⋙ G :=
      { app := fun X => (τ.app X ⊗ₘ τ.app Y) ≫ Functor.LaxMonoidal.μ G X Y
        naturality := by
          intro X X' u
          change (F.map u ▷ F.obj Y) ≫ (τ.app X' ⊗ₘ τ.app Y) ≫ Functor.LaxMonoidal.μ G X' Y =
            ((τ.app X ⊗ₘ τ.app Y) ≫ Functor.LaxMonoidal.μ G X Y) ≫ G.map (u ▷ Y)
          have hT : (F.map u ▷ F.obj Y) ≫ (τ.app X' ⊗ₘ τ.app Y) =
              (τ.app X ⊗ₘ τ.app Y) ≫ (G.map u ▷ G.obj Y) := by
            rw [← tensorHom_id, ← tensorHom_id, tensorHom_comp_tensorHom,
              tensorHom_comp_tensorHom, τ.naturality, Category.id_comp, Category.comp_id]
          rw [← Category.assoc, hT, Category.assoc, Functor.LaxMonoidal.μ_natural_left,
            Category.assoc] }
    exact NatTrans.congr_app (Localization.natTrans_ext LR WR (fun x => m x) : α = β) X
  have hRedRight : ∀ (X : DerivedCategory AR)
      (_ : ∀ y : PcR.FullSubcategory,
        Functor.LaxMonoidal.μ F X (LR.obj y) ≫ τ.app (X ⊗ LR.obj y) =
          (τ.app X ⊗ₘ τ.app (LR.obj y)) ≫ Functor.LaxMonoidal.μ G X (LR.obj y)),
      ∀ Y : DerivedCategory AR,
        Functor.LaxMonoidal.μ F X Y ≫ τ.app (X ⊗ Y) =
          (τ.app X ⊗ₘ τ.app Y) ≫ Functor.LaxMonoidal.μ G X Y := by
    intro X m Y
    let α : F ⋙ tensorLeft (F.obj X) ⟶ tensorLeft X ⋙ G :=
      { app := fun Y => Functor.LaxMonoidal.μ F X Y ≫ τ.app (X ⊗ Y)
        naturality := by
          intro Y Y' u
          change (F.obj X ◁ F.map u) ≫ Functor.LaxMonoidal.μ F X Y' ≫ τ.app (X ⊗ Y') =
            (Functor.LaxMonoidal.μ F X Y ≫ τ.app (X ⊗ Y)) ≫ G.map (X ◁ u)
          rw [Functor.LaxMonoidal.μ_natural_right_assoc, τ.naturality, Category.assoc] }
    let β : F ⋙ tensorLeft (F.obj X) ⟶ tensorLeft X ⋙ G :=
      { app := fun Y => (τ.app X ⊗ₘ τ.app Y) ≫ Functor.LaxMonoidal.μ G X Y
        naturality := by
          intro Y Y' u
          change (F.obj X ◁ F.map u) ≫ (τ.app X ⊗ₘ τ.app Y') ≫ Functor.LaxMonoidal.μ G X Y' =
            ((τ.app X ⊗ₘ τ.app Y) ≫ Functor.LaxMonoidal.μ G X Y) ≫ G.map (X ◁ u)
          have hT : (F.obj X ◁ F.map u) ≫ (τ.app X ⊗ₘ τ.app Y') =
              (τ.app X ⊗ₘ τ.app Y) ≫ (G.obj X ◁ G.map u) := by
            rw [← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom,
              tensorHom_comp_tensorHom, τ.naturality, Category.id_comp, Category.comp_id]
          rw [← Category.assoc, hT, Category.assoc, Functor.LaxMonoidal.μ_natural_right,
            Category.assoc] }
    exact NatTrans.congr_app (Localization.natTrans_ext LR WR (fun y => m y) : α = β) Y
  intro X Y
  exact hRedLeft Y (fun x => hRedRight (LR.obj x) (fun y => hImage x y) Y) X

end CategoryTheory.Sheaf
