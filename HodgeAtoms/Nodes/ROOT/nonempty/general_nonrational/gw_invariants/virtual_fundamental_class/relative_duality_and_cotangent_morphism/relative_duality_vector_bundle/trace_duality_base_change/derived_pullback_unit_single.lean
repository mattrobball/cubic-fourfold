module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.single_pullback_comparison

/-!
# The unit of the derived pullback and the structure sheaf in degree zero
-/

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

variable {C D : Type w} [SmallCategory.{w} C] [SmallCategory.{w} D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
  {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}} (φ : RingedToposMorphism R S)
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]

set_option backward.isDefEq.respectTransparency false in
omit [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))] in
/-- On the unit complexes, the comparison of cochain pullback with the single complex undoes the
unit of the cochain pullback. -/
private theorem flatKFlatEpsilon_single
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]
    [(modulePullback R S φ).Additive] :
    letI := modulePullbackMonoidal R S φ
    (flatKFlatCochainPullbackEpsilon R S φ).hom ≫
      (HomologicalComplex.singleMapHomologicalComplex (modulePullback R S φ)
        (ComplexShape.up ℤ) 0).hom.app (𝟙_ (SheafOfModules.{w} (ringCatSheaf R))) ≫
      (HomologicalComplex.single (SheafOfModules.{w} (ringCatSheaf S)) (ComplexShape.up ℤ) 0).map
        (Functor.OplaxMonoidal.η (modulePullback R S φ)) = 𝟙 _ := by
  letI := modulePullbackMonoidal R S φ
  apply HomologicalComplex.from_single_hom_ext
  simp only [HomologicalComplex.comp_f, flatKFlatCochainPullbackEpsilon,
    ObjectProperty.homMk_hom, HomologicalComplex.mkHomFromSingle_f, Category.assoc,
    HomologicalComplex.singleMapHomologicalComplex_hom_app_self,
    HomologicalComplex.single_map_f_self, HomologicalComplex.id_f]
  have h1 : (modulePullback R S φ).map
      (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) (0 : ℤ)
        (𝟙_ (SheafOfModules.{w} (ringCatSheaf R)))).inv ≫
      (modulePullback R S φ).map
        (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) (0 : ℤ)
          (𝟙_ (SheafOfModules.{w} (ringCatSheaf R)))).hom = 𝟙 _ := by
    rw [← Functor.map_comp, Iso.inv_hom_id, Functor.map_id]
  erw [reassoc_of% h1, Iso.inv_hom_id_assoc, Functor.Monoidal.ε_η_assoc, Iso.hom_inv_id]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The unit comparison of the derived pullback along a morphism of ringed topoi, with both units
identified with structure sheaves in degree zero, is inverse to the degree-zero pullback comparison
of the structure sheaf. -/
@[blueprint "derived_pullback_unit_single"]
theorem totalPullback_unit_singleComparison :
    letI : (ringedToposTotalLeftPullback R S φ).LaxMonoidal :=
      (pullback_symmetric_monoidal R S φ).toLaxMonoidal
    letI := modulePullbackMonoidal R S φ
    let θR : 𝟙_ (DerivedCategory (SheafOfModules.{w} (ringCatSheaf R))) ⟶
        (DerivedCategory.singleFunctor (SheafOfModules.{w} (ringCatSheaf R)) 0).obj
          (SheafOfModules.unit (ringCatSheaf R)) :=
      (DerivedCategory.quotientCompQhIso (SheafOfModules.{w} (ringCatSheaf R))).hom.app
        (HomologicalComplex.tensorUnit (SheafOfModules.{w} (ringCatSheaf R)) (ComplexShape.up ℤ))
    let θS : 𝟙_ (DerivedCategory (SheafOfModules.{w} (ringCatSheaf S))) ⟶
        (DerivedCategory.singleFunctor (SheafOfModules.{w} (ringCatSheaf S)) 0).obj
          (SheafOfModules.unit (ringCatSheaf S)) :=
      (DerivedCategory.quotientCompQhIso (SheafOfModules.{w} (ringCatSheaf S))).hom.app
        (HomologicalComplex.tensorUnit (SheafOfModules.{w} (ringCatSheaf S)) (ComplexShape.up ℤ))
    Functor.LaxMonoidal.ε (ringedToposTotalLeftPullback R S φ) ≫
        (ringedToposTotalLeftPullback R S φ).map θR ≫
        HodgeAtoms.Stack.ringedToposSinglePullbackComparison φ 0
          (SheafOfModules.unit (ringCatSheaf R)) ≫
        (DerivedCategory.singleFunctor (SheafOfModules.{w} (ringCatSheaf S)) 0).map
          (Functor.OplaxMonoidal.η (modulePullback R S φ)) = θS := by
  intro θR θS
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
  let AS := SheafOfModules.{w} (ringCatSheaf S)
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
  let F := ringedToposTotalLeftPullback R S φ
  let P := flatKFlatCochainPullback R S φ
  let _ : F.Monoidal := Localization.Monoidal.functorMonoidalOfComp LR WR F (P ⋙ LS)
  letI := modulePullbackMonoidal R S φ
  have hAdd : (modulePullback R S φ).Additive :=
    (modulePullback_preserves_kflat_and_quasi_iso R S φ).choose
  let e := Localization.Lifting.iso LR WR (P ⋙ LS) F
  let C₀ : CochainComplex AR ℤ := (𝟙_ PcR.FullSubcategory).obj
  let κ : ((modulePullback R S φ).mapHomologicalComplex (ComplexShape.up ℤ)).obj C₀ ⟶
      (𝟙_ PcS.FullSubcategory).obj :=
    (HomologicalComplex.singleMapHomologicalComplex (modulePullback R S φ)
        (ComplexShape.up ℤ) 0).hom.app (𝟙_ AR) ≫
      (HomologicalComplex.single AS (ComplexShape.up ℤ) 0).map
        (Functor.OplaxMonoidal.η (modulePullback R S φ))
  have hκ : (Functor.LaxMonoidal.ε P).hom ≫ κ = 𝟙 _ := flatKFlatEpsilon_single φ
  have hεF : Functor.LaxMonoidal.ε F =
      Functor.LaxMonoidal.ε (P ⋙ LS) ≫ e.inv.app (𝟙_ PcR.FullSubcategory) ≫
        F.map (Functor.OplaxMonoidal.η LR) :=
    Localization.Monoidal.functorMonoidalOfComp_ε LR WR F (P ⋙ LS)
  -- the unit of the localization is the identity
  have hηR : Functor.OplaxMonoidal.η LR ≫ θR =
      (DerivedCategory.quotientCompQhIso AR).hom.app C₀ := by
    have h : Functor.OplaxMonoidal.η LR = 𝟙 _ := rfl
    rw [h]
    exact Category.id_comp _
  have hεS : Functor.LaxMonoidal.ε LS ≫
      (DerivedCategory.quotientCompQhIso AS).hom.app (𝟙_ PcS.FullSubcategory).obj = θS := by
    have h : Functor.LaxMonoidal.ε LS = 𝟙 _ := rfl
    rw [h]
    exact Category.id_comp _
  -- the degree-zero comparison through the localized comparison
  have hα : (ringedToposPullbackCochainComparison R S φ).app C₀ =
      F.map ((DerivedCategory.quotientCompQhIso AR).inv.app C₀) ≫
        e.hom.app (𝟙_ PcR.FullSubcategory) ≫
          (DerivedCategory.quotientCompQhIso AS).hom.app
            (((modulePullback R S φ).mapHomologicalComplex (ComplexShape.up ℤ)).obj C₀) := by
    simp only [ringedToposPullbackCochainComparison, NatTrans.comp_app, Functor.whiskerRight_app,
      Functor.whiskerLeft_app, Functor.associator_hom_app, Functor.associator_inv_app,
      Category.id_comp]
    exact congrArg (fun t => F.map ((DerivedCategory.quotientCompQhIso AR).inv.app C₀) ≫ t)
      (Category.assoc _ _ _).symm
  have hd : HodgeAtoms.Stack.ringedToposSinglePullbackComparison φ 0
        (SheafOfModules.unit (ringCatSheaf R)) ≫
      (DerivedCategory.singleFunctor AS 0).map
        (Functor.OplaxMonoidal.η (modulePullback R S φ)) =
      (ringedToposPullbackCochainComparison R S φ).app C₀ ≫ DerivedCategory.Q.map κ := by
    have h1 : F.map ((DerivedCategory.singleFunctorIsoCompQ AR 0).hom.app
        (SheafOfModules.unit (ringCatSheaf R))) = 𝟙 _ := F.map_id _
    have h2 : (DerivedCategory.singleFunctorIsoCompQ AS 0).inv.app
          ((modulePullback R S φ).obj (𝟙_ AR)) ≫
        (DerivedCategory.singleFunctor AS 0).map
          (Functor.OplaxMonoidal.η (modulePullback R S φ)) =
        DerivedCategory.Q.map ((HomologicalComplex.single AS (ComplexShape.up ℤ) 0).map
          (Functor.OplaxMonoidal.η (modulePullback R S φ))) :=
      Category.id_comp _
    change (F.map ((DerivedCategory.singleFunctorIsoCompQ AR 0).hom.app
        (SheafOfModules.unit (ringCatSheaf R))) ≫
      (ringedToposPullbackCochainComparison R S φ).app C₀ ≫
      DerivedCategory.Q.map ((HomologicalComplex.singleMapHomologicalComplex
        (modulePullback R S φ) (ComplexShape.up ℤ) 0).hom.app (𝟙_ AR)) ≫
      (DerivedCategory.singleFunctorIsoCompQ AS 0).inv.app _) ≫ _ = _
    rw [Category.assoc, Category.assoc, Category.assoc, h2, ← DerivedCategory.Q.map_comp, h1]
    exact Category.id_comp _
  have hsingle : F.map ((DerivedCategory.quotientCompQhIso AR).hom.app C₀) ≫
      HodgeAtoms.Stack.ringedToposSinglePullbackComparison φ 0
          (SheafOfModules.unit (ringCatSheaf R)) ≫
        (DerivedCategory.singleFunctor AS 0).map
          (Functor.OplaxMonoidal.η (modulePullback R S φ)) =
      e.hom.app (𝟙_ PcR.FullSubcategory) ≫
        (DerivedCategory.quotientCompQhIso AS).hom.app
          (((modulePullback R S φ).mapHomologicalComplex (ComplexShape.up ℤ)).obj C₀) ≫
          DerivedCategory.Q.map κ := by
    rw [hd, hα]
    simp only [Category.assoc, ← F.map_comp_assoc, Iso.hom_inv_id_app]
    erw [F.map_id, Category.id_comp]
  have hnat : LS.map (Functor.LaxMonoidal.ε P) ≫
      (DerivedCategory.quotientCompQhIso AS).hom.app
        (((modulePullback R S φ).mapHomologicalComplex (ComplexShape.up ℤ)).obj C₀) =
      (DerivedCategory.quotientCompQhIso AS).hom.app (𝟙_ PcS.FullSubcategory).obj ≫
        DerivedCategory.Q.map (Functor.LaxMonoidal.ε P).hom :=
    (DerivedCategory.quotientCompQhIso AS).hom.naturality (Functor.LaxMonoidal.ε P).hom
  change Functor.LaxMonoidal.ε F ≫ F.map θR ≫ _ = θS
  rw [hεF, Category.assoc, Category.assoc, ← F.map_comp_assoc, hηR, hsingle,
    Iso.inv_hom_id_app_assoc, Functor.LaxMonoidal.comp_ε, Category.assoc, reassoc_of% hnat,
    ← DerivedCategory.Q.map_comp, hκ, DerivedCategory.Q.map_id, Category.comp_id]
  exact hεS

end CategoryTheory.Sheaf
