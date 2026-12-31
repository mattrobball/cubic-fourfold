module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child4_mu_app
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child4_mu_app.api

@[expose] public section

open CategoryTheory HomologicalComplex MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)

set_option synthInstance.maxSize 512

universe w

namespace CategoryTheory.Sheaf

variable {C D : Type w} [SmallCategory.{w} C] [SmallCategory.{w} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}
variable [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify J AddCommGrpCat.{w}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify K AddCommGrpCat.{w}]
  [K.WEqualsLocallyBijective AddCommGrpCat.{w}]

/-- The two composites from `F(X_p) ⊗ F(Y_q)` to `F((X ⊗ Y)_j)` agree;
both end with the pullback of the summand inclusion into degree `j`. -/
lemma flatKFlatCochainPullbackMuAppD1Aux
    (R : Sheaf J CommRingCat.{w}) (S : Sheaf K CommRingCat.{w})
    (φ : RingedToposMorphism R S)
    (X Y : (ObjectProperty.inverseImage
      (fun X : HomotopyCategory (SheafOfModules.{w} (ringCatSheaf R)) (ComplexShape.up ℤ) =>
        CochainComplex.IsKFlat X.as ∧ ∀ n, Flat R (X.as.X n))
      (HomotopyCategory.quotient (SheafOfModules.{w} (ringCatSheaf R))
        (ComplexShape.up ℤ))).FullSubcategory)
    (p q j : ℤ) (h1 : p + 1 + q = j) :
    letI : (modulePullback R S φ).Monoidal := modulePullbackMonoidal R S φ
    (Functor.LaxMonoidal.μ (modulePullback R S φ) (X.obj.X p) (Y.obj.X q) ≫ (modulePullback R S φ).map (X.obj.d p (p + 1) ▷ Y.obj.X q) ≫ (modulePullback R S φ).map (X.obj.ιMapBifunctor Y.obj (curriedTensor (SheafOfModules.{w} (ringCatSheaf R))) (ComplexShape.up ℤ) (p + 1) q j h1) :
      (modulePullback R S φ).obj (X.obj.X p) ⊗ (modulePullback R S φ).obj (Y.obj.X q) ⟶
        (modulePullback R S φ).obj ((X.obj ⊗ Y.obj).X j)) =
    ((modulePullback R S φ).map (X.obj.d p (p + 1)) ▷ (modulePullback R S φ).obj (Y.obj.X q) ≫ Functor.LaxMonoidal.μ (modulePullback R S φ) (X.obj.X (p + 1)) (Y.obj.X q) ≫ (modulePullback R S φ).map (X.obj.ιMapBifunctor Y.obj (curriedTensor (SheafOfModules.{w} (ringCatSheaf R))) (ComplexShape.up ℤ) (p + 1) q j h1) :
      (modulePullback R S φ).obj (X.obj.X p) ⊗ (modulePullback R S φ).obj (Y.obj.X q) ⟶
        (modulePullback R S φ).obj ((X.obj ⊗ Y.obj).X j)) := by
  cat_disch

/-- Second differential component of the pullback tensor comparison. -/
lemma flatKFlatCochainPullbackMuAppD2Aux
    (R : Sheaf J CommRingCat.{w}) (S : Sheaf K CommRingCat.{w})
    (φ : RingedToposMorphism R S)
    (X Y : (ObjectProperty.inverseImage
      (fun X : HomotopyCategory (SheafOfModules.{w} (ringCatSheaf R)) (ComplexShape.up ℤ) =>
        CochainComplex.IsKFlat X.as ∧ ∀ n, Flat R (X.as.X n))
      (HomotopyCategory.quotient (SheafOfModules.{w} (ringCatSheaf R))
        (ComplexShape.up ℤ))).FullSubcategory)
    (p q j : ℤ) (h2 : p + (q + 1) = j) :
    letI : (modulePullback R S φ).Monoidal := modulePullbackMonoidal R S φ
    ↑((ComplexShape.up ℤ).ε p) • (Functor.LaxMonoidal.μ (modulePullback R S φ) (X.obj.X p) (Y.obj.X q) ≫ (modulePullback R S φ).map (X.obj.X p ◁ Y.obj.d q (q + 1)) ≫ (modulePullback R S φ).map (X.obj.ιMapBifunctor Y.obj (curriedTensor (SheafOfModules.{w} (ringCatSheaf R))) (ComplexShape.up ℤ) p (q + 1) j h2)) = ↑((ComplexShape.up ℤ).ε p) • ((modulePullback R S φ).obj (X.obj.X p) ◁ (modulePullback R S φ).map (Y.obj.d q (q + 1)) ≫ Functor.LaxMonoidal.μ (modulePullback R S φ) (X.obj.X p) (Y.obj.X (q + 1)) ≫ (modulePullback R S φ).map (X.obj.ιMapBifunctor Y.obj (curriedTensor (SheafOfModules.{w} (ringCatSheaf R))) (ComplexShape.up ℤ) p (q + 1) j h2)) := by
  cat_disch

/-- Additivity of the module pullback. -/
lemma flatKFlatCochainPullbackMuCommAdditiveAux
    (R : Sheaf J CommRingCat.{w}) (S : Sheaf K CommRingCat.{w})
    (φ : RingedToposMorphism R S) :
    (modulePullback R S φ).Additive := by
  let α := (sheafCompose K (forget₂ CommRingCat RingCat.{w})).map φ.structureMap ≫ (Functor.sheafPushforwardContinuousId RingCat.{w} K).inv.app (ringCatSheaf S)
  letI : (PresheafOfModules.pushforward.{w} (F := 𝟭 D) α.hom).IsRightAdjoint := Functor.isRightAdjoint_of_leftAdjointObjIsDefined_eq_top (PresheafOfModules.pullbackObjIsDefined_eq_top (F := 𝟭 D) α.hom)
  letI : (SheafOfModules.pushforward α).IsRightAdjoint := (SheafOfModules.PullbackConstruction.adjunction.{w} (F := 𝟭 D) (J := K) (K := K) α).isRightAdjoint
  have hInv : (moduleInverseImage φ.geometric R).Additive := preservesFiniteColimits_le_additiveFunctor _ _ _ (moduleInverseImage_exact φ.geometric R).2
  have hPull : (SheafOfModules.pullback.{w} (F := 𝟭 D) (J := K) (K := K) α).Additive := preservesFiniteColimits_le_additiveFunctor _ _ _ inferInstance
  have hInv2 := hInv
  have hPull2 := hPull
  change ((moduleInverseImage φ.geometric R) ⋙ SheafOfModules.pullback.{w} (F := 𝟭 D) (J := K) (K := K) α).Additive
  infer_instance

set_option maxHeartbeats 400000 in
/-- The degreewise comparison for cochain pullback from R to S commutes with the
differentials of the total tensor product. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child4_mu_comm"]
theorem flatKFlatCochainPullbackMuComm
    (R : Sheaf J CommRingCat.{w}) (S : Sheaf K CommRingCat.{w})
    (φ : RingedToposMorphism R S)
    (X Y : (ObjectProperty.inverseImage
      (fun X : HomotopyCategory (SheafOfModules.{w} (ringCatSheaf R)) (ComplexShape.up ℤ) =>
        CochainComplex.IsKFlat X.as ∧ ∀ n, Flat R (X.as.X n))
      (HomotopyCategory.quotient (SheafOfModules.{w} (ringCatSheaf R))
        (ComplexShape.up ℤ))).FullSubcategory)
    (i j : ℤ) (hij : (ComplexShape.up ℤ).Rel i j) :
    let PcR := ObjectProperty.inverseImage
      (fun X : HomotopyCategory (SheafOfModules.{w} (ringCatSheaf R)) (ComplexShape.up ℤ) =>
        CochainComplex.IsKFlat X.as ∧ ∀ n, Flat R (X.as.X n))
      (HomotopyCategory.quotient (SheafOfModules.{w} (ringCatSheaf R)) (ComplexShape.up ℤ))
    let PcS := ObjectProperty.inverseImage
      (fun X : HomotopyCategory (SheafOfModules.{w} (ringCatSheaf S)) (ComplexShape.up ℤ) =>
        CochainComplex.IsKFlat X.as ∧ ∀ n, Flat S (X.as.X n))
      (HomotopyCategory.quotient (SheafOfModules.{w} (ringCatSheaf S)) (ComplexShape.up ℤ))
    letI : PcR.IsMonoidal := flat_kflat_monoidal_closure R
    letI : PcS.IsMonoidal := flat_kflat_monoidal_closure S
    flatKFlatCochainPullbackMuApp R S φ X Y i ≫
      (((flatKFlatCochainPullback R S φ).obj (X ⊗ Y)).obj).d i j =
    (((flatKFlatCochainPullback R S φ).obj X ⊗
      (flatKFlatCochainPullback R S φ).obj Y).obj).d i j ≫
      flatKFlatCochainPullbackMuApp R S φ X Y j := by
  dsimp only
  letI : (modulePullback R S φ).Monoidal := modulePullbackMonoidal R S φ
  letI : (ObjectProperty.inverseImage (fun X : HomotopyCategory (SheafOfModules.{w} (ringCatSheaf R)) (ComplexShape.up ℤ) => CochainComplex.IsKFlat X.as ∧ ∀ n, Flat R (X.as.X n)) (HomotopyCategory.quotient (SheafOfModules.{w} (ringCatSheaf R)) (ComplexShape.up ℤ))).IsMonoidal := flat_kflat_monoidal_closure R
  letI : (ObjectProperty.inverseImage (fun X : HomotopyCategory (SheafOfModules.{w} (ringCatSheaf S)) (ComplexShape.up ℤ) => CochainComplex.IsKFlat X.as ∧ ∀ n, Flat S (X.as.X n)) (HomotopyCategory.quotient (SheafOfModules.{w} (ringCatSheaf S)) (ComplexShape.up ℤ))).IsMonoidal := flat_kflat_monoidal_closure S
  have hAdd : (modulePullback R S φ).Additive := flatKFlatCochainPullbackMuCommAdditiveAux R S φ
  letI := hAdd
  have hdC : ∀ a b, ((flatKFlatCochainPullback R S φ).obj (X ⊗ Y)).obj.d a b = (modulePullback R S φ).map (((X ⊗ Y).obj).d a b) := fun a b => rfl
  have hdT : ∀ a b, (((flatKFlatCochainPullback R S φ).obj X ⊗ (flatKFlatCochainPullback R S φ).obj Y).obj).d a b = (HomologicalComplex.mapBifunctor ((flatKFlatCochainPullback R S φ).obj X).obj ((flatKFlatCochainPullback R S φ).obj Y).obj (curriedTensor (SheafOfModules.{w} (ringCatSheaf S))) (ComplexShape.up ℤ)).d a b := fun a b => rfl
  have hdS : ∀ a b, (((X ⊗ Y).obj).d a b) = (HomologicalComplex.mapBifunctor X.obj Y.obj (curriedTensor (SheafOfModules.{w} (ringCatSheaf R))) (ComplexShape.up ℤ)).d a b := fun a b => rfl
  have hdX : ∀ a b, ((flatKFlatCochainPullback R S φ).obj X).obj.d a b = (modulePullback R S φ).map (X.obj.d a b) := fun a b => rfl
  have hdY : ∀ a b, ((flatKFlatCochainPullback R S φ).obj Y).obj.d a b = (modulePullback R S φ).map (Y.obj.d a b) := fun a b => rfl
  apply HomologicalComplex.mapBifunctor.hom_ext
  intro p q h
  have hpi : p + q = i := h
  have hijp : i + 1 = j := hij
  have h1 : p + 1 + q = j := by omega
  have h2 : p + (q + 1) = j := by omega
  have hrp : (ComplexShape.up ℤ).Rel p (p + 1) := rfl
  have hrq : (ComplexShape.up ℤ).Rel q (q + 1) := rfl
  simp only [flatKFlatCochainPullbackMuApp_eq]
  rw [hdC i j, hdT i j, hdS i j]
  simp only [HomologicalComplex.mapBifunctor.d_eq]
  erw [HomologicalComplex.ι_mapBifunctorDesc_assoc]
  erw [Preadditive.add_comp, Preadditive.comp_add]
  erw [HomologicalComplex.mapBifunctor.ι_D₁_assoc, HomologicalComplex.mapBifunctor.ι_D₂_assoc]
  erw [Functor.map_add, Preadditive.comp_add, Category.assoc, Category.assoc,
    ← Functor.map_comp, ← Functor.map_comp]
  erw [HomologicalComplex.mapBifunctor.ι_D₁, HomologicalComplex.mapBifunctor.ι_D₂,
    HomologicalComplex.mapBifunctor.d₁_eq X.obj Y.obj (curriedTensor (SheafOfModules.{w} (ringCatSheaf R))) (ComplexShape.up ℤ) hrp q j h1,
    HomologicalComplex.mapBifunctor.d₁_eq ((flatKFlatCochainPullback R S φ).obj X).obj ((flatKFlatCochainPullback R S φ).obj Y).obj (curriedTensor (SheafOfModules.{w} (ringCatSheaf S))) (ComplexShape.up ℤ) hrp q j h1,
    HomologicalComplex.mapBifunctor.d₂_eq X.obj Y.obj (curriedTensor (SheafOfModules.{w} (ringCatSheaf R))) (ComplexShape.up ℤ) p hrq j h2,
    HomologicalComplex.mapBifunctor.d₂_eq ((flatKFlatCochainPullback R S φ).obj X).obj ((flatKFlatCochainPullback R S φ).obj Y).obj (curriedTensor (SheafOfModules.{w} (ringCatSheaf S))) (ComplexShape.up ℤ) p hrq j h2]
  have hε1 : (ComplexShape.up ℤ).ε₁ (ComplexShape.up ℤ) (ComplexShape.up ℤ) (p, q) = 1 := rfl
  have hε2 : (ComplexShape.up ℤ).ε₂ (ComplexShape.up ℤ) (ComplexShape.up ℤ) (p, q) = (ComplexShape.up ℤ).ε p := rfl
  erw [hε1, one_smul, one_smul, hε2, Category.assoc, HomologicalComplex.ι_mapBifunctorDesc,
    Functor.map_comp, Units.smul_def, Units.smul_def, Functor.map_zsmul, Functor.map_comp,
    Preadditive.zsmul_comp, Category.assoc, HomologicalComplex.ι_mapBifunctorDesc,
    Preadditive.comp_zsmul]
  simp only [hdX, hdY, curriedTensor_map_app, curriedTensor_obj_map]
  erw [curriedTensor_map_app, curriedTensor_obj_map,
    flatKFlatCochainPullbackMuAppD1Aux R S φ X Y p q j h1,
    flatKFlatCochainPullbackMuAppD2Aux R S φ X Y p q j h2]
  rfl

end CategoryTheory.Sheaf
