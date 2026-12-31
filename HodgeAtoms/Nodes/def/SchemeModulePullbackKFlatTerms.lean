module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.unbounded_flat_k_flat_resolutions
public import TauCeti.AlgebraicGeometry.Modules.Tensor.Product
import Oka.Algebra.Category.ModuleCat.Sheaf.Stalk
import Oka.Algebra.Category.ModuleCat.Sheaf.PullbackStalk
import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Stalk
import TauCeti.Algebra.Category.ModuleCat.RestrictScalars
import TauCeti.Algebra.Homology.HomologicalComplex.Basic
import TauCeti.Algebra.Homology.ModuleCat.ChangeOfRings
import TauCeti.Algebra.Category.ModuleCat.Monoidal.ChangeOfRings
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory HomologicalComplex
open scoped MonoidalCategory ChangeOfRings

namespace AlgebraicGeometry.Scheme.Modules

universe u

private instance stalkFunctor_additive {X : TopCat.{u}} {R : X.Presheaf CommRingCat.{u}}
    {hR : TopCat.Presheaf.IsSheaf (R ⋙ forget₂ CommRingCat.{u} RingCat.{u})} (x : X) :
    (SheafOfModules.stalkFunctor (hR := hR) x).Additive := by
  refine ⟨fun {M N} g₁ g₂ => ?_⟩
  ext m
  obtain ⟨U, hx, m, rfl⟩ := TopCat.Presheaf.exists_germ_eq M.val.presheaf m
  change (PresheafOfModules.stalkFunctor x).map (g₁.val + g₂.val) _ =
    (PresheafOfModules.stalkFunctor x).map g₁.val _ +
    (PresheafOfModules.stalkFunctor x).map g₂.val _
  erw [PresheafOfModules.stalkFunctor_map_germ, PresheafOfModules.stalkFunctor_map_germ,
    PresheafOfModules.stalkFunctor_map_germ]
  exact map_add (TopCat.Presheaf.germ N.val.presheaf U x hx).hom _ _

set_option backward.isDefEq.respectTransparency false in
private lemma acyclic_iff_stalk {X : TopCat.{u}} {R : X.Presheaf CommRingCat.{u}}
    {hR : TopCat.Presheaf.IsSheaf (R ⋙ forget₂ CommRingCat.{u} RingCat.{u})}
    (K : CochainComplex (SheafOfModules.{u} (SheafOfModules.ofCommRingCat R hR)) ℤ) :
    K.Acyclic ↔ ∀ z : X,
      (((SheafOfModules.stalkFunctor (R := R) (hR := hR) z).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj K).Acyclic := by
  constructor
  · intro hK z i
    rw [Functor.mapHomologicalComplex_obj_exactAt_iff]
    have hEx : ((K.sc i).map (SheafOfModules.stalkFunctorAddCommGrp z)).Exact :=
      SheafOfModules.stalk_exact_of_exact (K.sc i) (hK i) z
    exact Functor.reflects_exact_of_faithful
      (forget₂ (ModuleCat.{u} (R.stalk z)) AddCommGrpCat.{u}) _ hEx
  · intro hK i
    apply SheafOfModules.exact_of_stalk_exact (S := K.sc i)
    intro z
    have hz : ((K.sc i).map
        (SheafOfModules.stalkFunctor (R := R) (hR := hR) z)).Exact :=
      (Functor.mapHomologicalComplex_obj_exactAt_iff
        (SheafOfModules.stalkFunctor (R := R) (hR := hR) z) K i).1
        (hK z i)
    exact hz.map (forget₂ (ModuleCat.{u} (R.stalk z)) AddCommGrpCat.{u})

private def mapHomologicalComplex_tensorObj_iso
    {C₁ C₂ C₃ C₄ : Type (u + 1)} [Category.{u} C₁] [Category.{u} C₂]
    [Category.{u} C₃] [Category.{u} C₄]
    [Preadditive C₁] [Preadditive C₂] [Preadditive C₃] [Preadditive C₄]
    [MonoidalCategory C₃] [MonoidalPreadditive C₃]
    [MonoidalCategory C₄] [MonoidalPreadditive C₄]
    (F₁ : C₁ ⥤ C₃) (F₂ : C₂ ⥤ C₃) [F₁.Additive] [F₂.Additive]
    (H₁ : C₁ ⥤ C₄) (H₂ : C₂ ⥤ C₄) [H₁.Additive] [H₂.Additive]
    (G : C₃ ⥤ C₄) [G.Additive]
    [∀ j : ℤ, PreservesColimitsOfShape
      (Discrete ((ComplexShape.up ℤ).π (ComplexShape.up ℤ) (ComplexShape.up ℤ) ⁻¹' {j})) G]
    (e : ∀ (X₁ : C₁) (X₂ : C₂), G.obj (F₁.obj X₁ ⊗ F₂.obj X₂) ≅ H₁.obj X₁ ⊗ H₂.obj X₂)
    (he₁ : ∀ {X₁ X₁' : C₁} (g : X₁ ⟶ X₁') (X₂ : C₂),
      (e X₁ X₂).inv ≫ G.map (F₁.map g ▷ F₂.obj X₂) =
        (H₁.map g ▷ H₂.obj X₂) ≫ (e X₁' X₂).inv)
    (he₂ : ∀ (X₁ : C₁) {X₂ X₂' : C₂} (g : X₂ ⟶ X₂'),
      (e X₁ X₂).inv ≫ G.map (F₁.obj X₁ ◁ F₂.map g) =
        (H₁.obj X₁ ◁ H₂.map g) ≫ (e X₁ X₂').inv)
    (K₁ : CochainComplex C₁ ℤ) (K₂ : CochainComplex C₂ ℤ)
    [HasTensor ((F₁.mapHomologicalComplex (ComplexShape.up ℤ)).obj K₁)
      ((F₂.mapHomologicalComplex (ComplexShape.up ℤ)).obj K₂)]
    [HasTensor ((H₁.mapHomologicalComplex (ComplexShape.up ℤ)).obj K₁)
      ((H₂.mapHomologicalComplex (ComplexShape.up ℤ)).obj K₂)] :
    ((G.mapHomologicalComplex (ComplexShape.up ℤ)).obj
      (HomologicalComplex.tensorObj ((F₁.mapHomologicalComplex (ComplexShape.up ℤ)).obj K₁)
        ((F₂.mapHomologicalComplex (ComplexShape.up ℤ)).obj K₂))) ≅
    HomologicalComplex.tensorObj ((H₁.mapHomologicalComplex (ComplexShape.up ℤ)).obj K₁)
      ((H₂.mapHomologicalComplex (ComplexShape.up ℤ)).obj K₂) := by
  let FK₁ := (F₁.mapHomologicalComplex (ComplexShape.up ℤ)).obj K₁
  let FK₂ := (F₂.mapHomologicalComplex (ComplexShape.up ℤ)).obj K₂
  let HK₁ := (H₁.mapHomologicalComplex (ComplexShape.up ℤ)).obj K₁
  let HK₂ := (H₂.mapHomologicalComplex (ComplexShape.up ℤ)).obj K₂
  let XC : GradedObject (ℤ × ℤ) C₃ :=
    ((((curriedTensor C₃).mapBifunctorHomologicalComplex (.up ℤ) (.up ℤ)).obj FK₁).obj
      FK₂).toGradedObject
  let isoDeg (j : ℤ) :
      G.obj ((HomologicalComplex.tensorObj FK₁ FK₂).X j) ≅
        (HomologicalComplex.tensorObj HK₁ HK₂).X j := by
    let hc : IsColimit (G.mapCocone (XC.cofanMapObj
        ((ComplexShape.up ℤ).π (ComplexShape.up ℤ) (ComplexShape.up ℤ)) j)) :=
      isColimitOfPreserves G (XC.isColimitCofanMapObj
        ((ComplexShape.up ℤ).π (ComplexShape.up ℤ) (ComplexShape.up ℤ)) j)
    let coc : Cocone (Discrete.functor (XC.mapObjFun
        ((ComplexShape.up ℤ).π (ComplexShape.up ℤ) (ComplexShape.up ℤ)) j) ⋙ G) :=
      { pt := (HomologicalComplex.tensorObj HK₁ HK₂).X j
        ι := Discrete.natTrans fun x =>
          (e (K₁.X x.as.1.1) (K₂.X x.as.1.2)).hom ≫
            ιMapBifunctor HK₁ HK₂ (curriedTensor C₄) (.up ℤ) x.as.1.1 x.as.1.2 j x.as.2 }
    let fwd : G.obj ((HomologicalComplex.tensorObj FK₁ FK₂).X j) ⟶
        (HomologicalComplex.tensorObj HK₁ HK₂).X j :=
      hc.desc coc
    let bwd : (HomologicalComplex.tensorObj HK₁ HK₂).X j ⟶
        G.obj ((HomologicalComplex.tensorObj FK₁ FK₂).X j) :=
      mapBifunctorDesc fun i₁ i₂ hi =>
        (e (K₁.X i₁) (K₂.X i₂)).inv ≫
          G.map (ιMapBifunctor FK₁ FK₂ (curriedTensor C₃) (.up ℤ) i₁ i₂ j hi)
    refine ⟨fwd, bwd, ?_, ?_⟩
    · refine hc.hom_ext fun x => ?_
      have hfac := hc.fac coc x
      refine (Category.assoc _ _ _).symm.trans ?_
      erw [hfac]
      dsimp only [coc, Discrete.natTrans_app, bwd]
      rw [Category.assoc]
      erw [ι_mapBifunctorDesc]
      rw [Iso.hom_inv_id_assoc]
      erw [Category.comp_id]
      rfl
    · apply mapBifunctor.hom_ext
      intro i₁ i₂ hi
      have hfac := hc.fac coc ⟨⟨(i₁, i₂), hi⟩⟩
      refine (Category.assoc _ _ _).symm.trans ?_
      dsimp only [fwd, bwd]
      rw [ι_mapBifunctorDesc]
      refine (Category.assoc _ _ _).trans ?_
      erw [hfac]
      dsimp only [coc, Discrete.natTrans_app]
      rw [Iso.inv_hom_id_assoc, Category.comp_id]
  refine (Hom.isoOfComponents (fun j => (isoDeg j).symm) ?_).symm
  intro j j' hjj'
  apply mapBifunctor.hom_ext
  intro i₁ i₂ hi
  have hinv (k : ℤ) (a b : ℤ)
      (hab : (ComplexShape.up ℤ).π (ComplexShape.up ℤ) (ComplexShape.up ℤ) (a, b) = k) :
      ιMapBifunctor HK₁ HK₂ (curriedTensor C₄) (.up ℤ) a b k hab ≫ (isoDeg k).inv =
        (e (K₁.X a) (K₂.X b)).inv ≫
          G.map (ιMapBifunctor FK₁ FK₂ (curriedTensor C₃) (.up ℤ) a b k hab) := by
    dsimp only [isoDeg]
    exact ι_mapBifunctorDesc _ a b hab
  have hrel₁ : (ComplexShape.up ℤ).Rel i₁ (i₁ + 1) := by simp
  have hrel₂ : (ComplexShape.up ℤ).Rel i₂ (i₂ + 1) := by simp
  have hjj'eq : j + 1 = j' := hjj'
  have hπ₁ : (ComplexShape.up ℤ).π (ComplexShape.up ℤ) (ComplexShape.up ℤ) (i₁ + 1, i₂) = j' := by
    change (i₁ + 1) + i₂ = j'
    have : i₁ + i₂ = j := hi
    omega
  have hπ₂ : (ComplexShape.up ℤ).π (ComplexShape.up ℤ) (ComplexShape.up ℤ) (i₁, i₂ + 1) = j' := by
    change i₁ + (i₂ + 1) = j'
    have : i₁ + i₂ = j := hi
    omega
  dsimp only [Functor.mapHomologicalComplex_obj_d, Iso.symm_hom]
  rw [mapBifunctor.d_eq, mapBifunctor.d_eq, G.map_add, Preadditive.comp_add,
    Preadditive.comp_add, Preadditive.add_comp, Preadditive.comp_add]
  rw [← Category.assoc, hinv j i₁ i₂ hi, Category.assoc, ← G.map_comp,
    mapBifunctor.ι_D₁, mapBifunctor.d₁_eq _ _ _ _ hrel₁ _ _ hπ₁]
  rw [← Category.assoc, hinv j i₁ i₂ hi, Category.assoc, ← G.map_comp,
    mapBifunctor.ι_D₂, mapBifunctor.d₂_eq _ _ _ _ _ hrel₂ _ hπ₂]
  rw [← Category.assoc, mapBifunctor.ι_D₁, mapBifunctor.d₁_eq _ _ _ _ hrel₁ _ _ hπ₁,
    ← Category.assoc, mapBifunctor.ι_D₂, mapBifunctor.d₂_eq _ _ _ _ _ hrel₂ _ hπ₂]
  congr 1
  · rw [Units.smul_def, Units.smul_def, G.map_zsmul, Preadditive.comp_zsmul,
      Preadditive.zsmul_comp, Category.assoc, hinv j' (i₁ + 1) i₂ hπ₁,
      G.map_comp, ← Category.assoc, ← Category.assoc]
    congr 2
    exact he₁ (K₁.d i₁ (i₁ + 1)) (K₂.X i₂)
  · rw [Units.smul_def, Units.smul_def, G.map_zsmul, Preadditive.comp_zsmul,
      Preadditive.zsmul_comp, Category.assoc, hinv j' i₁ (i₂ + 1) hπ₂,
      G.map_comp, ← Category.assoc, ← Category.assoc]
    congr 2
    exact he₂ (K₁.X i₁) (K₂.d i₂ (i₂ + 1))

private lemma isKFlat_complexBaseChange {R S : Type u} [CommRing R] [CommRing S]
    (φ : R →+* S) (K : CochainComplex (ModuleCat.{u} R) ℤ) (hK : K.IsKFlat) :
    ((TauCeti.complexBaseChange φ).obj K).IsKFlat := by
  have : (ModuleCat.extendScalars.{u, u, u} φ).Additive := by
    refine ⟨fun {M N} g₁ g₂ => ?_⟩
    apply ModuleCat.hom_ext
    ext x
    let _ : Module R S := Module.compHom S φ
    have hx : ∀ y : TensorProduct R S M,
        ((ModuleCat.extendScalars.{u, u, u} φ).map (g₁ + g₂)) y =
          ((ModuleCat.extendScalars.{u, u, u} φ).map g₁ +
            (ModuleCat.extendScalars.{u, u, u} φ).map g₂) y := by
      intro y
      induction y using TensorProduct.inductionOn with
      | tmul s m =>
        change (s ⊗ₜ[R, φ] (g₁ m + g₂ m)) = (s ⊗ₜ[R, φ] g₁ m) + (s ⊗ₜ[R, φ] g₂ m)
        exact TensorProduct.tmul_add s (g₁ m) (g₂ m)
      | add a b ha hb =>
        exact (map_add _ a b).trans ((congrArg₂ (· + ·) ha hb).trans (map_add _ a b).symm)
    exact hx x
  constructor
  intro M hM
  have hM_res :
      (((ModuleCat.restrictScalars.{u} φ).mapHomologicalComplex (.up ℤ)).obj M).Acyclic := by
    intro i
    rw [Functor.mapHomologicalComplex_obj_exactAt_iff]
    exact ExactAt.map (hM i) (ModuleCat.restrictScalars.{u} φ)
  let e (X₁ : ModuleCat.{u} R) (X₂ : ModuleCat.{u} S) :
      (ModuleCat.restrictScalars.{u} φ).obj ((ModuleCat.extendScalars.{u, u, u} φ).obj X₁ ⊗ X₂) ≅
        X₁ ⊗ (ModuleCat.restrictScalars.{u} φ).obj X₂ :=
    (ModuleCat.restrictScalars.{u} φ).mapIso (β_ _ _) ≪≫
      (ModuleCat.extendScalarsCompTensorLeftIso φ X₂).app X₁ ≪≫
      (β_ _ _)
  have he₁ : ∀ {X₁ X₁' : ModuleCat.{u} R} (g : X₁ ⟶ X₁') (X₂ : ModuleCat.{u} S),
      (e X₁ X₂).inv ≫ (ModuleCat.restrictScalars.{u} φ).map
        ((ModuleCat.extendScalars.{u, u, u} φ).map g ▷ X₂) =
        (g ▷ (ModuleCat.restrictScalars.{u} φ).obj X₂) ≫ (e X₁' X₂).inv := by
    intro X₁ X₁' g X₂
    dsimp only [e, Iso.trans_inv, Functor.mapIso_inv]
    rw [Category.assoc, Category.assoc, ← Functor.map_comp,
      ← BraidedCategory.braiding_inv_naturality_right, Functor.map_comp]
    have hnat : ((ModuleCat.extendScalarsCompTensorLeftIso φ X₂).app X₁).inv ≫
        (ModuleCat.restrictScalars.{u} φ).map (X₂ ◁ (ModuleCat.extendScalars.{u, u, u} φ).map g) =
        ((ModuleCat.restrictScalars.{u} φ).obj X₂ ◁ g) ≫
          ((ModuleCat.extendScalarsCompTensorLeftIso φ X₂).app X₁').inv :=
      ((ModuleCat.extendScalarsCompTensorLeftIso φ X₂).inv.naturality g).symm
    rw [← Category.assoc (((ModuleCat.extendScalarsCompTensorLeftIso φ X₂).app X₁).inv),
      hnat, Category.assoc, ← Category.assoc, ← BraidedCategory.braiding_inv_naturality_left,
      Category.assoc, Category.assoc]
  have he₂ : ∀ (X₁ : ModuleCat.{u} R) {X₂ X₂' : ModuleCat.{u} S} (g : X₂ ⟶ X₂'),
      (e X₁ X₂).inv ≫ (ModuleCat.restrictScalars.{u} φ).map
        ((ModuleCat.extendScalars.{u, u, u} φ).obj X₁ ◁ g) =
        (X₁ ◁ (ModuleCat.restrictScalars.{u} φ).map g) ≫ (e X₁ X₂').inv := by
    intro X₁ X₂ X₂' g
    apply ModuleCat.MonoidalCategory.tensor_ext
    intro x₁ x₂
    have heinv : ∀ (Y : ModuleCat.{u} S) (y : (ModuleCat.restrictScalars.{u} φ).obj Y),
        (e X₁ Y).inv (TensorProduct.tmul R (M := X₁) (N := (ModuleCat.restrictScalars.{u} φ).obj Y) x₁ y) =
          TensorProduct.tmul S (M := (ModuleCat.extendScalars.{u, u, u} φ).obj X₁) (N := Y)
            ((1 : S) ⊗ₜ[R, φ] x₁) y := by
      intro Y y
      change ((ModuleCat.restrictScalars.{u} φ).map
          (β_ ((ModuleCat.extendScalars.{u, u, u} φ).obj X₁) Y).inv)
        (((ModuleCat.extendScalarsCompTensorLeftIso φ Y).inv.app X₁)
          ((β_ ((ModuleCat.restrictScalars.{u} φ).obj Y) X₁).inv (TensorProduct.tmul R x₁ y))) = _
      rw [ModuleCat.MonoidalCategory.braiding_inv_apply,
        ModuleCat.extendScalarsCompTensorLeftIso_inv_app_tmul]
      exact (ModuleCat.restrictScalars.map_apply φ _ _).trans
        (ModuleCat.MonoidalCategory.braiding_inv_apply _ _)
    rw [ModuleCat.comp_apply, ModuleCat.comp_apply, heinv X₂ x₂,
      ModuleCat.MonoidalCategory.whiskerLeft_apply]
    have hL : ((ModuleCat.restrictScalars.{u} φ).map
        ((ModuleCat.extendScalars.{u, u, u} φ).obj X₁ ◁ g))
        (TensorProduct.tmul S (M := (ModuleCat.extendScalars.{u, u, u} φ).obj X₁) (N := X₂)
          ((1 : S) ⊗ₜ[R, φ] x₁) x₂) =
        TensorProduct.tmul S (M := (ModuleCat.extendScalars.{u, u, u} φ).obj X₁) (N := X₂')
          ((1 : S) ⊗ₜ[R, φ] x₁) (g x₂) :=
      rfl
    exact hL.trans (heinv X₂' ((ModuleCat.restrictScalars.{u} φ).map g x₂)).symm
  have hT := mapHomologicalComplex_tensorObj_iso
    (ModuleCat.extendScalars.{u, u, u} φ) (𝟭 _) (𝟭 _)
    (ModuleCat.restrictScalars.{u} φ) (ModuleCat.restrictScalars.{u} φ) e he₁ he₂ K M
  have hIso :
      (((ModuleCat.restrictScalars.{u} φ).mapHomologicalComplex (.up ℤ)).obj
        (HomologicalComplex.tensorObj ((TauCeti.complexBaseChange φ).obj K) M)) ≅
      HomologicalComplex.tensorObj K
        (((ModuleCat.restrictScalars.{u} φ).mapHomologicalComplex (.up ℤ)).obj M) :=
    ((ModuleCat.restrictScalars.{u} φ).mapHomologicalComplex (.up ℤ)).mapIso
      (((curriedTensor (ModuleCat.{u} S)).map₂CochainComplex.obj _).mapIso
        ((Functor.mapHomologicalComplexIdIso _ _).symm.app M)) ≪≫
      hT ≪≫
      ((curriedTensor (ModuleCat.{u} R)).map₂CochainComplex.flip.obj _).mapIso
        ((Functor.mapHomologicalComplexIdIso _ _).app K)
  intro i
  have hEx : (((ModuleCat.restrictScalars.{u} φ).mapHomologicalComplex (.up ℤ)).obj
      (HomologicalComplex.tensorObj ((TauCeti.complexBaseChange φ).obj K) M)).ExactAt i :=
    ExactAt.of_iso (hK.acyclic_tensor _ hM_res i) hIso.symm
  rw [Functor.mapHomologicalComplex_obj_exactAt_iff] at hEx
  exact Functor.reflects_exact_of_faithful (ModuleCat.restrictScalars.{u} φ) _ hEx

set_option backward.isDefEq.respectTransparency false in
private def stalkComplex_tensorObj_iso (Z : Scheme.{u}) (z : Z)
    (K L : CochainComplex Z.Modules ℤ) :
    letI : MonoidalPreadditive Z.Modules := TauCeti.SheafOfModules.monoidalPreadditive Z.sheaf
    (((SheafOfModules.stalkFunctor (R := Z.presheaf) (hR := Z.ringCatSheaf.property) z).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj (HomologicalComplex.tensorObj (C := Z.Modules) K L)) ≅
      HomologicalComplex.tensorObj
        (((SheafOfModules.stalkFunctor (R := Z.presheaf) (hR := Z.ringCatSheaf.property) z).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj K)
        (((SheafOfModules.stalkFunctor (R := Z.presheaf) (hR := Z.ringCatSheaf.property) z).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj L) := by
  let st : Z.Modules ⥤ ModuleCat.{u} (Z.presheaf.stalk z) :=
    SheafOfModules.stalkFunctor (R := Z.presheaf) (hR := Z.ringCatSheaf.property) z
  have : st.Additive := stalkFunctor_additive (R := Z.presheaf) (hR := Z.ringCatSheaf.property) z
  have : MonoidalPreadditive Z.Modules := TauCeti.SheafOfModules.monoidalPreadditive Z.sheaf
  have : PreservesColimitsOfSize.{0, 0} st :=
    (SheafOfModules.stalkSkyscraperAdj (R := Z.presheaf)
      (hR := Z.ringCatSheaf.property) z).leftAdjoint_preservesColimits
  let e (M N : Z.Modules) : st.obj (M ⊗ N) ≅ st.obj M ⊗ st.obj N :=
    st.mapIso
        (SheafOfModules.tensorUnderlyingIso (R := Z.sheaf) M N ≪≫
          (TauCeti.SheafOfModules.tensorProductIso Z.sheaf M N).symm) ≪≫
      (TauCeti.SheafOfModules.tensorStalkEquiv Z.sheaf M N z).toModuleIso
  have hmap : ∀ {M N : Z.Modules} (g : M ⟶ N),
      st.map g = ModuleCat.ofHom (PresheafOfModules.stalkMapCommRing (S := Z.sheaf.obj) z g.val) := by
    intro M N g
    ext m
    obtain ⟨U, hz, m, rfl⟩ := TopCat.Presheaf.exists_germ_eq M.val.presheaf m
    erw [PresheafOfModules.stalkFunctor_map_germ, PresheafOfModules.stalkMapCommRing_germ]
    rfl
  have hnat : ∀ {M M' N N' : Z.Modules} (g₁ : M ⟶ M') (g₂ : N ⟶ N'),
      st.map (g₁ ⊗ₘ g₂) ≫ (e M' N').hom = (e M N).hom ≫ (st.map g₁ ⊗ₘ st.map g₂) := by
    intro M M' N N' g₁ g₂
    dsimp only [e, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom]
    rw [← Category.assoc, ← Functor.map_comp, ← Category.assoc,
      SheafOfModules.tensorUnderlyingIso_naturality (R := Z.sheaf) g₁ g₂]
    have hmid :
        (SheafOfModules.tensorUnderlyingIso (R := Z.sheaf) M N).hom ≫
          (PresheafOfModules.sheafification (𝟙 (TauCeti.SheafOfModules.ringCatSheaf Z.sheaf).obj)).map
            (g₁.val ⊗ₘ g₂.val) ≫
          (TauCeti.SheafOfModules.tensorProductIso Z.sheaf M' N').inv =
        ((SheafOfModules.tensorUnderlyingIso (R := Z.sheaf) M N).hom ≫
          (TauCeti.SheafOfModules.tensorProductIso Z.sheaf M N).inv) ≫
          ((TauCeti.SheafOfModules.tensorProductIso Z.sheaf M N).hom ≫
            (PresheafOfModules.sheafification (𝟙 (TauCeti.SheafOfModules.ringCatSheaf Z.sheaf).obj)).map
              (g₁.val ⊗ₘ g₂.val) ≫
            (TauCeti.SheafOfModules.tensorProductIso Z.sheaf M' N').inv) := by
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [Category.assoc, hmid, Functor.map_comp, Category.assoc, Category.assoc]
    refine congrArg
      (st.map
        ((SheafOfModules.tensorUnderlyingIso (R := Z.sheaf) M N).hom ≫
          (TauCeti.SheafOfModules.tensorProductIso Z.sheaf M N).inv) ≫ ·) ?_
    rw [hmap, hmap, hmap]
    apply ModuleCat.hom_ext
    exact TauCeti.SheafOfModules.tensorStalkEquiv_naturality Z.sheaf M N z g₁ g₂
  have he₁ : ∀ {X₁ X₁' : Z.Modules} (g : X₁ ⟶ X₁') (X₂ : Z.Modules),
      (e X₁ X₂).inv ≫ st.map (g ▷ X₂) = (st.map g ▷ st.obj X₂) ≫ (e X₁' X₂).inv := by
    intro X₁ X₁' g X₂
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
    simpa [MonoidalCategory.tensorHom_id] using hnat g (𝟙 X₂)
  have he₂ : ∀ (X₁ : Z.Modules) {X₂ X₂' : Z.Modules} (g : X₂ ⟶ X₂'),
      (e X₁ X₂).inv ≫ st.map (X₁ ◁ g) = (st.obj X₁ ◁ st.map g) ≫ (e X₁ X₂').inv := by
    intro X₁ X₂ X₂' g
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
    simpa [MonoidalCategory.id_tensorHom] using hnat (𝟙 X₁) g
  have hT := mapHomologicalComplex_tensorObj_iso (𝟭 Z.Modules) (𝟭 Z.Modules) st st st e he₁ he₂ K L
  let eK : K ≅ ((𝟭 Z.Modules).mapHomologicalComplex (ComplexShape.up ℤ)).obj K :=
    (Functor.mapHomologicalComplexIdIso Z.Modules (.up ℤ)).symm.app K
  let eL : L ≅ ((𝟭 Z.Modules).mapHomologicalComplex (ComplexShape.up ℤ)).obj L :=
    (Functor.mapHomologicalComplexIdIso Z.Modules (.up ℤ)).symm.app L
  have hKL : HomologicalComplex.tensorObj K L ≅
      HomologicalComplex.tensorObj
        (((𝟭 Z.Modules).mapHomologicalComplex (ComplexShape.up ℤ)).obj K)
        (((𝟭 Z.Modules).mapHomologicalComplex (ComplexShape.up ℤ)).obj L) :=
    (((curriedTensor Z.Modules).map₂CochainComplex.mapIso eK).app L) ≪≫
      (((curriedTensor Z.Modules).map₂CochainComplex.obj
        (((𝟭 Z.Modules).mapHomologicalComplex (ComplexShape.up ℤ)).obj K)).mapIso eL)
  exact (st.mapHomologicalComplex (ComplexShape.up ℤ)).mapIso hKL ≪≫ hT

private instance skyscraperFunctor_additive {X : TopCat.{u}} {R : X.Presheaf CommRingCat.{u}}
    {hR : TopCat.Presheaf.IsSheaf (R ⋙ forget₂ CommRingCat.{u} RingCat.{u})} (x : X) :
    (SheafOfModules.skyscraperFunctor (hR := hR) x).Additive := by
  refine ⟨fun {M N} g₁ g₂ => ?_⟩
  apply SheafOfModules.hom_ext
  ext U s
  funext h
  rfl

private def skyscraperStalkAtIso {X : TopCat.{u}} {R : X.Presheaf CommRingCat.{u}}
    {hR : TopCat.Presheaf.IsSheaf (R ⋙ forget₂ CommRingCat.{u} RingCat.{u})} (x : X) :
    SheafOfModules.skyscraperFunctor (hR := hR) x ⋙
      SheafOfModules.stalkFunctor (hR := hR) x ≅ 𝟭 _ := by
  refine NatIso.ofComponents (fun M => ?_) (fun {M N} g => ?_)
  · let P := PresheafOfModules.skyscraper (R := R) x M
    let fwd : (SheafOfModules.stalkFunctor (hR := hR) x).obj
        ((SheafOfModules.skyscraperFunctor (hR := hR) x).obj M) ⟶ M :=
      PresheafOfModules.fromStalk (𝟙 P)
    let bwd : M ⟶ (SheafOfModules.stalkFunctor (hR := hR) x).obj
        ((SheafOfModules.skyscraperFunctor (hR := hR) x).obj M) :=
      ModuleCat.ofHom
        { toFun := fun m =>
            TopCat.Presheaf.germ P.presheaf ⊤ x trivial (fun _ => m)
          map_add' := fun a b =>
            map_add (TopCat.Presheaf.germ P.presheaf ⊤ x trivial).hom (fun _ => a) (fun _ => b)
          map_smul' := fun r m => by
            obtain ⟨U, hxU, r, rfl⟩ := TopCat.Presheaf.exists_germ_eq R r
            rw [RingHom.id_apply]
            have hres := TopCat.Presheaf.germ_res_apply P.presheaf (homOfLE le_top : U ⟶ ⊤) x hxU
            rw [← hres (fun _ => m), ← hres (fun _ => R.germ U x hxU r • m)]
            erw [← P.germ_smul (R := R) x U hxU r]
            rfl }
    refine ⟨fwd, bwd, ?_, ?_⟩
    · ext t
      obtain ⟨U, hxU, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq P.presheaf t
      have hfwd : fwd (TopCat.Presheaf.germ P.presheaf U x hxU s) = s ⟨hxU⟩ :=
        PresheafOfModules.fromStalkAb_germ (𝟙 P) U hxU s
      change bwd (fwd (TopCat.Presheaf.germ P.presheaf U x hxU s)) =
        TopCat.Presheaf.germ P.presheaf U x hxU s
      rw [hfwd]
      have hres := TopCat.Presheaf.germ_res_apply P.presheaf (homOfLE le_top : U ⟶ ⊤) x hxU
        (fun _ => s ⟨hxU⟩)
      refine hres.symm.trans ?_
      congr 1
    · ext m
      change PresheafOfModules.fromStalkAb (𝟙 P)
          (TopCat.Presheaf.germ P.presheaf ⊤ x trivial (fun _ => m)) = m
      exact PresheafOfModules.fromStalkAb_germ (𝟙 P) ⊤ trivial (fun _ => m)
  · ext t
    let PM := PresheafOfModules.skyscraper (R := R) x M
    let PN := PresheafOfModules.skyscraper (R := R) x N
    obtain ⟨U, hxU, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq PM.presheaf t
    change PresheafOfModules.fromStalkAb (𝟙 PN)
        ((PresheafOfModules.stalkFunctor x).map ((PresheafOfModules.skyscraperFunctor x).map g)
          (TopCat.Presheaf.germ PM.presheaf U x hxU s)) =
      g (PresheafOfModules.fromStalkAb (𝟙 PM) (TopCat.Presheaf.germ PM.presheaf U x hxU s))
    erw [PresheafOfModules.stalkFunctor_map_germ,
      PresheafOfModules.fromStalkAb_germ, PresheafOfModules.fromStalkAb_germ]
    rfl

private lemma skyscraperFunctor_exact {X : TopCat.{u}} {R : X.Presheaf CommRingCat.{u}}
    {hR : TopCat.Presheaf.IsSheaf (R ⋙ forget₂ CommRingCat.{u} RingCat.{u})} (x : X)
    (S : ShortComplex (ModuleCat.{u} (R.stalk x))) (hS : S.Exact) :
    (S.map (SheafOfModules.skyscraperFunctor (hR := hR) x)).Exact := by
  let S' := S.map (SheafOfModules.skyscraperFunctor (hR := hR) x)
  apply SheafOfModules.exact_of_stalk_exact (S := S')
  intro z
  by_cases hz : ∀ U : TopologicalSpace.Opens X, z ∈ U → x ∈ U
  · let coc (M : ModuleCat.{u} (R.stalk x)) :
        Cocone ((TopologicalSpace.OpenNhds.inclusion z).op ⋙
          (PresheafOfModules.skyscraper (R := R) x M).presheaf) :=
      { pt := AddCommGrpCat.of M
        ι :=
          { app := fun U => AddCommGrpCat.ofHom
              (AddMonoidHom.mk' (fun s => s ⟨hz U.unop.1 U.unop.2⟩) (fun _ _ => rfl))
            naturality := fun _ _ _ => rfl } }
    let e (M : ModuleCat.{u} (R.stalk x)) :
        (SheafOfModules.stalkFunctorAddCommGrp (R := SheafOfModules.ofCommRingCat R hR) z).obj
            ((SheafOfModules.skyscraperFunctor (hR := hR) x).obj M) ≅
          (forget₂ (ModuleCat.{u} (R.stalk x)) AddCommGrpCat.{u}).obj M := by
      let P := PresheafOfModules.skyscraper (R := R) x M
      let fwd := colimit.desc _ (coc M)
      let bwd : AddCommGrpCat.of M ⟶ TopCat.Presheaf.stalk P.presheaf z :=
        AddCommGrpCat.ofHom
          (AddMonoidHom.mk'
            (fun m => TopCat.Presheaf.germ P.presheaf ⊤ z trivial (fun _ => m))
            (fun a b => map_add (TopCat.Presheaf.germ P.presheaf ⊤ z trivial).hom _ _))
      have hfwd_germ : ∀ (U : TopologicalSpace.Opens X) (hzU : z ∈ U)
          (s : P.presheaf.obj (Opposite.op U)),
          fwd (TopCat.Presheaf.germ P.presheaf U z hzU s) = s ⟨hz U hzU⟩ := fun U hzU s =>
        ConcreteCategory.congr_hom (colimit.ι_desc (coc M) (Opposite.op ⟨U, hzU⟩)) s
      refine ⟨fwd, bwd, ?_, ?_⟩
      · ext t
        obtain ⟨U, hzU, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq P.presheaf t
        change bwd (fwd (TopCat.Presheaf.germ P.presheaf U z hzU s)) =
          TopCat.Presheaf.germ P.presheaf U z hzU s
        rw [hfwd_germ U hzU s]
        have hres := TopCat.Presheaf.germ_res_apply P.presheaf (homOfLE le_top : U ⟶ ⊤) z hzU
          (fun _ => s ⟨hz U hzU⟩)
        refine hres.symm.trans ?_
        congr 1
      · ext m
        change fwd (bwd m) = m
        exact hfwd_germ ⊤ trivial (fun _ => m)
    have hnat : ∀ {M N : ModuleCat.{u} (R.stalk x)} (g : M ⟶ N),
        (SheafOfModules.stalkFunctorAddCommGrp (R := SheafOfModules.ofCommRingCat R hR) z).map
            ((SheafOfModules.skyscraperFunctor (hR := hR) x).map g) ≫ (e N).hom =
          (e M).hom ≫ (forget₂ _ AddCommGrpCat.{u}).map g := by
      intro M N g
      ext t
      let PM := PresheafOfModules.skyscraper (R := R) x M
      let PN := PresheafOfModules.skyscraper (R := R) x N
      obtain ⟨U, hzU, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq PM.presheaf t
      change (e N).hom
          ((SheafOfModules.stalkFunctorAddCommGrp (R := SheafOfModules.ofCommRingCat R hR) z).map
            ((SheafOfModules.skyscraperFunctor (hR := hR) x).map g)
            (TopCat.Presheaf.germ PM.presheaf U z hzU s)) =
        g ((e M).hom (TopCat.Presheaf.germ PM.presheaf U z hzU s))
      erw [TopCat.Presheaf.stalkFunctor_map_germ_apply]
      have h1 : (e N).hom (TopCat.Presheaf.germ PN.presheaf U z hzU
          (((SheafOfModules.skyscraperFunctor (hR := hR) x).map g).val.app (Opposite.op U) s)) =
          g (s ⟨hz U hzU⟩) :=
        ConcreteCategory.congr_hom (colimit.ι_desc (coc N) (Opposite.op ⟨U, hzU⟩)) _
      have h2 : (e M).hom (TopCat.Presheaf.germ PM.presheaf U z hzU s) = s ⟨hz U hzU⟩ :=
        ConcreteCategory.congr_hom (colimit.ι_desc (coc M) (Opposite.op ⟨U, hzU⟩)) _
      erw [h1, h2]
    let isoSC :
        S'.map (SheafOfModules.stalkFunctorAddCommGrp (R := SheafOfModules.ofCommRingCat R hR) z) ≅
          S.map (forget₂ (ModuleCat.{u} (R.stalk x)) AddCommGrpCat.{u}) :=
      ShortComplex.isoMk (e S.X₁) (e S.X₂) (e S.X₃) (hnat S.f).symm (hnat S.g).symm
    exact ShortComplex.exact_of_iso isoSC.symm
      (hS.map (forget₂ (ModuleCat.{u} (R.stalk x)) AddCommGrpCat.{u}))
  · push Not at hz
    obtain ⟨U₀, hzU₀, hxU₀⟩ := hz
    apply ShortComplex.exact_of_isZero_X₂
    rw [IsZero.iff_id_eq_zero]
    ext t
    let P₂ := PresheafOfModules.skyscraper (R := R) x S.X₂
    obtain ⟨U, hzU, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq P₂.presheaf t
    have hres := TopCat.Presheaf.germ_res_apply P₂.presheaf
      (homOfLE (inf_le_left : U ⊓ U₀ ≤ U)) z ⟨hzU, hzU₀⟩ s
    change TopCat.Presheaf.germ P₂.presheaf U z hzU s = 0
    rw [← hres]
    have hs0 : P₂.presheaf.map (homOfLE (inf_le_left : U ⊓ U₀ ≤ U)).op s = 0 := by
      funext h
      exact (hxU₀ h.down.2).elim
    rw [hs0, map_zero]

set_option backward.isDefEq.respectTransparency false in
private lemma isKFlat_stalk_of_isKFlat {Y : Scheme.{u}} (y : Y)
    (P : CochainComplex Y.Modules ℤ)
    (hPK : letI : MonoidalPreadditive Y.Modules :=
        TauCeti.SheafOfModules.monoidalPreadditive Y.sheaf
      CochainComplex.IsKFlat P) :
    CochainComplex.IsKFlat
      (((SheafOfModules.stalkFunctor (R := Y.presheaf) (hR := Y.ringCatSheaf.property) y).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj P) := by
  have : MonoidalPreadditive Y.Modules :=
    TauCeti.SheafOfModules.monoidalPreadditive Y.sheaf
  let st := SheafOfModules.stalkFunctor (R := Y.presheaf) (hR := Y.ringCatSheaf.property) y
  let sky := SheafOfModules.skyscraperFunctor (R := Y.presheaf) (hR := Y.ringCatSheaf.property) y
  constructor
  intro N hN
  let skyN : CochainComplex Y.Modules ℤ := (sky.mapHomologicalComplex (ComplexShape.up ℤ)).obj N
  have hskyN : skyN.Acyclic := by
    intro i
    change ((sky.mapHomologicalComplex (ComplexShape.up ℤ)).obj N).ExactAt i
    rw [Functor.mapHomologicalComplex_obj_exactAt_iff]
    exact skyscraperFunctor_exact y (N.sc i) (hN i)
  have hTens : (HomologicalComplex.tensorObj P skyN).Acyclic :=
    hPK.acyclic_tensor skyN hskyN
  have hTensStalk :
      ((st.mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (HomologicalComplex.tensorObj (C := Y.Modules) P skyN)).Acyclic :=
    (acyclic_iff_stalk (R := Y.presheaf) (hR := Y.ringCatSheaf.property) _).1 hTens y
  have hSkyStalk : (st.mapHomologicalComplex (ComplexShape.up ℤ)).obj skyN ≅ N :=
    ((Functor.mapHomologicalComplexCompIso
      (skyscraperStalkAtIso (R := Y.presheaf) (hR := Y.ringCatSheaf.property) y)
      (ComplexShape.up ℤ)).app N).trans
      ((Functor.mapHomologicalComplexIdIso _ (ComplexShape.up ℤ)).app N)
  have hIso :
      HomologicalComplex.tensorObj ((st.mapHomologicalComplex (ComplexShape.up ℤ)).obj P) N ≅
        (st.mapHomologicalComplex (ComplexShape.up ℤ)).obj
          (HomologicalComplex.tensorObj (C := Y.Modules) P skyN) :=
    (((curriedTensor (ModuleCat.{u} (Y.presheaf.stalk y))).map₂CochainComplex.obj
      ((st.mapHomologicalComplex (ComplexShape.up ℤ)).obj P)).mapIso hSkyStalk.symm) ≪≫
      (stalkComplex_tensorObj_iso Y y P skyN).symm
  intro i
  exact ExactAt.of_iso (hTensStalk i) hIso.symm

/-- Pullback preserves K-flatness for complexes with flat terms. -/
@[blueprint "scheme_module_pullback_kflat_terms"]
theorem schemeModulePullbackKFlatTerms {X Y : Scheme.{u}} (f : X ⟶ Y) :
    letI : MonoidalPreadditive Y.Modules :=
      TauCeti.SheafOfModules.monoidalPreadditive Y.sheaf
    letI : MonoidalPreadditive X.Modules :=
      TauCeti.SheafOfModules.monoidalPreadditive X.sheaf
    ∀ (P : CochainComplex Y.Modules ℤ),
      (∀ i, _root_.Flat.{u} Y.sheaf (P.X i)) → CochainComplex.IsKFlat P →
        CochainComplex.IsKFlat
          (((pullback f).mapHomologicalComplex (ComplexShape.up ℤ)).obj P) := by
  intro P _hPflat hPK
  have : MonoidalPreadditive Y.Modules :=
    TauCeti.SheafOfModules.monoidalPreadditive Y.sheaf
  have : MonoidalPreadditive X.Modules :=
    TauCeti.SheafOfModules.monoidalPreadditive X.sheaf
  constructor
  intro A hA
  refine (acyclic_iff_stalk (R := X.presheaf) (hR := X.ringCatSheaf.property) _).2 ?_
  intro x
  let stX : X.Modules ⥤ ModuleCat.{u} (X.presheaf.stalk x) :=
    SheafOfModules.stalkFunctor (R := X.presheaf) (hR := X.ringCatSheaf.property) x
  let stY : Y.Modules ⥤ ModuleCat.{u} (Y.presheaf.stalk (f.base x)) :=
    SheafOfModules.stalkFunctor (R := Y.presheaf) (hR := Y.ringCatSheaf.property) (f.base x)
  have : stX.Additive := stalkFunctor_additive (R := X.presheaf) (hR := X.ringCatSheaf.property) x
  have : stY.Additive :=
    stalkFunctor_additive (R := Y.presheaf) (hR := Y.ringCatSheaf.property) (f.base x)
  have hAx : ((stX.mapHomologicalComplex (ComplexShape.up ℤ)).obj A).Acyclic :=
    (acyclic_iff_stalk (R := X.presheaf) (hR := X.ringCatSheaf.property) A).1 hA x
  have hPfx : CochainComplex.IsKFlat ((stY.mapHomologicalComplex (ComplexShape.up ℤ)).obj P) :=
    isKFlat_stalk_of_isKFlat (f.base x) P hPK
  let e : pullback f ⋙ stX ≅
      stY ⋙ ModuleCat.extendScalars (PresheafOfModules.ringStalkMap f.base f.c x).hom :=
    SheafOfModules.pullbackStalkIso (hS := Y.ringCatSheaf.property)
      (hR := X.ringCatSheaf.property) f.c x
  have hPullStalk :
      ((stX.mapHomologicalComplex (ComplexShape.up ℤ)).obj
          (((pullback f).mapHomologicalComplex (ComplexShape.up ℤ)).obj P)) ≅
      (TauCeti.complexBaseChange
        (PresheafOfModules.ringStalkMap f.base f.c x).hom).obj
        ((stY.mapHomologicalComplex (ComplexShape.up ℤ)).obj P) :=
    ((Functor.mapHomologicalComplexCompIso e (ComplexShape.up ℤ)).app P).trans
      ((Functor.mapHomologicalComplexCompIso (Iso.refl _) (ComplexShape.up ℤ)).symm.app P)
  have hPullK : CochainComplex.IsKFlat
      ((stX.mapHomologicalComplex (ComplexShape.up ℤ)).obj
          (((pullback f).mapHomologicalComplex (ComplexShape.up ℤ)).obj P)) :=
    have := isKFlat_complexBaseChange
      (PresheafOfModules.ringStalkMap f.base f.c x).hom _ hPfx
    CochainComplex.isKFlat_of_iso hPullStalk.symm
  intro i
  exact ExactAt.of_iso
    (hPullK.acyclic_tensor _ hAx i)
    (stalkComplex_tensorObj_iso X x _ A).symm

end AlgebraicGeometry.Scheme.Modules
