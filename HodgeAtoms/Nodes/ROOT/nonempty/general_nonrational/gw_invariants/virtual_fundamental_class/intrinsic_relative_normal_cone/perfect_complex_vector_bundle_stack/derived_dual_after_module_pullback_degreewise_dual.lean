module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.sheaf_cochain_dual
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.LocallyFree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.derived_sheaf_monoidal_closed_public.derivedSheafMonoidalClosed
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.sheaf_cochain_dual.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.finite_locally_free_dual_tensor_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.finite_locally_free_has_finite_local_bases
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.bounded_cochain_dual_exact_pairing.evaluation_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.bounded_cochain_dual_exact_pairing.coevaluation_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.bounded_cochain_dual_exact_pairing.maps
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.bounded_cochain_dual_exact_pairing.pairing_of_maps
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.derived_q_exact_pairing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.unbounded_flat_k_flat_resolutions_public.bounded_above_flat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.modulePullbackPreservesFiniteLocalGenerators
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_symmetric_monoidal_tensor.flat_cochain_localization
import TauCeti.CategoryTheory.Monoidal.Rigid.Closed
import TauCeti.CategoryTheory.Monoidal.Rigid.Functor
import TauCeti.CategoryTheory.Monoidal.Rigid.Basic
import TauCeti.CategoryTheory.Monoidal.Rigid.Braided
import TauCeti.Algebra.Homology.Monoidal.Summand

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms

universe u

set_option synthInstance.maxSize 512


private theorem evalPairingNatural
    {C D : Type*} [Category C] [Category D] [MonoidalCategory C] [MonoidalCategory D]
    (L : C ⥤ D) [L.LaxMonoidal] {K₁ K₂ D₁ D₂ : C}
    (f : K₂ ⟶ K₁) (g : D₁ ⟶ D₂) (ev₁ : K₁ ⊗ D₁ ⟶ 𝟙_ C)
    (ev₂ : K₂ ⊗ D₂ ⟶ 𝟙_ C)
    (h : f ▷ D₁ ≫ ev₁ = K₂ ◁ g ≫ ev₂)
    {X₁ X₂ Y₁ Y₂ Z : D} (k₁ : X₁ ⟶ L.obj K₁) (k₂ : X₂ ⟶ L.obj K₂)
    (d₁ : Y₁ ⟶ L.obj D₁) (d₂ : Y₂ ⟶ L.obj D₂)
    (F : X₂ ⟶ X₁) (G : Y₁ ⟶ Y₂) (t : L.obj (𝟙_ C) ⟶ Z)
    (hF : F ≫ k₁ = k₂ ≫ L.map f) (hG : G ≫ d₂ = d₁ ≫ L.map g) :
    F ▷ Y₁ ≫ (X₁ ◁ d₁ ≫ k₁ ▷ L.obj D₁ ≫
      Functor.LaxMonoidal.μ L K₁ D₁ ≫ L.map ev₁ ≫ t) =
    X₂ ◁ G ≫ (X₂ ◁ d₂ ≫ k₂ ▷ L.obj D₂ ≫
      Functor.LaxMonoidal.μ L K₂ D₂ ≫ L.map ev₂ ≫ t) := by
  have hl : F ▷ Y₁ ≫ (X₁ ◁ d₁ ≫ k₁ ▷ L.obj D₁) =
      X₂ ◁ d₁ ≫ k₂ ▷ L.obj D₁ ≫ L.map f ▷ L.obj D₁ := by
    rw [← Category.assoc, ← whisker_exchange, Category.assoc,
      ← comp_whiskerRight, hF, comp_whiskerRight]
  have hr : X₂ ◁ G ≫ (X₂ ◁ d₂ ≫ k₂ ▷ L.obj D₂) =
      X₂ ◁ d₁ ≫ k₂ ▷ L.obj D₁ ≫ L.obj K₂ ◁ L.map g := by
    rw [← Category.assoc, ← whiskerLeft_comp, hG, whiskerLeft_comp,
      Category.assoc, whisker_exchange]
  simp only [← Category.assoc] at hl hr ⊢
  rw [hl, hr]
  simp only [Category.assoc, Functor.LaxMonoidal.μ_natural_left_assoc,
    Functor.LaxMonoidal.μ_natural_right_assoc, ← L.map_comp, h]

private theorem evalNatOf
    {D : Type u} [SmallCategory D] {K : GrothendieckTopology D}
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify K AddCommGrpCat.{u}] [K.WEqualsLocallyBijective AddCommGrpCat.{u}]
    (T : Sheaf K CommRingCat.{u})
    [HasDerivedCategory.{u} (SheafOfModules.{u} (ringCatSheaf T))]
    (a b : ℤ)
    (evalOf : ∀ (K' : CochainComplex (SheafOfModules.{u} (ringCatSheaf T)) ℤ)
      (hz : ∀ i, i < a ∨ b < i → IsZero (K'.X i))
      (hf : ∀ i, a ≤ i → i ≤ b →
        SheafOfModules.isFiniteLocallyFree (ringCatSheaf T) (K'.X i)),
      HomologicalComplex.tensorObj K'
          ((sheafCochainDual T).obj (Opposite.op K')) ⟶
        HomologicalComplex.tensorUnit (SheafOfModules.{u} (ringCatSheaf T))
          (ComplexShape.up ℤ))
    (hspec1 : ∀ (K' : CochainComplex (SheafOfModules.{u} (ringCatSheaf T)) ℤ)
      (hz : ∀ i, i < a ∨ b < i → IsZero (K'.X i))
      (hf : ∀ i, a ≤ i → i ≤ b →
        SheafOfModules.isFiniteLocallyFree (ringCatSheaf T) (K'.X i)),
      (∀ i, HomologicalComplex.ιTensorObj K'
            ((sheafCochainDual T).obj (Opposite.op K')) i (-i) 0 (add_neg_cancel i) ≫
            (evalOf K' hz hf).f 0 ≫
            (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (𝟙_ (SheafOfModules.{u} (ringCatSheaf T)))).hom =
          ((-1 : ℤ) ^ i.natAbs) • ((𝟙 (K'.X i) ⊗ₘ
            ((CochainComplex.scaleDifferentialXIso _ (fun j ↦ (j + 1).negOnePow) (-i)) ≪≫
              (((MonoidalClosed.internalHom.flip).obj (𝟙_ (SheafOfModules.{u} (ringCatSheaf T)))).mapIso
                (eqToIso (congrArg K'.X (Int.neg_neg i))).op).symm).hom) ≫
            (CategoryTheory.ihom.ev (K'.X i)).app (𝟙_ (SheafOfModules.{u} (ringCatSheaf T))))))
    (hdIsoNat : ∀ {K₁ K₂ : CochainComplex (SheafOfModules.{u} (ringCatSheaf T)) ℤ}
      (f : K₂ ⟶ K₁) (i : ℤ),
      let dual := (MonoidalClosed.internalHom.flip).obj
        (𝟙_ (SheafOfModules.{u} (ringCatSheaf T)))
      let dIsoOf (K : CochainComplex (SheafOfModules.{u} (ringCatSheaf T)) ℤ) (i : ℤ) :
          ((sheafCochainDual T).obj (Opposite.op K)).X (-i) ≅ dual.obj (Opposite.op (K.X i)) :=
        CochainComplex.scaleDifferentialXIso _ (fun j ↦ (j + 1).negOnePow) (-i) ≪≫
          (dual.mapIso (eqToIso (congrArg K.X (Int.neg_neg i))).op).symm
      ((sheafCochainDual T).map (Opposite.op f)).f (-i) ≫ (dIsoOf K₂ i).hom =
        (dIsoOf K₁ i).hom ≫ (MonoidalClosed.pre (f.f i)).app
          (𝟙_ (SheafOfModules.{u} (ringCatSheaf T))))
    {K₁' K₂' : CochainComplex (SheafOfModules.{u} (ringCatSheaf T)) ℤ} (f' : K₂' ⟶ K₁')
    (hz1 : ∀ i, i < a ∨ b < i → IsZero (K₁'.X i))
    (hf1 : ∀ i, a ≤ i → i ≤ b →
      SheafOfModules.isFiniteLocallyFree (ringCatSheaf T) (K₁'.X i))
    (hz2 : ∀ i, i < a ∨ b < i → IsZero (K₂'.X i))
    (hf2 : ∀ i, a ≤ i → i ≤ b →
      SheafOfModules.isFiniteLocallyFree (ringCatSheaf T) (K₂'.X i)) :
    (f' ⊗ₘ 𝟙 ((sheafCochainDual T).obj (Opposite.op K₁'))) ≫ evalOf K₁' hz1 hf1 =
      (𝟙 K₂' ⊗ₘ (sheafCochainDual T).map (Opposite.op f')) ≫ evalOf K₂' hz2 hf2 := by
  let B := SheafOfModules.{u} (ringCatSheaf T)
  apply HomologicalComplex.hom_ext
  intro i
  by_cases hi0 : i = 0
  · subst hi0
    rw [← cancel_mono (HomologicalComplex.singleObjXSelf
      (ComplexShape.up ℤ) 0 (𝟙_ (SheafOfModules.{u} (ringCatSheaf T)))).hom]
    simp only [HomologicalComplex.comp_f]
    apply HomologicalComplex.mapBifunctor.hom_ext
    intro i j hij
    change i + j = 0 at hij
    obtain rfl : j = -i := by omega
    have hd := hdIsoNat f' i
    dsimp only at hd
    have e1 := hspec1 K₁' hz1 hf1 i
    have e2 := hspec1 K₂' hz2 hf2 i
    simp only [CategoryTheory.Category.assoc, HomologicalComplex.ι_whiskerLeft_assoc, HomologicalComplex.ι_whiskerRight_assoc, e1, e2, hd,
      HomologicalComplex.id_f, MonoidalCategory.tensorHom_comp_tensorHom,
      MonoidalCategory.id_tensorHom_id, CategoryTheory.Category.comp_id,
      CategoryTheory.Category.id_comp, Preadditive.zsmul_comp, Preadditive.comp_zsmul,
      MonoidalCategory.id_tensorHom, MonoidalCategory.tensorHom_id,
      MonoidalClosed.id_tensor_pre_app_comp_ev, MonoidalCategory.whiskerLeft_comp,
      MonoidalCategory.comp_whiskerRight]
    erw [Preadditive.comp_zsmul, Preadditive.comp_zsmul]
    apply congrArg (fun y => ((-1 : ℤ) ^ i.natAbs) • y)
    set d1 : ((sheafCochainDual T).obj (Opposite.op K₁')).X (-i) ⟶
        ((MonoidalClosed.internalHom.flip).obj (𝟙_ (SheafOfModules (ringCatSheaf T)))).obj (Opposite.op (K₁'.X i)) :=
      ((CochainComplex.scaleDifferentialXIso _ (fun j ↦ (j + 1).negOnePow) (-i)) ≪≫
        (((MonoidalClosed.internalHom.flip).obj (𝟙_ (SheafOfModules (ringCatSheaf T)))).mapIso
          (eqToIso (congrArg K₁'.X (Int.neg_neg i))).op).symm).hom with hd1
    set d2 : ((sheafCochainDual T).obj (Opposite.op K₂')).X (-i) ⟶
        ((MonoidalClosed.internalHom.flip).obj (𝟙_ (SheafOfModules (ringCatSheaf T)))).obj (Opposite.op (K₂'.X i)) :=
      ((CochainComplex.scaleDifferentialXIso _ (fun j ↦ (j + 1).negOnePow) (-i)) ≪≫
        (((MonoidalClosed.internalHom.flip).obj (𝟙_ (SheafOfModules (ringCatSheaf T)))).mapIso
          (eqToIso (congrArg K₂'.X (Int.neg_neg i))).op).symm).hom with hd2
    calc (f'.f i ▷ ((sheafCochainDual T).obj (Opposite.op K₁')).X (-i)) ≫
          (K₁'.X i ◁ d1 ≫ (CategoryTheory.ihom.ev (K₁'.X i)).app (𝟙_ (SheafOfModules.{u} (ringCatSheaf T))))
        = ((f'.f i ▷ ((sheafCochainDual T).obj (Opposite.op K₁')).X (-i)) ≫
            (K₁'.X i ◁ d1)) ≫ (CategoryTheory.ihom.ev (K₁'.X i)).app (𝟙_ (SheafOfModules.{u} (ringCatSheaf T))) :=
          (CategoryTheory.Category.assoc _ _ _).symm
      _ = ((K₂'.X i ◁ d1) ≫
            (f'.f i ▷ (((MonoidalClosed.internalHom.flip).obj (𝟙_ (SheafOfModules.{u} (ringCatSheaf T)))).obj
              (Opposite.op (K₁'.X i))))) ≫
            (CategoryTheory.ihom.ev (K₁'.X i)).app (𝟙_ (SheafOfModules.{u} (ringCatSheaf T))) := by
          rw [← whisker_exchange]
      _ = (K₂'.X i ◁ d1) ≫
            ((f'.f i ▷ (((MonoidalClosed.internalHom.flip).obj (𝟙_ (SheafOfModules.{u} (ringCatSheaf T)))).obj
              (Opposite.op (K₁'.X i)))) ≫
              (CategoryTheory.ihom.ev (K₁'.X i)).app (𝟙_ (SheafOfModules.{u} (ringCatSheaf T)))) :=
          CategoryTheory.Category.assoc _ _ _
      _ = (K₂'.X i ◁ d1) ≫
            ((K₂'.X i ◁ (MonoidalClosed.pre (f'.f i)).app (𝟙_ (SheafOfModules.{u} (ringCatSheaf T)))) ≫
              (CategoryTheory.ihom.ev (K₂'.X i)).app (𝟙_ (SheafOfModules.{u} (ringCatSheaf T)))) := by
          exact (congrArg (fun y => (K₂'.X i ◁ d1) ≫ y)
            (MonoidalClosed.id_tensor_pre_app_comp_ev (f'.f i) (𝟙_ (SheafOfModules.{u} (ringCatSheaf T))))).symm
      _ = ((K₂'.X i ◁ d1) ≫
            (K₂'.X i ◁ (MonoidalClosed.pre (f'.f i)).app (𝟙_ (SheafOfModules.{u} (ringCatSheaf T))))) ≫
            (CategoryTheory.ihom.ev (K₂'.X i)).app (𝟙_ (SheafOfModules.{u} (ringCatSheaf T))) :=
          (CategoryTheory.Category.assoc _ _ _).symm
      _ = (K₂'.X i ◁ (d1 ≫ (MonoidalClosed.pre (f'.f i)).app (𝟙_ (SheafOfModules.{u} (ringCatSheaf T))))) ≫
            (CategoryTheory.ihom.ev (K₂'.X i)).app (𝟙_ (SheafOfModules.{u} (ringCatSheaf T))) := by
          rw [← MonoidalCategory.whiskerLeft_comp (K₂'.X i) d1 ((MonoidalClosed.pre (f'.f i)).app (𝟙_ (SheafOfModules.{u} (ringCatSheaf T))))]
      _ = (K₂'.X i ◁ (((sheafCochainDual T).map (Opposite.op f')).f (-i) ≫ d2)) ≫
            (CategoryTheory.ihom.ev (K₂'.X i)).app (𝟙_ (SheafOfModules.{u} (ringCatSheaf T))) := by
          exact congrArg (fun y => (K₂'.X i ◁ y) ≫
            (CategoryTheory.ihom.ev (K₂'.X i)).app (𝟙_ (SheafOfModules.{u} (ringCatSheaf T)))) hd.symm
      _ = ((K₂'.X i ◁ ((sheafCochainDual T).map (Opposite.op f')).f (-i)) ≫
            (K₂'.X i ◁ d2)) ≫ (CategoryTheory.ihom.ev (K₂'.X i)).app (𝟙_ (SheafOfModules.{u} (ringCatSheaf T))) := by
          rw [MonoidalCategory.whiskerLeft_comp]
      _ = (K₂'.X i ◁ ((sheafCochainDual T).map (Opposite.op f')).f (-i)) ≫
            ((K₂'.X i ◁ d2) ≫ (CategoryTheory.ihom.ev (K₂'.X i)).app (𝟙_ (SheafOfModules.{u} (ringCatSheaf T)))) :=
          CategoryTheory.Category.assoc _ _ _
  · exact IsZero.eq_of_tgt (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) (0 : ℤ) _ i hi0) _ _
private theorem degreewiseDualNaturality
    {C D : Type u} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify K AddCommGrpCat.{u}] [K.WEqualsLocallyBijective AddCommGrpCat.{u}]
    (R : Sheaf J CommRingCat.{u}) (T : Sheaf K CommRingCat.{u})
    [HasDerivedCategory.{u} (SheafOfModules.{u} (ringCatSheaf R))]
    [HasDerivedCategory.{u} (SheafOfModules.{u} (ringCatSheaf T))]
    (v : Sheaf.RingedToposMorphism R T) (a b : ℤ)
    [hadd : (Sheaf.modulePullback R T v).Additive]
    (hzOf : ∀ (X : (ObjectProperty.FullSubcategory (fun L : CochainComplex (SheafOfModules.{u} (ringCatSheaf R)) ℤ =>
        (∀ i, i < a ∨ b < i → IsZero (L.X i)) ∧
          ∀ i, a ≤ i → i ≤ b →
            SheafOfModules.isFiniteLocallyFree (ringCatSheaf R) (L.X i)))) (i : ℤ),
      i < a ∨ b < i → IsZero ((((Sheaf.modulePullback R T v).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj X.obj).X i))
    (hfOf : ∀ (X : (ObjectProperty.FullSubcategory (fun L : CochainComplex (SheafOfModules.{u} (ringCatSheaf R)) ℤ =>
        (∀ i, i < a ∨ b < i → IsZero (L.X i)) ∧
          ∀ i, a ≤ i → i ≤ b →
            SheafOfModules.isFiniteLocallyFree (ringCatSheaf R) (L.X i)))) (i : ℤ),
      a ≤ i → i ≤ b →
        SheafOfModules.isFiniteLocallyFree (ringCatSheaf T)
          ((((Sheaf.modulePullback R T v).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj X.obj).X i))
    (evalOf : ∀ (K' : CochainComplex (SheafOfModules.{u} (ringCatSheaf T)) ℤ)
      (hz : ∀ i, i < a ∨ b < i → IsZero (K'.X i))
      (hf : ∀ i, a ≤ i → i ≤ b →
        SheafOfModules.isFiniteLocallyFree (ringCatSheaf T) (K'.X i)),
      HomologicalComplex.tensorObj K'
          ((sheafCochainDual T).obj (Opposite.op K')) ⟶
        HomologicalComplex.tensorUnit (SheafOfModules.{u} (ringCatSheaf T))
          (ComplexShape.up ℤ))
    (hpOf : ∀ (K' : CochainComplex (SheafOfModules.{u} (ringCatSheaf T)) ℤ)
      (hz : ∀ i, i < a ∨ b < i → IsZero (K'.X i))
      (hf : ∀ i, a ≤ i → i ≤ b →
        SheafOfModules.isFiniteLocallyFree (ringCatSheaf T) (K'.X i)),
      letI := derived_monoidal_structure T
      ExactPairing
        (DerivedCategory.Q.obj ((sheafCochainDual T).obj (Opposite.op K')))
        (DerivedCategory.Q.obj K'))
    (φOf : ∀ (K' : CochainComplex (SheafOfModules.{u} (ringCatSheaf T)) ℤ)
      (hz : ∀ i, i < a ∨ b < i → IsZero (K'.X i))
      (hf : ∀ i, a ≤ i → i ≤ b →
        SheafOfModules.isFiniteLocallyFree (ringCatSheaf T) (K'.X i)),
      letI := derived_monoidal_structure T
      letI := (derivedSheafMonoidalClosed T).some
      ((MonoidalClosed.internalHom.flip).obj (𝟙_ (DerivedCategory
        (SheafOfModules.{u} (ringCatSheaf T))))).obj
          (Opposite.op (DerivedCategory.Q.obj K')) ≅
        DerivedCategory.Q.obj ((sheafCochainDual T).obj (Opposite.op K')))
    (hspec : ∀ (K' : CochainComplex (SheafOfModules.{u} (ringCatSheaf T)) ℤ)
      (hz : ∀ i, i < a ∨ b < i → IsZero (K'.X i))
      (hf : ∀ i, a ≤ i → i ≤ b →
        SheafOfModules.isFiniteLocallyFree (ringCatSheaf T) (K'.X i)),
      letI := derived_monoidal_structure T
      letI := (derivedSheafMonoidalClosed T).some
      (DerivedCategory.Q.obj K') ◁ (φOf K' hz hf).hom ≫
        @ExactPairing.evaluation _ _ _
          (DerivedCategory.Q.obj ((sheafCochainDual T).obj (Opposite.op K')))
          (DerivedCategory.Q.obj K') (hpOf K' hz hf) =
        (CategoryTheory.ihom.ev (DerivedCategory.Q.obj K')).app
          (𝟙_ (DerivedCategory (SheafOfModules.{u} (ringCatSheaf T)))))
    (derivedEvalNat : ∀ {K₁' K₂' : CochainComplex (SheafOfModules.{u} (ringCatSheaf T)) ℤ}
      (f' : K₂' ⟶ K₁')
      (hz1 : ∀ i, i < a ∨ b < i → IsZero (K₁'.X i))
      (hf1 : ∀ i, a ≤ i → i ≤ b →
        SheafOfModules.isFiniteLocallyFree (ringCatSheaf T) (K₁'.X i))
      (hz2 : ∀ i, i < a ∨ b < i → IsZero (K₂'.X i))
      (hf2 : ∀ i, a ≤ i → i ≤ b →
        SheafOfModules.isFiniteLocallyFree (ringCatSheaf T) (K₂'.X i)),
      letI := derived_monoidal_structure T
      (DerivedCategory.Q.map f' ▷
          DerivedCategory.Q.obj ((sheafCochainDual T).obj (Opposite.op K₁'))) ≫
        @ExactPairing.evaluation _ _ _
          (DerivedCategory.Q.obj ((sheafCochainDual T).obj (Opposite.op K₁')))
          (DerivedCategory.Q.obj K₁') (hpOf K₁' hz1 hf1) =
      (DerivedCategory.Q.obj K₂' ◁
          DerivedCategory.Q.map ((sheafCochainDual T).map (Opposite.op f'))) ≫
        @ExactPairing.evaluation _ _ _
          (DerivedCategory.Q.obj ((sheafCochainDual T).obj (Opposite.op K₂')))
          (DerivedCategory.Q.obj K₂') (hpOf K₂' hz2 hf2))
    (huniq : ∀ {C' : Type (u + 1)} [Category.{u, u + 1} C'] [MonoidalCategory C']
      {K D Z : C'} (p : ExactPairing D K) (u v : Z ⟶ D),
      K ◁ u ≫ @ExactPairing.evaluation C' _ _ D K p =
        K ◁ v ≫ @ExactPairing.evaluation C' _ _ D K p → u = v)
    {X Y : (ObjectProperty.FullSubcategory (fun L : CochainComplex (SheafOfModules.{u} (ringCatSheaf R)) ℤ =>
        (∀ i, i < a ∨ b < i → IsZero (L.X i)) ∧
          ∀ i, a ≤ i → i ≤ b →
            SheafOfModules.isFiniteLocallyFree (ringCatSheaf R) (L.X i)))ᵒᵖ}
    (g : X ⟶ Y) :
    letI := derived_monoidal_structure T
    letI := (derivedSheafMonoidalClosed T).some
    (MonoidalClosed.pre (DerivedCategory.Q.map
        (((Sheaf.modulePullback R T v).mapHomologicalComplex
          (ComplexShape.up ℤ)).map g.unop.hom))).app
        (𝟙_ (DerivedCategory (SheafOfModules.{u} (ringCatSheaf T)))) ≫
      (φOf (((Sheaf.modulePullback R T v).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj Y.unop.obj) (hzOf Y.unop) (hfOf Y.unop)).hom =
    (φOf (((Sheaf.modulePullback R T v).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj X.unop.obj) (hzOf X.unop) (hfOf X.unop)).hom ≫
      DerivedCategory.Q.map ((sheafCochainDual T).map (Opposite.op
        (((Sheaf.modulePullback R T v).mapHomologicalComplex
          (ComplexShape.up ℤ)).map g.unop.hom))) := by
  letI := derived_monoidal_structure T
  letI := (derivedSheafMonoidalClosed T).some
  apply huniq (hpOf (((Sheaf.modulePullback R T v).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj Y.unop.obj) (hzOf Y.unop) (hfOf Y.unop))
  have step1 : (DerivedCategory.Q.obj (((Sheaf.modulePullback R T v).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj Y.unop.obj) ◁
          ((MonoidalClosed.pre (DerivedCategory.Q.map
            (((Sheaf.modulePullback R T v).mapHomologicalComplex
              (ComplexShape.up ℤ)).map g.unop.hom))).app
            (𝟙_ (DerivedCategory (SheafOfModules.{u} (ringCatSheaf T)))) ≫
            (φOf (((Sheaf.modulePullback R T v).mapHomologicalComplex
              (ComplexShape.up ℤ)).obj Y.unop.obj) (hzOf Y.unop) (hfOf Y.unop)).hom)) ≫
        @ExactPairing.evaluation _ _ _
          (DerivedCategory.Q.obj ((sheafCochainDual T).obj (Opposite.op
            (((Sheaf.modulePullback R T v).mapHomologicalComplex
              (ComplexShape.up ℤ)).obj Y.unop.obj))))
          (DerivedCategory.Q.obj (((Sheaf.modulePullback R T v).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj Y.unop.obj))
          (hpOf (((Sheaf.modulePullback R T v).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj Y.unop.obj) (hzOf Y.unop) (hfOf Y.unop)) =
      (DerivedCategory.Q.obj (((Sheaf.modulePullback R T v).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj Y.unop.obj) ◁
            (MonoidalClosed.pre (DerivedCategory.Q.map
              (((Sheaf.modulePullback R T v).mapHomologicalComplex
                (ComplexShape.up ℤ)).map g.unop.hom))).app
              (𝟙_ (DerivedCategory (SheafOfModules.{u} (ringCatSheaf T))))) ≫
          (CategoryTheory.ihom.ev (DerivedCategory.Q.obj
            (((Sheaf.modulePullback R T v).mapHomologicalComplex
              (ComplexShape.up ℤ)).obj Y.unop.obj))).app
            (𝟙_ (DerivedCategory (SheafOfModules.{u} (ringCatSheaf T)))) := by
        exact (congrArg (· ≫ @ExactPairing.evaluation _ _ _
            (DerivedCategory.Q.obj ((sheafCochainDual T).obj (Opposite.op
              (((Sheaf.modulePullback R T v).mapHomologicalComplex
                (ComplexShape.up ℤ)).obj Y.unop.obj))))
            (DerivedCategory.Q.obj (((Sheaf.modulePullback R T v).mapHomologicalComplex
              (ComplexShape.up ℤ)).obj Y.unop.obj))
            (hpOf (((Sheaf.modulePullback R T v).mapHomologicalComplex
              (ComplexShape.up ℤ)).obj Y.unop.obj) (hzOf Y.unop) (hfOf Y.unop)))
          (MonoidalCategory.whiskerLeft_comp _ _ _)).trans
          ((CategoryTheory.Category.assoc _ _ _).trans
            (congrArg _ (hspec _ (hzOf Y.unop) (hfOf Y.unop))))
  have step2 : (DerivedCategory.Q.obj (((Sheaf.modulePullback R T v).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj Y.unop.obj) ◁
            (MonoidalClosed.pre (DerivedCategory.Q.map
              (((Sheaf.modulePullback R T v).mapHomologicalComplex
                (ComplexShape.up ℤ)).map g.unop.hom))).app
              (𝟙_ (DerivedCategory (SheafOfModules.{u} (ringCatSheaf T))))) ≫
          (CategoryTheory.ihom.ev (DerivedCategory.Q.obj
            (((Sheaf.modulePullback R T v).mapHomologicalComplex
              (ComplexShape.up ℤ)).obj Y.unop.obj))).app
            (𝟙_ (DerivedCategory (SheafOfModules.{u} (ringCatSheaf T)))) =
      (DerivedCategory.Q.map (((Sheaf.modulePullback R T v).mapHomologicalComplex
            (ComplexShape.up ℤ)).map g.unop.hom) ▷
            (CategoryTheory.ihom (DerivedCategory.Q.obj
              (((Sheaf.modulePullback R T v).mapHomologicalComplex
                (ComplexShape.up ℤ)).obj X.unop.obj))).obj
              (𝟙_ (DerivedCategory (SheafOfModules.{u} (ringCatSheaf T))))) ≫
          (CategoryTheory.ihom.ev (DerivedCategory.Q.obj
            (((Sheaf.modulePullback R T v).mapHomologicalComplex
              (ComplexShape.up ℤ)).obj X.unop.obj))).app
            (𝟙_ (DerivedCategory (SheafOfModules.{u} (ringCatSheaf T)))) :=
        MonoidalClosed.id_tensor_pre_app_comp_ev _ _
  have step3 : (DerivedCategory.Q.map (((Sheaf.modulePullback R T v).mapHomologicalComplex
            (ComplexShape.up ℤ)).map g.unop.hom) ▷
            (CategoryTheory.ihom (DerivedCategory.Q.obj
              (((Sheaf.modulePullback R T v).mapHomologicalComplex
                (ComplexShape.up ℤ)).obj X.unop.obj))).obj
              (𝟙_ (DerivedCategory (SheafOfModules.{u} (ringCatSheaf T))))) ≫
          (CategoryTheory.ihom.ev (DerivedCategory.Q.obj
            (((Sheaf.modulePullback R T v).mapHomologicalComplex
              (ComplexShape.up ℤ)).obj X.unop.obj))).app
            (𝟙_ (DerivedCategory (SheafOfModules.{u} (ringCatSheaf T)))) =
      (DerivedCategory.Q.obj (((Sheaf.modulePullback R T v).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj Y.unop.obj) ◁
          (φOf (((Sheaf.modulePullback R T v).mapHomologicalComplex
              (ComplexShape.up ℤ)).obj X.unop.obj) (hzOf X.unop) (hfOf X.unop)).hom) ≫
          ((DerivedCategory.Q.map (((Sheaf.modulePullback R T v).mapHomologicalComplex
                (ComplexShape.up ℤ)).map g.unop.hom) ▷
              DerivedCategory.Q.obj ((sheafCochainDual T).obj (Opposite.op
                (((Sheaf.modulePullback R T v).mapHomologicalComplex
                  (ComplexShape.up ℤ)).obj X.unop.obj)))) ≫
            @ExactPairing.evaluation _ _ _
              (DerivedCategory.Q.obj ((sheafCochainDual T).obj (Opposite.op
                (((Sheaf.modulePullback R T v).mapHomologicalComplex
                  (ComplexShape.up ℤ)).obj X.unop.obj))))
              (DerivedCategory.Q.obj (((Sheaf.modulePullback R T v).mapHomologicalComplex
                (ComplexShape.up ℤ)).obj X.unop.obj))
              (hpOf (((Sheaf.modulePullback R T v).mapHomologicalComplex
                (ComplexShape.up ℤ)).obj X.unop.obj) (hzOf X.unop) (hfOf X.unop))) := by
        exact (congrArg _ (hspec _ (hzOf X.unop) (hfOf X.unop)).symm).trans
          ((CategoryTheory.Category.assoc _ _ _).symm.trans
            ((congrArg (· ≫ @ExactPairing.evaluation _ _ _
                (DerivedCategory.Q.obj ((sheafCochainDual T).obj (Opposite.op
                  (((Sheaf.modulePullback R T v).mapHomologicalComplex
                    (ComplexShape.up ℤ)).obj X.unop.obj))))
                (DerivedCategory.Q.obj (((Sheaf.modulePullback R T v).mapHomologicalComplex
                  (ComplexShape.up ℤ)).obj X.unop.obj))
                (hpOf (((Sheaf.modulePullback R T v).mapHomologicalComplex
                  (ComplexShape.up ℤ)).obj X.unop.obj) (hzOf X.unop) (hfOf X.unop)))
              (whisker_exchange _ _).symm).trans
              (CategoryTheory.Category.assoc _ _ _)))
  have step4 : (DerivedCategory.Q.obj (((Sheaf.modulePullback R T v).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj Y.unop.obj) ◁
          (φOf (((Sheaf.modulePullback R T v).mapHomologicalComplex
              (ComplexShape.up ℤ)).obj X.unop.obj) (hzOf X.unop) (hfOf X.unop)).hom) ≫
          ((DerivedCategory.Q.map (((Sheaf.modulePullback R T v).mapHomologicalComplex
                (ComplexShape.up ℤ)).map g.unop.hom) ▷
              DerivedCategory.Q.obj ((sheafCochainDual T).obj (Opposite.op
                (((Sheaf.modulePullback R T v).mapHomologicalComplex
                  (ComplexShape.up ℤ)).obj X.unop.obj)))) ≫
            @ExactPairing.evaluation _ _ _
              (DerivedCategory.Q.obj ((sheafCochainDual T).obj (Opposite.op
                (((Sheaf.modulePullback R T v).mapHomologicalComplex
                  (ComplexShape.up ℤ)).obj X.unop.obj))))
              (DerivedCategory.Q.obj (((Sheaf.modulePullback R T v).mapHomologicalComplex
                (ComplexShape.up ℤ)).obj X.unop.obj))
              (hpOf (((Sheaf.modulePullback R T v).mapHomologicalComplex
                (ComplexShape.up ℤ)).obj X.unop.obj) (hzOf X.unop) (hfOf X.unop))) =
      (DerivedCategory.Q.obj (((Sheaf.modulePullback R T v).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj Y.unop.obj) ◁
          (φOf (((Sheaf.modulePullback R T v).mapHomologicalComplex
              (ComplexShape.up ℤ)).obj X.unop.obj) (hzOf X.unop) (hfOf X.unop)).hom) ≫
          ((DerivedCategory.Q.obj (((Sheaf.modulePullback R T v).mapHomologicalComplex
                (ComplexShape.up ℤ)).obj Y.unop.obj) ◁
              DerivedCategory.Q.map ((sheafCochainDual T).map (Opposite.op
                (((Sheaf.modulePullback R T v).mapHomologicalComplex
                  (ComplexShape.up ℤ)).map g.unop.hom)))) ≫
            @ExactPairing.evaluation _ _ _
              (DerivedCategory.Q.obj ((sheafCochainDual T).obj (Opposite.op
                (((Sheaf.modulePullback R T v).mapHomologicalComplex
                  (ComplexShape.up ℤ)).obj Y.unop.obj))))
              (DerivedCategory.Q.obj (((Sheaf.modulePullback R T v).mapHomologicalComplex
                (ComplexShape.up ℤ)).obj Y.unop.obj))
              (hpOf (((Sheaf.modulePullback R T v).mapHomologicalComplex
                (ComplexShape.up ℤ)).obj Y.unop.obj) (hzOf Y.unop) (hfOf Y.unop))) := by
        exact congrArg _ (derivedEvalNat (((Sheaf.modulePullback R T v).mapHomologicalComplex (ComplexShape.up ℤ)).map g.unop.hom) (hzOf X.unop) (hfOf X.unop) (hzOf Y.unop) (hfOf Y.unop))
  have step5 : (DerivedCategory.Q.obj (((Sheaf.modulePullback R T v).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj Y.unop.obj) ◁
          (φOf (((Sheaf.modulePullback R T v).mapHomologicalComplex
              (ComplexShape.up ℤ)).obj X.unop.obj) (hzOf X.unop) (hfOf X.unop)).hom) ≫
          ((DerivedCategory.Q.obj (((Sheaf.modulePullback R T v).mapHomologicalComplex
                (ComplexShape.up ℤ)).obj Y.unop.obj) ◁
              DerivedCategory.Q.map ((sheafCochainDual T).map (Opposite.op
                (((Sheaf.modulePullback R T v).mapHomologicalComplex
                  (ComplexShape.up ℤ)).map g.unop.hom)))) ≫
            @ExactPairing.evaluation _ _ _
              (DerivedCategory.Q.obj ((sheafCochainDual T).obj (Opposite.op
                (((Sheaf.modulePullback R T v).mapHomologicalComplex
                  (ComplexShape.up ℤ)).obj Y.unop.obj))))
              (DerivedCategory.Q.obj (((Sheaf.modulePullback R T v).mapHomologicalComplex
                (ComplexShape.up ℤ)).obj Y.unop.obj))
              (hpOf (((Sheaf.modulePullback R T v).mapHomologicalComplex
                (ComplexShape.up ℤ)).obj Y.unop.obj) (hzOf Y.unop) (hfOf Y.unop))) =
      (DerivedCategory.Q.obj (((Sheaf.modulePullback R T v).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj Y.unop.obj) ◁
          ((φOf (((Sheaf.modulePullback R T v).mapHomologicalComplex
              (ComplexShape.up ℤ)).obj X.unop.obj) (hzOf X.unop) (hfOf X.unop)).hom ≫
            DerivedCategory.Q.map ((sheafCochainDual T).map (Opposite.op
              (((Sheaf.modulePullback R T v).mapHomologicalComplex
                (ComplexShape.up ℤ)).map g.unop.hom))))) ≫
        @ExactPairing.evaluation _ _ _
          (DerivedCategory.Q.obj ((sheafCochainDual T).obj (Opposite.op
            (((Sheaf.modulePullback R T v).mapHomologicalComplex
              (ComplexShape.up ℤ)).obj Y.unop.obj))))
          (DerivedCategory.Q.obj (((Sheaf.modulePullback R T v).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj Y.unop.obj))
          (hpOf (((Sheaf.modulePullback R T v).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj Y.unop.obj) (hzOf Y.unop) (hfOf Y.unop)) := by
        exact ((CategoryTheory.Category.assoc _ _ _).symm).trans
          (congrArg (· ≫ @ExactPairing.evaluation _ _ _
              (DerivedCategory.Q.obj ((sheafCochainDual T).obj (Opposite.op
                (((Sheaf.modulePullback R T v).mapHomologicalComplex
                  (ComplexShape.up ℤ)).obj Y.unop.obj))))
              (DerivedCategory.Q.obj (((Sheaf.modulePullback R T v).mapHomologicalComplex
                (ComplexShape.up ℤ)).obj Y.unop.obj))
              (hpOf (((Sheaf.modulePullback R T v).mapHomologicalComplex
                (ComplexShape.up ℤ)).obj Y.unop.obj) (hzOf Y.unop) (hfOf Y.unop)))
            (MonoidalCategory.whiskerLeft_comp _ _ _).symm)
  exact step1.trans (step2.trans (step3.trans (step4.trans step5)))

private theorem hFLFOf
    {C D : Type u} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify K AddCommGrpCat.{u}] [K.WEqualsLocallyBijective AddCommGrpCat.{u}]
    (R : Sheaf J CommRingCat.{u}) (T : Sheaf K CommRingCat.{u})
    (v : Sheaf.RingedToposMorphism R T)
    (M : SheafOfModules.{u} (ringCatSheaf R))
    (hM : SheafOfModules.isFiniteLocallyFree (ringCatSheaf R) M) :
    SheafOfModules.isFiniteLocallyFree (ringCatSheaf T)
      ((Sheaf.modulePullback R T v).obj M) := by
  haveI : ∀ X : C, HasWeakSheafify (J.over X) AddCommGrpCat.{u} :=
    fun X => inferInstance
  haveI : ∀ X : C, (J.over X).WEqualsLocallyBijective AddCommGrpCat.{u} :=
    fun X => inferInstance
  haveI : ∀ X : D, HasWeakSheafify (K.over X) AddCommGrpCat.{u} :=
    fun X => inferInstance
  haveI : ∀ X : D, (K.over X).WEqualsLocallyBijective AddCommGrpCat.{u} :=
    fun X => inferInstance
  haveI : HasSheafify J AddCommGrpCat.{u} := inferInstance
  haveI : HasSheafify K AddCommGrpCat.{u} := inferInstance
  haveI : HasSheafify J (Type u) := inferInstance
  haveI : HasSheafify K (Type u) := inferInstance
  haveI : ∀ X : C, HasSheafify (J.over X) AddCommGrpCat.{u} :=
    fun X => inferInstance
  haveI : ∀ X : D, HasSheafify (K.over X) AddCommGrpCat.{u} :=
    fun X => inferInstance
  obtain ⟨q, hq, hqf⟩ := exists_finite_local_bases R M hM
  haveI : q.IsLocallyFreeData := hq
  haveI : q.IsFiniteType := hqf
  obtain ⟨q', hq', hfin'⟩ :=
    HodgeAtoms.Stack.modulePullbackPreservesFiniteLocalGenerators R T v q hq
      (fun i => (SheafOfModules.LocalGeneratorsData.IsFiniteType.isFiniteType
        (p := q) i).finite)
  haveI : q'.IsLocallyFreeData := hq'
  haveI : q'.IsFiniteType := ⟨fun i => ⟨hfin' i⟩⟩
  exact ⟨q'.isLocallyFree, q'.isFinitePresentation⟩
  -- probe: component formula for the dual map, via the exposed definition

  -- uniqueness of maps into a left dual by contraction with evaluation (snake)

private theorem huniqOf : ∀ {C' : Type (u + 1)} [Category.{u, u + 1} C'] [MonoidalCategory C'] {K D Z : C'}
      (p : ExactPairing D K) (u v : Z ⟶ D),
      K ◁ u ≫ @ExactPairing.evaluation C' _ _ D K p =
        K ◁ v ≫ @ExactPairing.evaluation C' _ _ D K p → u = v := by
    intro C' _ _ K D Z p u v h
    have htri := @ExactPairing.evaluation_coevaluation C' _ _ D K p
    have key : ∀ w : Z ⟶ D,
        ((λ_ Z).inv ≫ (@ExactPairing.coevaluation C' _ _ D K p ▷ Z) ≫
            (α_ D K Z).hom ≫ D ◁ (K ◁ w ≫ @ExactPairing.evaluation C' _ _ D K p)) ≫
            (ρ_ D).hom = w := by
      intro w
      have step1 : (α_ D K Z).hom ≫ D ◁ (K ◁ w) =
          ((D ⊗ K) ◁ w) ≫ (α_ D K D).hom := by
        have h := (MonoidalCategory.associator_naturality (𝟙 D) (𝟙 K) w).symm
        rw [MonoidalCategory.id_tensorHom_id] at h
        simp only [← MonoidalCategory.id_tensorHom]
        exact h
      have hlam : (λ_ Z).inv ≫ (𝟙_ C' ◁ w) = w ≫ (λ_ D).inv := by
        rw [← cancel_epi (λ_ Z).hom, ← cancel_mono (λ_ D).hom]
        simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc,
          Iso.hom_inv_id, Iso.inv_hom_id, Category.comp_id, Category.id_comp]
        exact MonoidalCategory.leftUnitor_naturality w
      have step : (λ_ Z).inv ≫ (@ExactPairing.coevaluation C' _ _ D K p ▷ Z) ≫
            (α_ D K Z).hom ≫ D ◁ (K ◁ w ≫ @ExactPairing.evaluation C' _ _ D K p) =
          w ≫ (λ_ D).inv ≫ ((@ExactPairing.coevaluation C' _ _ D K p ▷ D) ≫
            (α_ D K D).hom ≫ D ◁ @ExactPairing.evaluation C' _ _ D K p) := by
        rw [MonoidalCategory.whiskerLeft_comp,
          ← CategoryTheory.Category.assoc (α_ D K Z).hom (D ◁ (K ◁ w))
            (D ◁ @ExactPairing.evaluation C' _ _ D K p), step1,
          CategoryTheory.Category.assoc ((D ⊗ K) ◁ w) (α_ D K D).hom
            (D ◁ @ExactPairing.evaluation C' _ _ D K p),
          ← CategoryTheory.Category.assoc (@ExactPairing.coevaluation C' _ _ D K p ▷ Z)
            ((D ⊗ K) ◁ w)
            ((α_ D K D).hom ≫ D ◁ @ExactPairing.evaluation C' _ _ D K p),
          ← whisker_exchange,
          ← CategoryTheory.Category.assoc (λ_ Z).inv
            ((𝟙_ C' ◁ w) ≫ (@ExactPairing.coevaluation C' _ _ D K p ▷ D))
            ((α_ D K D).hom ≫ D ◁ @ExactPairing.evaluation C' _ _ D K p),
          ← CategoryTheory.Category.assoc (λ_ Z).inv (𝟙_ C' ◁ w)
            (@ExactPairing.coevaluation C' _ _ D K p ▷ D), hlam,
          CategoryTheory.Category.assoc w (λ_ D).inv
            (@ExactPairing.coevaluation C' _ _ D K p ▷ D),
          CategoryTheory.Category.assoc w
            ((λ_ D).inv ≫ (@ExactPairing.coevaluation C' _ _ D K p ▷ D))
            ((α_ D K D).hom ≫ D ◁ @ExactPairing.evaluation C' _ _ D K p),
          CategoryTheory.Category.assoc (λ_ D).inv
            (@ExactPairing.coevaluation C' _ _ D K p ▷ D)
            ((α_ D K D).hom ≫ D ◁ @ExactPairing.evaluation C' _ _ D K p)]
      rw [step, htri]
      simp [Category.assoc]
    rw [← key u, ← key v, h]
  -- abbreviations matching the goal

private theorem boundedFLFData
    {D : Type u} [SmallCategory D] {K : GrothendieckTopology D}
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify K AddCommGrpCat.{u}] [K.WEqualsLocallyBijective AddCommGrpCat.{u}]
    (T : Sheaf K CommRingCat.{u})
    (a b : ℤ) (K' : CochainComplex (SheafOfModules.{u} (ringCatSheaf T)) ℤ)
    (hz : ∀ i, i < a ∨ b < i → IsZero (K'.X i))
    (hf : ∀ i, a ≤ i → i ≤ b →
      SheafOfModules.isFiniteLocallyFree (ringCatSheaf T) (K'.X i)) :
    let B := SheafOfModules.{u} (ringCatSheaf T)
    (∀ i, IsIso (TauCeti.dualTensorIhom (K'.X i))) ∧
      (∀ i, Flat T (K'.X i)) ∧
      (∀ i, Flat T (((sheafCochainDual T).obj (Opposite.op K')).X i)) ∧
      K'.IsKFlat ∧ ((sheafCochainDual T).obj (Opposite.op K')).IsKFlat := by
  let B := SheafOfModules.{u} (ringCatSheaf T)
  have hdualOf : ∀ (K' : CochainComplex B ℤ)
      (hz : ∀ i, i < a ∨ b < i → IsZero (K'.X i))
      (hf : ∀ i, a ≤ i → i ≤ b →
        SheafOfModules.isFiniteLocallyFree (ringCatSheaf T) (K'.X i)) (i : ℤ),
      IsIso (TauCeti.dualTensorIhom (K'.X i)) := by
    intro K' hz hf i
    have hihom : ∀ M : B, IsZero M → ∀ N : B, IsZero ((ihom M).obj N) := by
      intro M hM N
      rw [IsZero.iff_id_eq_zero]
      apply MonoidalClosed.uncurry_injective
      exact ((tensorRight _).map_isZero hM).eq_of_src _ _
    have hzero : ∀ M : B, IsZero M → IsIso (TauCeti.dualTensorIhom M) := by
      intro M hM
      rw [NatTrans.isIso_iff_isIso_app]
      intro Z
      have hs : IsZero (((ihom M).obj (𝟙_ B)) ⊗ Z) :=
        (tensorRight Z).map_isZero (hihom M hM _)
      have ht : IsZero ((ihom M).obj Z) := hihom M hM Z
      have e : (TauCeti.dualTensorIhom M).app Z = (hs.iso ht).hom := hs.eq_of_src _ _
      rw [e]
      infer_instance
    by_cases h : i < a ∨ b < i
    · exact hzero _ (hz i h)
    · push Not at h
      exact isIso_dualTensorIhom_of_isFiniteLocallyFree T _ (hf i h.1 h.2)
  have hflatOf : ∀ {X Y : B}, ExactPairing X Y → Flat T X := by
    intro X Y p
    have adj₁ := tensorLeftAdjunction X Y
    have adj₂ := @tensorLeftAdjunction _ _ _ Y X
      (CategoryTheory.BraidedCategory.exactPairing_swap X Y)
    have := adj₁.isRightAdjoint
    have := adj₂.isLeftAdjoint
    exact ⟨inferInstance, inferInstance⟩
  have hpairOf : ∀ (K' : CochainComplex B ℤ)
      (hz : ∀ i, i < a ∨ b < i → IsZero (K'.X i))
      (hf : ∀ i, a ≤ i → i ≤ b →
        SheafOfModules.isFiniteLocallyFree (ringCatSheaf T) (K'.X i)) (i : ℤ),
      ExactPairing ((ihom (K'.X i)).obj (𝟙_ B)) (K'.X i) := by
    intro K' hz hf i
    have := hdualOf K' hz hf i
    exact TauCeti.exactPairingOfIsIsoDualTensorIhom
  have hKfOf : ∀ (K' : CochainComplex B ℤ)
      (hz : ∀ i, i < a ∨ b < i → IsZero (K'.X i))
      (hf : ∀ i, a ≤ i → i ≤ b →
        SheafOfModules.isFiniteLocallyFree (ringCatSheaf T) (K'.X i)) (i : ℤ),
      Flat T (K'.X i) := by
    intro K' hz hf i
    exact @hflatOf _ _ (@CategoryTheory.BraidedCategory.exactPairing_swap _ _ _ _
      _ _ (hpairOf K' hz hf i))
  have hFlatIsoOf : ∀ {X Y : B}, (X ≅ Y) → Flat T X → Flat T Y := by
    intro X Y e hX
    let η : tensorLeft X ≅ tensorLeft Y :=
      NatIso.ofComponents (fun Z => whiskerRightIso e Z)
        (fun f => by simp [whisker_exchange])
    have h₁ : PreservesFiniteLimits (tensorLeft X) := hX.1
    have h₂ : PreservesFiniteColimits (tensorLeft X) := hX.2
    exact ⟨preservesFiniteLimits_of_natIso η, preservesFiniteColimits_of_natIso η⟩
  have hDfOf : ∀ (K' : CochainComplex B ℤ)
      (hz : ∀ i, i < a ∨ b < i → IsZero (K'.X i))
      (hf : ∀ i, a ≤ i → i ≤ b →
        SheafOfModules.isFiniteLocallyFree (ringCatSheaf T) (K'.X i)) (i : ℤ),
      Flat T (((sheafCochainDual T).obj (Opposite.op K')).X i) := by
    intro K' hz hf i
    have eD : ((sheafCochainDual T).obj (Opposite.op K')).X i ≅
        (ihom (K'.X (-i))).obj (𝟙_ B) :=
      CochainComplex.scaleDifferentialXIso _ (fun j ↦ (j + 1).negOnePow) i
    exact hFlatIsoOf eD.symm (hflatOf (hpairOf K' hz hf (-i)))
  have hihomOf : ∀ (M : B), IsZero M → ∀ N : B, IsZero ((ihom M).obj N) := by
    intro M hM N
    rw [IsZero.iff_id_eq_zero]
    apply MonoidalClosed.uncurry_injective
    exact ((tensorRight _).map_isZero hM).eq_of_src _ _
  have hKkOf : ∀ (K' : CochainComplex B ℤ)
      (hz : ∀ i, i < a ∨ b < i → IsZero (K'.X i))
      (hf : ∀ i, a ≤ i → i ≤ b →
        SheafOfModules.isFiniteLocallyFree (ringCatSheaf T) (K'.X i)),
      K'.IsKFlat := by
    intro K' hz hf
    exact FlatKResolution.bounded_above_flat T K' b (fun i hi => hz i (Or.inr hi))
      (hKfOf K' hz hf)
  have hDkOf : ∀ (K' : CochainComplex B ℤ)
      (hz : ∀ i, i < a ∨ b < i → IsZero (K'.X i))
      (hf : ∀ i, a ≤ i → i ≤ b →
        SheafOfModules.isFiniteLocallyFree (ringCatSheaf T) (K'.X i)),
      ((sheafCochainDual T).obj (Opposite.op K')).IsKFlat := by
    intro K' hz hf
    have eD : ∀ i, ((sheafCochainDual T).obj (Opposite.op K')).X i ≅
        (ihom (K'.X (-i))).obj (𝟙_ B) :=
      fun i => CochainComplex.scaleDifferentialXIso _ (fun j ↦ (j + 1).negOnePow) i
    exact FlatKResolution.bounded_above_flat T _ (-a)
      (fun i hi => (hihomOf _ (hz (-i) (Or.inl (by omega))) _).of_iso (eD i))
      (hDfOf K' hz hf)
  exact ⟨hdualOf K' hz hf, hKfOf K' hz hf, hDfOf K' hz hf, hKkOf K' hz hf, hDkOf K' hz hf⟩


private theorem derivedPairingData
    {D : Type u} [SmallCategory D] {K : GrothendieckTopology D}
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify K AddCommGrpCat.{u}] [K.WEqualsLocallyBijective AddCommGrpCat.{u}]
    (T : Sheaf K CommRingCat.{u})
    [HasDerivedCategory.{u} (SheafOfModules.{u} (ringCatSheaf T))]
    (a b : ℤ) :
  let B := SheafOfModules.{u} (ringCatSheaf T)
  letI := derived_monoidal_structure T
  letI := (derivedSheafMonoidalClosed T).some
  let HCat := HomotopyCategory B (ComplexShape.up ℤ)
  let PP : ObjectProperty HCat := fun Z =>
    CochainComplex.IsKFlat Z.as ∧ ∀ n, Flat T (Z.as.X n)
  let q := HomotopyCategory.quotient B (ComplexShape.up ℤ)
  let Pc := PP.inverseImage q
  let qp : Pc.FullSubcategory ⥤ PP.FullSubcategory :=
    PP.lift (Pc.ι ⋙ q) (fun Z => Z.property)
  let W := (HomologicalComplex.quasiIso B (ComplexShape.up ℤ)).inverseImage Pc.ι
  let L : Pc.FullSubcategory ⥤ DerivedCategory B := qp ⋙ (PP.ι ⋙ DerivedCategory.Qh)
  letI : Pc.IsMonoidal := flat_kflat_monoidal_closure T
  letI : W.IsMonoidal := flat_kflat_quasi_isomorphisms_monoidal T
  letI : L.IsLocalization W := flatCochainLocalization T
  letI : L.Monoidal :=
    (show (Localization.Monoidal.toMonoidalCategory L W (Iso.refl _)).Monoidal from
      inferInstance)
  -- dual-tensor invertibility for all terms of a bounded FLF complex over T
  let hdualOf : ∀ (K' : CochainComplex B ℤ)
      (hz : ∀ i, i < a ∨ b < i → IsZero (K'.X i))
      (hf : ∀ i, a ≤ i → i ≤ b →
        SheafOfModules.isFiniteLocallyFree (ringCatSheaf T) (K'.X i)) (i : ℤ),
      IsIso (TauCeti.dualTensorIhom (K'.X i)) :=
    fun K' hz hf => (boundedFLFData T a b K' hz hf).1
  let hKfOf : ∀ (K' : CochainComplex B ℤ)
      (hz : ∀ i, i < a ∨ b < i → IsZero (K'.X i))
      (hf : ∀ i, a ≤ i → i ≤ b →
        SheafOfModules.isFiniteLocallyFree (ringCatSheaf T) (K'.X i)) (i : ℤ),
      Flat T (K'.X i) :=
    fun K' hz hf => (boundedFLFData T a b K' hz hf).2.1
  let hDfOf : ∀ (K' : CochainComplex B ℤ)
      (hz : ∀ i, i < a ∨ b < i → IsZero (K'.X i))
      (hf : ∀ i, a ≤ i → i ≤ b →
        SheafOfModules.isFiniteLocallyFree (ringCatSheaf T) (K'.X i)) (i : ℤ),
      Flat T (((sheafCochainDual T).obj (Opposite.op K')).X i) :=
    fun K' hz hf => (boundedFLFData T a b K' hz hf).2.2.1
  let hKkOf : ∀ (K' : CochainComplex B ℤ)
      (hz : ∀ i, i < a ∨ b < i → IsZero (K'.X i))
      (hf : ∀ i, a ≤ i → i ≤ b →
        SheafOfModules.isFiniteLocallyFree (ringCatSheaf T) (K'.X i)),
      K'.IsKFlat :=
    fun K' hz hf => (boundedFLFData T a b K' hz hf).2.2.2.1
  let hDkOf : ∀ (K' : CochainComplex B ℤ)
      (hz : ∀ i, i < a ∨ b < i → IsZero (K'.X i))
      (hf : ∀ i, a ≤ i → i ≤ b →
        SheafOfModules.isFiniteLocallyFree (ringCatSheaf T) (K'.X i)),
      ((sheafCochainDual T).obj (Opposite.op K')).IsKFlat :=
    fun K' hz hf => (boundedFLFData T a b K' hz hf).2.2.2.2
  let KcOf : ∀ (K' : CochainComplex B ℤ)
      (hz : ∀ i, i < a ∨ b < i → IsZero (K'.X i))
      (hf : ∀ i, a ≤ i → i ≤ b →
        SheafOfModules.isFiniteLocallyFree (ringCatSheaf T) (K'.X i)),
      Pc.FullSubcategory := fun K' hz hf =>
    ⟨K', ⟨hKkOf K' hz hf, hKfOf K' hz hf⟩⟩
  let DcOf : ∀ (K' : CochainComplex B ℤ)
      (hz : ∀ i, i < a ∨ b < i → IsZero (K'.X i))
      (hf : ∀ i, a ≤ i → i ≤ b →
        SheafOfModules.isFiniteLocallyFree (ringCatSheaf T) (K'.X i)),
      Pc.FullSubcategory := fun K' hz hf =>
    ⟨(sheafCochainDual T).obj (Opposite.op K'), ⟨hDkOf K' hz hf, hDfOf K' hz hf⟩⟩
  -- per-complex data: evaluation map, derived pairing, comparison iso
  ∀ (K' : CochainComplex B ℤ)
      (hz : ∀ i, i < a ∨ b < i → IsZero (K'.X i))
      (hf : ∀ i, a ≤ i → i ≤ b →
        SheafOfModules.isFiniteLocallyFree (ringCatSheaf T) (K'.X i)),
      ∃ (eval : HomologicalComplex.tensorObj K'
          ((sheafCochainDual T).obj (Opposite.op K')) ⟶
          HomologicalComplex.tensorUnit B (ComplexShape.up ℤ))
        (hp : ExactPairing
          (DerivedCategory.Q.obj ((sheafCochainDual T).obj (Opposite.op K')))
          (DerivedCategory.Q.obj K'))
        (φ : ((MonoidalClosed.internalHom.flip).obj (𝟙_ (DerivedCategory B))).obj
            (Opposite.op (DerivedCategory.Q.obj K')) ≅
          DerivedCategory.Q.obj ((sheafCochainDual T).obj (Opposite.op K'))),
        (∀ i, HomologicalComplex.ιTensorObj K'
            ((sheafCochainDual T).obj (Opposite.op K')) i (-i) 0 (add_neg_cancel i) ≫
            eval.f 0 ≫
            (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (𝟙_ B)).hom =
          ((-1 : ℤ) ^ i.natAbs) • ((𝟙 (K'.X i) ⊗ₘ
            ((CochainComplex.scaleDifferentialXIso _ (fun j ↦ (j + 1).negOnePow) (-i)) ≪≫
              (((MonoidalClosed.internalHom.flip).obj (𝟙_ B)).mapIso
                (eqToIso (congrArg K'.X (Int.neg_neg i))).op).symm).hom) ≫
            (CategoryTheory.ihom.ev (K'.X i)).app (𝟙_ B))) ∧
        @ExactPairing.evaluation _ _ _
          (DerivedCategory.Q.obj ((sheafCochainDual T).obj (Opposite.op K')))
          (DerivedCategory.Q.obj K') hp =
          (DerivedCategory.Q.obj K') ◁
              ((DerivedCategory.quotientCompQhIso B).app
                ((sheafCochainDual T).obj (Opposite.op K'))).symm.hom ≫
            ((DerivedCategory.quotientCompQhIso B).app K').symm.hom ▷
              L.obj (DcOf K' hz hf) ≫
            (Functor.LaxMonoidal.μ L (KcOf K' hz hf) (DcOf K' hz hf) ≫
              L.map (Pc.homMk eval) ≫ Functor.OplaxMonoidal.η L) ∧
        (DerivedCategory.Q.obj K') ◁ φ.hom ≫
          @ExactPairing.evaluation _ _ _
            (DerivedCategory.Q.obj ((sheafCochainDual T).obj (Opposite.op K')))
            (DerivedCategory.Q.obj K') hp =
          (CategoryTheory.ihom.ev (DerivedCategory.Q.obj K')).app
            (𝟙_ (DerivedCategory B)) := by
  intro B HCat PP q Pc qp W L hdualOf hKfOf hDfOf hKkOf hDkOf KcOf DcOf
  letI := derived_monoidal_structure T
  letI := (derivedSheafMonoidalClosed T).some
  letI : Pc.IsMonoidal := flat_kflat_monoidal_closure T
  letI : W.IsMonoidal := flat_kflat_quasi_isomorphisms_monoidal T
  letI : L.IsLocalization W := flatCochainLocalization T
  letI : L.Monoidal :=
    (show (Localization.Monoidal.toMonoidalCategory L W (Iso.refl _)).Monoidal from
      inferInstance)
  intro K' hz hf
  obtain ⟨eval, heval⟩ := boundedCochainDual_evaluationMap T K'
  obtain ⟨coeval, hcoeval⟩ := boundedCochainDual_coevaluationMap T K' a b hz
    (fun i _ _ => hdualOf K' hz hf i)
  obtain ⟨p, hp_eval, hp_coeval⟩ :=
    boundedCochainDual_exactPairing_of_maps T K' a b hz
      (fun i _ _ => hdualOf K' hz hf i) eval coeval ⟨by
        intro i hi hib
        have h := heval i
        haveI : IsIso (TauCeti.dualTensorIhom (K'.X i)) := hdualOf K' hz hf i
        rw [← TauCeti.exactPairingOfIsIsoDualTensorIhom_evaluation] at h
        exact h, hcoeval⟩
  let Kc : Pc.FullSubcategory := KcOf K' hz hf
  let Dc : Pc.FullSubcategory := DcOf K' hz hf
  letI : ExactPairing Dc Kc := {
    coevaluation' := Pc.homMk coeval
    evaluation' := Pc.homMk eval
    coevaluation_evaluation' := by
      apply ObjectProperty.hom_ext
      rw [← hp_coeval, ← hp_eval]
      exact p.coevaluation_evaluation'
    evaluation_coevaluation' := by
      apply ObjectProperty.hom_ext
      rw [← hp_coeval, ← hp_eval]
      exact p.evaluation_coevaluation' }
  letI : ExactPairing (L.obj Dc) (L.obj Kc) := L.mapExactPairing Dc Kc
  let eD : L.obj Dc ≅ DerivedCategory.Q.obj
      ((sheafCochainDual T).obj (Opposite.op K')) :=
    (DerivedCategory.quotientCompQhIso B).app _
  let eK : L.obj Kc ≅ DerivedCategory.Q.obj K' :=
    (DerivedCategory.quotientCompQhIso B).app _
  letI : ExactPairing
      (DerivedCategory.Q.obj ((sheafCochainDual T).obj (Opposite.op K')))
      (DerivedCategory.Q.obj K') :=
    exactPairingCongr eD.symm eK.symm
  refine ⟨eval, inferInstance,
    (TauCeti.ihomIsoTensorLeft _ _).app (𝟙_ (DerivedCategory B)) ≪≫
      ρ_ (DerivedCategory.Q.obj ((sheafCochainDual T).obj (Opposite.op K'))),
    ?_, ?_, ?_⟩
  · intro i
    exact heval i
  · rw [TauCeti.exactPairingCongr_evaluation,
      CategoryTheory.Functor.mapExactPairing_evaluation]
    rfl
  ·
    have hcoh : ((DerivedCategory.Q.obj K') ◁
          (ρ_ (DerivedCategory.Q.obj ((sheafCochainDual T).obj (Opposite.op K')))).hom) ≫
        @ExactPairing.evaluation _ _ _
          (DerivedCategory.Q.obj ((sheafCochainDual T).obj (Opposite.op K')))
          (DerivedCategory.Q.obj K') inferInstance =
        (α_ (DerivedCategory.Q.obj K')
          (DerivedCategory.Q.obj ((sheafCochainDual T).obj (Opposite.op K')))
          (𝟙_ (DerivedCategory B))).inv ≫
          (@ExactPairing.evaluation _ _ _
            (DerivedCategory.Q.obj ((sheafCochainDual T).obj (Opposite.op K')))
            (DerivedCategory.Q.obj K') inferInstance ▷
            (𝟙_ (DerivedCategory B))) ≫
          (λ_ (𝟙_ (DerivedCategory B))).hom := by
      monoidal
    erw [CategoryTheory.Iso.trans_hom]
    rw [MonoidalCategory.whiskerLeft_comp]
    erw [CategoryTheory.Category.assoc, hcoh]
    exact TauCeti.whiskerLeft_ihomIsoTensorLeft_hom_app_comp_evaluation _

private theorem derivedEvalNatOf
    {D : Type u} [SmallCategory D] {K : GrothendieckTopology D}
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify K AddCommGrpCat.{u}] [K.WEqualsLocallyBijective AddCommGrpCat.{u}]
    (T : Sheaf K CommRingCat.{u})
    [HasDerivedCategory.{u} (SheafOfModules.{u} (ringCatSheaf T))]
    (a b : ℤ) :
  let B := SheafOfModules.{u} (ringCatSheaf T)
  letI := derived_monoidal_structure T
  letI := (derivedSheafMonoidalClosed T).some
  let HCat := HomotopyCategory B (ComplexShape.up ℤ)
  let PP : ObjectProperty HCat := fun Z =>
    CochainComplex.IsKFlat Z.as ∧ ∀ n, Flat T (Z.as.X n)
  let q := HomotopyCategory.quotient B (ComplexShape.up ℤ)
  let Pc := PP.inverseImage q
  let qp : Pc.FullSubcategory ⥤ PP.FullSubcategory :=
    PP.lift (Pc.ι ⋙ q) (fun Z => Z.property)
  let W := (HomologicalComplex.quasiIso B (ComplexShape.up ℤ)).inverseImage Pc.ι
  let L : Pc.FullSubcategory ⥤ DerivedCategory B := qp ⋙ (PP.ι ⋙ DerivedCategory.Qh)
  letI : Pc.IsMonoidal := flat_kflat_monoidal_closure T
  letI : W.IsMonoidal := flat_kflat_quasi_isomorphisms_monoidal T
  letI : L.IsLocalization W := flatCochainLocalization T
  letI : L.Monoidal :=
    (show (Localization.Monoidal.toMonoidalCategory L W (Iso.refl _)).Monoidal from
      inferInstance)
  -- dual-tensor invertibility for all terms of a bounded FLF complex over T
  let hdualOf : ∀ (K' : CochainComplex B ℤ)
      (hz : ∀ i, i < a ∨ b < i → IsZero (K'.X i))
      (hf : ∀ i, a ≤ i → i ≤ b →
        SheafOfModules.isFiniteLocallyFree (ringCatSheaf T) (K'.X i)) (i : ℤ),
      IsIso (TauCeti.dualTensorIhom (K'.X i)) :=
    fun K' hz hf => (boundedFLFData T a b K' hz hf).1
  let hKfOf : ∀ (K' : CochainComplex B ℤ)
      (hz : ∀ i, i < a ∨ b < i → IsZero (K'.X i))
      (hf : ∀ i, a ≤ i → i ≤ b →
        SheafOfModules.isFiniteLocallyFree (ringCatSheaf T) (K'.X i)) (i : ℤ),
      Flat T (K'.X i) :=
    fun K' hz hf => (boundedFLFData T a b K' hz hf).2.1
  let hDfOf : ∀ (K' : CochainComplex B ℤ)
      (hz : ∀ i, i < a ∨ b < i → IsZero (K'.X i))
      (hf : ∀ i, a ≤ i → i ≤ b →
        SheafOfModules.isFiniteLocallyFree (ringCatSheaf T) (K'.X i)) (i : ℤ),
      Flat T (((sheafCochainDual T).obj (Opposite.op K')).X i) :=
    fun K' hz hf => (boundedFLFData T a b K' hz hf).2.2.1
  let hKkOf : ∀ (K' : CochainComplex B ℤ)
      (hz : ∀ i, i < a ∨ b < i → IsZero (K'.X i))
      (hf : ∀ i, a ≤ i → i ≤ b →
        SheafOfModules.isFiniteLocallyFree (ringCatSheaf T) (K'.X i)),
      K'.IsKFlat :=
    fun K' hz hf => (boundedFLFData T a b K' hz hf).2.2.2.1
  let hDkOf : ∀ (K' : CochainComplex B ℤ)
      (hz : ∀ i, i < a ∨ b < i → IsZero (K'.X i))
      (hf : ∀ i, a ≤ i → i ≤ b →
        SheafOfModules.isFiniteLocallyFree (ringCatSheaf T) (K'.X i)),
      ((sheafCochainDual T).obj (Opposite.op K')).IsKFlat :=
    fun K' hz hf => (boundedFLFData T a b K' hz hf).2.2.2.2
  let KcOf : ∀ (K' : CochainComplex B ℤ)
      (hz : ∀ i, i < a ∨ b < i → IsZero (K'.X i))
      (hf : ∀ i, a ≤ i → i ≤ b →
        SheafOfModules.isFiniteLocallyFree (ringCatSheaf T) (K'.X i)),
      Pc.FullSubcategory := fun K' hz hf =>
    ⟨K', ⟨hKkOf K' hz hf, hKfOf K' hz hf⟩⟩
  let DcOf : ∀ (K' : CochainComplex B ℤ)
      (hz : ∀ i, i < a ∨ b < i → IsZero (K'.X i))
      (hf : ∀ i, a ≤ i → i ≤ b →
        SheafOfModules.isFiniteLocallyFree (ringCatSheaf T) (K'.X i)),
      Pc.FullSubcategory := fun K' hz hf =>
    ⟨(sheafCochainDual T).obj (Opposite.op K'), ⟨hDkOf K' hz hf, hDfOf K' hz hf⟩⟩
  -- per-complex data: evaluation map, derived pairing, comparison iso
  let hex := derivedPairingData T a b
  let evalOf : ∀ (K' : CochainComplex B ℤ)
      (hz : ∀ i, i < a ∨ b < i → IsZero (K'.X i))
      (hf : ∀ i, a ≤ i → i ≤ b →
        SheafOfModules.isFiniteLocallyFree (ringCatSheaf T) (K'.X i)),
      HomologicalComplex.tensorObj K'
          ((sheafCochainDual T).obj (Opposite.op K')) ⟶
        HomologicalComplex.tensorUnit B (ComplexShape.up ℤ) :=
    fun K' hz hf => Classical.choose (hex K' hz hf)
  let hpOf : ∀ (K' : CochainComplex B ℤ)
      (hz : ∀ i, i < a ∨ b < i → IsZero (K'.X i))
      (hf : ∀ i, a ≤ i → i ≤ b →
        SheafOfModules.isFiniteLocallyFree (ringCatSheaf T) (K'.X i)),
      ExactPairing
        (DerivedCategory.Q.obj ((sheafCochainDual T).obj (Opposite.op K')))
        (DerivedCategory.Q.obj K') :=
    fun K' hz hf => Classical.choose (Classical.choose_spec (hex K' hz hf))
  let φOf : ∀ (K' : CochainComplex B ℤ)
      (hz : ∀ i, i < a ∨ b < i → IsZero (K'.X i))
      (hf : ∀ i, a ≤ i → i ≤ b →
        SheafOfModules.isFiniteLocallyFree (ringCatSheaf T) (K'.X i)),
      ((MonoidalClosed.internalHom.flip).obj (𝟙_ (DerivedCategory B))).obj
          (Opposite.op (DerivedCategory.Q.obj K')) ≅
        DerivedCategory.Q.obj ((sheafCochainDual T).obj (Opposite.op K')) :=
    fun K' hz hf => Classical.choose
      (Classical.choose_spec (Classical.choose_spec (hex K' hz hf)))
  let hspec : ∀ (K' : CochainComplex B ℤ)
      (hz : ∀ i, i < a ∨ b < i → IsZero (K'.X i))
      (hf : ∀ i, a ≤ i → i ≤ b →
        SheafOfModules.isFiniteLocallyFree (ringCatSheaf T) (K'.X i)),
      (∀ i, HomologicalComplex.ιTensorObj K'
          ((sheafCochainDual T).obj (Opposite.op K')) i (-i) 0 (add_neg_cancel i) ≫
          (evalOf K' hz hf).f 0 ≫
          (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (𝟙_ B)).hom =
        ((-1 : ℤ) ^ i.natAbs) • ((𝟙 (K'.X i) ⊗ₘ
          ((CochainComplex.scaleDifferentialXIso _ (fun j ↦ (j + 1).negOnePow) (-i)) ≪≫
            (((MonoidalClosed.internalHom.flip).obj (𝟙_ B)).mapIso
              (eqToIso (congrArg K'.X (Int.neg_neg i))).op).symm).hom) ≫
          (CategoryTheory.ihom.ev (K'.X i)).app (𝟙_ B))) ∧
      @ExactPairing.evaluation _ _ _
        (DerivedCategory.Q.obj ((sheafCochainDual T).obj (Opposite.op K')))
        (DerivedCategory.Q.obj K') (hpOf K' hz hf) =
        (DerivedCategory.Q.obj K') ◁
            ((DerivedCategory.quotientCompQhIso B).app
              ((sheafCochainDual T).obj (Opposite.op K'))).symm.hom ≫
          ((DerivedCategory.quotientCompQhIso B).app K').symm.hom ▷
            L.obj (DcOf K' hz hf) ≫
          (Functor.LaxMonoidal.μ L (KcOf K' hz hf) (DcOf K' hz hf) ≫
            L.map (Pc.homMk (evalOf K' hz hf)) ≫ Functor.OplaxMonoidal.η L) ∧
      (DerivedCategory.Q.obj K') ◁ (φOf K' hz hf).hom ≫
        @ExactPairing.evaluation _ _ _
          (DerivedCategory.Q.obj ((sheafCochainDual T).obj (Opposite.op K')))
          (DerivedCategory.Q.obj K') (hpOf K' hz hf) =
        (CategoryTheory.ihom.ev (DerivedCategory.Q.obj K')).app
          (𝟙_ (DerivedCategory B)) :=
    fun K' hz hf => Classical.choose_spec
      (Classical.choose_spec (Classical.choose_spec (hex K' hz hf)))
  let eKnat : ∀ {K₁' K₂' : CochainComplex B ℤ} (f' : K₂' ⟶ K₁'),
      DerivedCategory.Q.map f' ≫ (DerivedCategory.quotientCompQhIso B).inv.app K₁' =
        (DerivedCategory.quotientCompQhIso B).inv.app K₂' ≫
          DerivedCategory.Qh.map ((HomotopyCategory.quotient B
            (ComplexShape.up ℤ)).map f') :=
    fun f' => DerivedCategory.quotientCompQhIso_inv_naturality f'
  ∀ {K₁' K₂' : CochainComplex B ℤ} (f' : K₂' ⟶ K₁')
      (hz1 : ∀ i, i < a ∨ b < i → IsZero (K₁'.X i))
      (hf1 : ∀ i, a ≤ i → i ≤ b →
        SheafOfModules.isFiniteLocallyFree (ringCatSheaf T) (K₁'.X i))
      (hz2 : ∀ i, i < a ∨ b < i → IsZero (K₂'.X i))
      (hf2 : ∀ i, a ≤ i → i ≤ b →
        SheafOfModules.isFiniteLocallyFree (ringCatSheaf T) (K₂'.X i)),
      (DerivedCategory.Q.map f' ▷
          DerivedCategory.Q.obj ((sheafCochainDual T).obj (Opposite.op K₁'))) ≫
        @ExactPairing.evaluation _ _ _
          (DerivedCategory.Q.obj ((sheafCochainDual T).obj (Opposite.op K₁')))
          (DerivedCategory.Q.obj K₁') (hpOf K₁' hz1 hf1) =
      (DerivedCategory.Q.obj K₂' ◁
          DerivedCategory.Q.map ((sheafCochainDual T).map (Opposite.op f'))) ≫
        @ExactPairing.evaluation _ _ _
          (DerivedCategory.Q.obj ((sheafCochainDual T).obj (Opposite.op K₂')))
          (DerivedCategory.Q.obj K₂') (hpOf K₂' hz2 hf2) := by
  intro B HCat PP q Pc qp W L hdualOf hKfOf hDfOf hKkOf hDkOf KcOf DcOf hex evalOf hpOf φOf hspec eKnat
  letI := derived_monoidal_structure T
  letI := (derivedSheafMonoidalClosed T).some
  letI : Pc.IsMonoidal := flat_kflat_monoidal_closure T
  letI : W.IsMonoidal := flat_kflat_quasi_isomorphisms_monoidal T
  letI : L.IsLocalization W := flatCochainLocalization T
  letI : L.Monoidal :=
    (show (Localization.Monoidal.toMonoidalCategory L W (Iso.refl _)).Monoidal from
      inferInstance)
  have hdIsoNat : ∀ {K₁ K₂ : CochainComplex (SheafOfModules.{u} (ringCatSheaf T)) ℤ}
      (f : K₂ ⟶ K₁) (i : ℤ),
      let dual := (MonoidalClosed.internalHom.flip).obj
        (𝟙_ (SheafOfModules.{u} (ringCatSheaf T)))
      let dIsoOf (K : CochainComplex (SheafOfModules.{u} (ringCatSheaf T)) ℤ) (i : ℤ) :
          ((sheafCochainDual T).obj (Opposite.op K)).X (-i) ≅ dual.obj (Opposite.op (K.X i)) :=
        CochainComplex.scaleDifferentialXIso _ (fun j ↦ (j + 1).negOnePow) (-i) ≪≫
          (dual.mapIso (eqToIso (congrArg K.X (Int.neg_neg i))).op).symm
      ((sheafCochainDual T).map (Opposite.op f)).f (-i) ≫ (dIsoOf K₂ i).hom =
        (dIsoOf K₁ i).hom ≫ (MonoidalClosed.pre (f.f i)).app
          (𝟙_ (SheafOfModules.{u} (ringCatSheaf T))) := sheafCochainDual_map_degree T
  intro K₁' K₂' f' hz1 hf1 hz2 hf2
  let fc : KcOf K₂' hz2 hf2 ⟶ KcOf K₁' hz1 hf1 := Pc.homMk f'
  let gc : DcOf K₁' hz1 hf1 ⟶ DcOf K₂' hz2 hf2 :=
    Pc.homMk ((sheafCochainDual T).map (Opposite.op f'))
  let ev₁ : KcOf K₁' hz1 hf1 ⊗ DcOf K₁' hz1 hf1 ⟶ 𝟙_ Pc.FullSubcategory :=
    Pc.homMk (evalOf K₁' hz1 hf1)
  let ev₂ : KcOf K₂' hz2 hf2 ⊗ DcOf K₂' hz2 hf2 ⟶ 𝟙_ Pc.FullSubcategory :=
    Pc.homMk (evalOf K₂' hz2 hf2)
  have heval : fc ▷ DcOf K₁' hz1 hf1 ≫ ev₁ =
      KcOf K₂' hz2 hf2 ◁ gc ≫ ev₂ := by
    rw [ObjectProperty.whiskerRight_def, ObjectProperty.whiskerLeft_def]
    apply ObjectProperty.hom_ext
    change (f' ▷ (sheafCochainDual T).obj (Opposite.op K₁')) ≫ evalOf K₁' hz1 hf1 =
      K₂' ◁ (sheafCochainDual T).map (Opposite.op f') ≫ evalOf K₂' hz2 hf2
    simpa only [tensorHom_id, id_tensorHom] using
      (evalNatOf T a b evalOf (fun K' hz hf => (hspec K' hz hf).1) hdIsoNat
        f' hz1 hf1 hz2 hf2)
  have hF : DerivedCategory.Q.map f' ≫
      (DerivedCategory.quotientCompQhIso B).inv.app K₁' =
      (DerivedCategory.quotientCompQhIso B).inv.app K₂' ≫ L.map fc := by
    exact eKnat f'
  have hG : DerivedCategory.Q.map ((sheafCochainDual T).map (Opposite.op f')) ≫
      (DerivedCategory.quotientCompQhIso B).inv.app ((sheafCochainDual T).obj (Opposite.op K₂')) =
      (DerivedCategory.quotientCompQhIso B).inv.app ((sheafCochainDual T).obj (Opposite.op K₁')) ≫ L.map gc := by
    exact eKnat _
  rw [(hspec K₁' hz1 hf1).2.1, (hspec K₂' hz2 hf2).2.1]
  exact evalPairingNatural L fc gc ev₁ ev₂ heval
    ((DerivedCategory.quotientCompQhIso B).inv.app K₁')
    ((DerivedCategory.quotientCompQhIso B).inv.app K₂')
    ((DerivedCategory.quotientCompQhIso B).inv.app ((sheafCochainDual T).obj (Opposite.op K₁')))
    ((DerivedCategory.quotientCompQhIso B).inv.app ((sheafCochainDual T).obj (Opposite.op K₂')))
    (DerivedCategory.Q.map f')
    (DerivedCategory.Q.map ((sheafCochainDual T).map (Opposite.op f')))
    (Functor.OplaxMonoidal.η L) hF hG

/-- After degreewise module pullback, the derived internal dual of a bounded finite locally
free complex is naturally computed by its signed termwise dual. -/
@[blueprint "derived_dual_after_module_pullback_degreewise_dual"]
theorem finiteLocallyFree_degreewisePullbackDerivedDual
    {C D : Type u} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify K AddCommGrpCat.{u}] [K.WEqualsLocallyBijective AddCommGrpCat.{u}]
    (R : Sheaf J CommRingCat.{u}) (T : Sheaf K CommRingCat.{u})
    [HasDerivedCategory.{u} (SheafOfModules.{u} (ringCatSheaf R))]
    [HasDerivedCategory.{u} (SheafOfModules.{u} (ringCatSheaf T))]
    (v : Sheaf.RingedToposMorphism R T) (a b : ℤ) :
    let A := SheafOfModules.{u} (ringCatSheaf R)
    let B := SheafOfModules.{u} (ringCatSheaf T)
    let P : ObjectProperty (CochainComplex A ℤ) := fun L =>
      (∀ i, i < a ∨ b < i → IsZero (L.X i)) ∧
        ∀ i, a ≤ i → i ≤ b → SheafOfModules.isFiniteLocallyFree (ringCatSheaf R) (L.X i)
    letI := (Sheaf.modulePullback_preserves_kflat_and_quasi_iso R T v).choose
    letI := derived_monoidal_structure T
    letI := (derivedSheafMonoidalClosed T).some
    let RHom : (DerivedCategory B)ᵒᵖ ⥤ DerivedCategory B :=
      (MonoidalClosed.internalHom.flip).obj (𝟙_ _)
    Nonempty
      (((P.ι ⋙ (Sheaf.modulePullback R T v).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
          DerivedCategory.Q).op ⋙ RHom) ≅
        (P.ι ⋙ (Sheaf.modulePullback R T v).mapHomologicalComplex (ComplexShape.up ℤ)).op ⋙
          sheafCochainDual T ⋙ DerivedCategory.Q) := by
  haveI : ∀ X : C, HasWeakSheafify (J.over X) AddCommGrpCat.{u} :=
    fun X => inferInstance
  haveI : ∀ X : C, (J.over X).WEqualsLocallyBijective AddCommGrpCat.{u} :=
    fun X => inferInstance
  haveI : ∀ X : D, HasWeakSheafify (K.over X) AddCommGrpCat.{u} :=
    fun X => inferInstance
  haveI : ∀ X : D, (K.over X).WEqualsLocallyBijective AddCommGrpCat.{u} :=
    fun X => inferInstance
  haveI : HasSheafify J AddCommGrpCat.{u} := inferInstance
  haveI : HasSheafify K AddCommGrpCat.{u} := inferInstance
  haveI : HasSheafify J (Type u) := inferInstance
  haveI : HasSheafify K (Type u) := inferInstance
  haveI : ∀ X : C, HasSheafify (J.over X) AddCommGrpCat.{u} :=
    fun X => inferInstance
  haveI : ∀ X : D, HasSheafify (K.over X) AddCommGrpCat.{u} :=
    fun X => inferInstance
  have hFLF := hFLFOf R T v
  have huniq : ∀ {C' : Type (u + 1)} [Category.{u, u + 1} C'] [MonoidalCategory C'] {K D Z : C'}
      (p : ExactPairing D K) (u v : Z ⟶ D),
      K ◁ u ≫ @ExactPairing.evaluation C' _ _ D K p =
        K ◁ v ≫ @ExactPairing.evaluation C' _ _ D K p → u = v := huniqOf
  let A := SheafOfModules.{u} (ringCatSheaf R)
  let B := SheafOfModules.{u} (ringCatSheaf T)
  let P : ObjectProperty (CochainComplex A ℤ) := fun L =>
    (∀ i, i < a ∨ b < i → IsZero (L.X i)) ∧
      ∀ i, a ≤ i → i ≤ b → SheafOfModules.isFiniteLocallyFree (ringCatSheaf R) (L.X i)
  letI := (Sheaf.modulePullback_preserves_kflat_and_quasi_iso R T v).choose
  letI := derived_monoidal_structure T
  letI := (derivedSheafMonoidalClosed T).some
  let Pull : CochainComplex A ℤ ⥤ CochainComplex B ℤ :=
    (Sheaf.modulePullback R T v).mapHomologicalComplex (ComplexShape.up ℤ)
  -- per-complex data: evaluation map, derived pairing, comparison iso
  let hex := derivedPairingData T a b
  let evalOf : ∀ (K' : CochainComplex B ℤ)
      (hz : ∀ i, i < a ∨ b < i → IsZero (K'.X i))
      (hf : ∀ i, a ≤ i → i ≤ b →
        SheafOfModules.isFiniteLocallyFree (ringCatSheaf T) (K'.X i)),
      HomologicalComplex.tensorObj K'
          ((sheafCochainDual T).obj (Opposite.op K')) ⟶
        HomologicalComplex.tensorUnit B (ComplexShape.up ℤ) :=
    fun K' hz hf => Classical.choose (hex K' hz hf)
  let hpOf : ∀ (K' : CochainComplex B ℤ)
      (hz : ∀ i, i < a ∨ b < i → IsZero (K'.X i))
      (hf : ∀ i, a ≤ i → i ≤ b →
        SheafOfModules.isFiniteLocallyFree (ringCatSheaf T) (K'.X i)),
      ExactPairing
        (DerivedCategory.Q.obj ((sheafCochainDual T).obj (Opposite.op K')))
        (DerivedCategory.Q.obj K') :=
    fun K' hz hf => Classical.choose (Classical.choose_spec (hex K' hz hf))
  let φOf : ∀ (K' : CochainComplex B ℤ)
      (hz : ∀ i, i < a ∨ b < i → IsZero (K'.X i))
      (hf : ∀ i, a ≤ i → i ≤ b →
        SheafOfModules.isFiniteLocallyFree (ringCatSheaf T) (K'.X i)),
      ((MonoidalClosed.internalHom.flip).obj (𝟙_ (DerivedCategory B))).obj
          (Opposite.op (DerivedCategory.Q.obj K')) ≅
        DerivedCategory.Q.obj ((sheafCochainDual T).obj (Opposite.op K')) :=
    fun K' hz hf => Classical.choose
      (Classical.choose_spec (Classical.choose_spec (hex K' hz hf)))
  let hspec : ∀ (K' : CochainComplex B ℤ)
      (hz : ∀ i, i < a ∨ b < i → IsZero (K'.X i))
      (hf : ∀ i, a ≤ i → i ≤ b →
        SheafOfModules.isFiniteLocallyFree (ringCatSheaf T) (K'.X i)),
      (DerivedCategory.Q.obj K') ◁ (φOf K' hz hf).hom ≫
        @ExactPairing.evaluation _ _ _
          (DerivedCategory.Q.obj ((sheafCochainDual T).obj (Opposite.op K')))
          (DerivedCategory.Q.obj K') (hpOf K' hz hf) =
        (CategoryTheory.ihom.ev (DerivedCategory.Q.obj K')).app
          (𝟙_ (DerivedCategory B)) :=
    fun K' hz hf => (Classical.choose_spec
      (Classical.choose_spec (Classical.choose_spec (hex K' hz hf)))).2.2
  have derivedEvalNat : ∀ {K₁' K₂' : CochainComplex B ℤ} (f' : K₂' ⟶ K₁')
      (hz1 : ∀ i, i < a ∨ b < i → IsZero (K₁'.X i))
      (hf1 : ∀ i, a ≤ i → i ≤ b →
        SheafOfModules.isFiniteLocallyFree (ringCatSheaf T) (K₁'.X i))
      (hz2 : ∀ i, i < a ∨ b < i → IsZero (K₂'.X i))
      (hf2 : ∀ i, a ≤ i → i ≤ b →
        SheafOfModules.isFiniteLocallyFree (ringCatSheaf T) (K₂'.X i)),
      (DerivedCategory.Q.map f' ▷
          DerivedCategory.Q.obj ((sheafCochainDual T).obj (Opposite.op K₁'))) ≫
        @ExactPairing.evaluation _ _ _
          (DerivedCategory.Q.obj ((sheafCochainDual T).obj (Opposite.op K₁')))
          (DerivedCategory.Q.obj K₁') (hpOf K₁' hz1 hf1) =
      (DerivedCategory.Q.obj K₂' ◁
          DerivedCategory.Q.map ((sheafCochainDual T).map (Opposite.op f'))) ≫
        @ExactPairing.evaluation _ _ _
          (DerivedCategory.Q.obj ((sheafCochainDual T).obj (Opposite.op K₂')))
          (DerivedCategory.Q.obj K₂') (hpOf K₂' hz2 hf2) := derivedEvalNatOf T a b
  have hzOf : ∀ (X : P.FullSubcategory) (i : ℤ), i < a ∨ b < i →
      IsZero ((Pull.obj X.obj).X i) :=
    fun X i hi => (Sheaf.modulePullback R T v).map_isZero (X.property.1 i hi)
  have hfOf : ∀ (X : P.FullSubcategory) (i : ℤ), a ≤ i → i ≤ b →
      SheafOfModules.isFiniteLocallyFree (ringCatSheaf T) ((Pull.obj X.obj).X i) :=
    fun X i hi1 hi2 => hFLF _ (X.property.2 i hi1 hi2)
  let F := (P.ι ⋙ Pull ⋙ DerivedCategory.Q).op ⋙
    (MonoidalClosed.internalHom.flip).obj (𝟙_ (DerivedCategory B))
  let G := (P.ι ⋙ Pull).op ⋙ sheafCochainDual T ⋙ DerivedCategory.Q
  let φ : ∀ X, F.obj X ≅ G.obj X := fun X => φOf (Pull.obj X.unop.obj)
    (hzOf X.unop) (hfOf X.unop)
  have hφ : ∀ {X Y} (g : X ⟶ Y), F.map g ≫ (φ Y).hom = (φ X).hom ≫ G.map g := by
    intro X Y g
    exact degreewiseDualNaturality R T v a b hzOf hfOf
      evalOf hpOf φOf hspec derivedEvalNat huniq g
  exact ⟨NatIso.ofComponents φ hφ⟩

end HodgeAtoms
