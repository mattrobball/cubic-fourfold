module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.universal_stable_map_curve_relative_differential_sheaf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.degree_zero_augmentation_steps.generators
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_complex_public.cotangentCochainComplexOfSheafMap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_simplicial_map_public.cotangentSheafGenerator

@[expose] public noncomputable section

open CategoryTheory Opposite HomologicalComplex HodgeAtoms
open TauCeti.SheafOfModules (ringCatSheaf)

universe w

namespace HodgeAtoms.Stack

variable {C : Type w} [SmallCategory C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]

variable {A B : Sheaf J CommRingCat.{w}} (φ : A ⟶ B)
variable [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B))]

local notation "Ω" => Sigma.fst (sheafDifferentialPair φ)
local notation "K₀" => cotangentCochainComplexOfSheafMap φ
set_option quotPrecheck false in
local notation "Kα" => (AlgebraicTopology.alternatingFaceMapComplex _).obj
  (cotangentSimplicialModuleOfSheafMap φ)
set_option quotPrecheck false in
local notation "X₀" => ((AlgebraicTopology.alternatingFaceMapComplex _).obj
  (cotangentSimplicialModuleOfSheafMap φ)).extendXIso ComplexShape.embeddingDownNat
    (show ComplexShape.embeddingDownNat.f 0 = 0 by rfl)
set_option quotPrecheck false in
local notation "X₁" => ((AlgebraicTopology.alternatingFaceMapComplex _).obj
  (cotangentSimplicialModuleOfSheafMap φ)).extendXIso ComplexShape.embeddingDownNat
    (show ComplexShape.embeddingDownNat.f 1 = -1 by rfl)

/-- There is a cochain map to the relative differential sheaf in degree zero carrying
each polynomial generator to its relative differential. -/
@[blueprint "cotangent_degree_zero_augmentation_map_exists"]
theorem cotangentDegreeZeroAugmentation_map_exists :
    ∃ e : K₀ ⟶ (CochainComplex.singleFunctor _ 0).obj Ω,
      ∀ (V : C) (x : B.obj.obj (op V)),
        let e₀ := (((AlgebraicTopology.alternatingFaceMapComplex _).obj
            (cotangentSimplicialModuleOfSheafMap φ)).extendXIso ComplexShape.embeddingDownNat
              (show ComplexShape.embeddingDownNat.f 0 = 0 by rfl)).inv ≫ e.f 0 ≫
          (singleObjXSelf (ComplexShape.up ℤ) 0 Ω).hom
        e₀.val.app (op V) (cotangentSheafGenerator φ 0 V (MvPolynomial.X x)) =
          (sheafDifferentialPair φ).2.d x := by
  have hd : (K₀).d (-1) 0 = (X₁).hom ≫ (Kα).d 1 0 ≫ (X₀).inv :=
    HomologicalComplex.extend_d_eq _ _ _ _
  have hd10 : (Kα).d 1 0 = ∑ i : Fin 2, (-1 : ℤ) ^ (i : ℕ) •
      (cotangentSimplicialModuleOfSheafMap φ).δ i :=
    AlgebraicTopology.AlternatingFaceMapComplex.obj_d_eq _ 0
  have hδ : (Kα).d 1 0 ≫ cotangentDegreeZeroAugmentationMap φ = 0 := by
    rw [hd10, Preadditive.sum_comp, Fin.sum_univ_two, Preadditive.zsmul_comp,
      Preadditive.zsmul_comp, cotangentDegreeZeroAugmentationMap_δ,
      cotangentDegreeZeroAugmentationMap_δ]
    erw [← add_smul]
    simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, add_neg_cancel]
    exact zero_smul _ _
  have hzero : ∀ i, (ComplexShape.up ℤ).Rel i 0 →
      (K₀).d i 0 ≫ (X₀).hom ≫ cotangentDegreeZeroAugmentationMap φ = 0 := by
    intro i hi
    obtain rfl : i = -1 := by simp at hi; omega
    rw [hd]
    erw [Category.assoc, Category.assoc, Iso.inv_hom_id_assoc, hδ, Limits.comp_zero]
  let e : K₀ ⟶ (CochainComplex.singleFunctor _ 0).obj Ω :=
    HomologicalComplex.mkHomToSingle ((X₀).hom ≫ cotangentDegreeZeroAugmentationMap φ) hzero
  have he : (X₀).inv ≫ e.f 0 ≫ (singleObjXSelf (ComplexShape.up ℤ) 0 Ω).hom =
      cotangentDegreeZeroAugmentationMap φ := by
    simp only [e, HomologicalComplex.mkHomToSingle_f]
    erw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id_assoc]
  refine ⟨e, fun V x => ?_⟩
  have h2 := cotangentDegreeZeroAugmentationMap_generator φ V (MvPolynomial.X x)
  erw [presheafCotangentAugmentedStages_zero_hom_X] at h2
  rw [← he] at h2
  exact h2

/-- A cochain map with the prescribed values on generators induces an isomorphism
on degree-zero cohomology in the derived category. -/
@[blueprint "cotangent_degree_zero_augmentation_homology_iso"]
theorem cotangentDegreeZeroAugmentation_homology_iso
    (e : K₀ ⟶ (CochainComplex.singleFunctor _ 0).obj Ω)
    (he : ∀ (V : C) (x : B.obj.obj (op V)),
      let e₀ := (((AlgebraicTopology.alternatingFaceMapComplex _).obj
          (cotangentSimplicialModuleOfSheafMap φ)).extendXIso ComplexShape.embeddingDownNat
            (show ComplexShape.embeddingDownNat.f 0 = 0 by rfl)).inv ≫ e.f 0 ≫
        (singleObjXSelf (ComplexShape.up ℤ) 0 Ω).hom
      e₀.val.app (op V) (cotangentSheafGenerator φ 0 V (MvPolynomial.X x)) =
        (sheafDifferentialPair φ).2.d x) :
    IsIso ((DerivedCategory.homologyFunctor _ 0).map (DerivedCategory.Q.map e)) := by
  have hd : (K₀).d (-1) 0 = (X₁).hom ≫ (Kα).d 1 0 ≫ (X₀).inv :=
    HomologicalComplex.extend_d_eq _ _ _ _
  have hd10 : (Kα).d 1 0 = ∑ i : Fin 2, (-1 : ℤ) ^ (i : ℕ) •
      (cotangentSimplicialModuleOfSheafMap φ).δ i :=
    AlgebraicTopology.AlternatingFaceMapComplex.obj_d_eq _ 0
  have hea : (X₀).inv ≫ e.f 0 ≫ (singleObjXSelf (ComplexShape.up ℤ) 0 Ω).hom =
      cotangentDegreeZeroAugmentationMap φ := by
    apply cotangentDegreeZero_hom_ext φ
    intro V x
    have h2 := cotangentDegreeZeroAugmentationMap_generator φ V (MvPolynomial.X x)
    erw [presheafCotangentAugmentedStages_zero_hom_X] at h2
    exact (he V x).trans h2.symm
  have hef : e.f 0 = (X₀).hom ≫ cotangentDegreeZeroAugmentationMap φ ≫
      (singleObjXSelf (ComplexShape.up ℤ) 0 Ω).inv := by
    rw [← hea]
    simp
    erw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  refine (NatIso.isIso_map_iff (DerivedCategory.homologyFunctorFactors _ 0) e).2 ?_
  change IsIso (HomologicalComplex.homologyMap e 0)
  have hZ : Limits.IsZero ((K₀).X 1) :=
    HomologicalComplex.isZero_extend_X (Kα) ComplexShape.embeddingDownNat 1 (fun i h => by
      change -(i : ℤ) = 1 at h
      omega)
  have hK : (K₀).d 0 1 = 0 := hZ.eq_of_tgt _ _
  have hL : ((CochainComplex.singleFunctor _ 0).obj Ω).d 0 1 = 0 := by simp
  have hL' : ((CochainComplex.singleFunctor _ 0).obj Ω).d (-1) 0 = 0 := by simp
  have := (K₀).isIso_homologyι 0 1 (by simp) hK
  have := ((CochainComplex.singleFunctor _ 0).obj Ω).isIso_homologyι 0 1 (by simp) hL
  have := ((CochainComplex.singleFunctor _ 0).obj Ω).isIso_pOpcycles (-1) 0 (by simp) hL'
  have := cotangentDegreeZeroAugmentationMap_epi φ
  obtain ⟨l, hl⟩ := cotangentDegreeZeroAugmentationMap_desc φ ((X₀).inv ≫ (K₀).pOpcycles 0) (by
    have h0 : (Kα).d 1 0 ≫ (X₀).inv ≫ (K₀).pOpcycles 0 = 0 := by
      have h1 := (K₀).d_pOpcycles (-1) 0
      rw [hd] at h1
      erw [Category.assoc, Category.assoc] at h1
      exact (cancel_epi (X₁).hom).1 (h1.trans Limits.comp_zero.symm)
    rw [hd10, Fin.sum_univ_two, Preadditive.add_comp, Preadditive.zsmul_comp,
      Preadditive.zsmul_comp] at h0
    simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul, neg_smul] at h0
    exact sub_eq_zero.1 ((sub_eq_add_neg _ _).trans h0))
  let L := (CochainComplex.singleFunctor (SheafOfModules.{w} (ringCatSheaf B)) 0).obj Ω
  let s := singleObjXSelf (ComplexShape.up ℤ) 0 Ω
  have hop : IsIso (HomologicalComplex.opcyclesMap e 0) := by
    refine ⟨inv (L.pOpcycles 0) ≫ s.hom ≫ l, ?_, ?_⟩
    · apply (cancel_epi ((K₀).pOpcycles 0)).1
      rw [HomologicalComplex.p_opcyclesMap_assoc, IsIso.hom_inv_id_assoc, hef]
      erw [Category.assoc, Category.assoc, Iso.inv_hom_id_assoc, hl, Iso.hom_inv_id_assoc,
        Category.comp_id]
    · apply (cancel_epi (s.inv ≫ L.pOpcycles 0)).1
      simp only [Category.assoc, IsIso.hom_inv_id_assoc, Iso.inv_hom_id_assoc]
      apply (cancel_epi (cotangentDegreeZeroAugmentationMap φ)).1
      rw [reassoc_of% hl]
      erw [Category.assoc, HomologicalComplex.p_opcyclesMap, hef]
      erw [Category.comp_id, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc]
  have h1 : HomologicalComplex.homologyMap e 0 = (K₀).homologyι 0 ≫
      HomologicalComplex.opcyclesMap e 0 ≫ inv (L.homologyι 0) := by
    rw [← Category.assoc, ← HomologicalComplex.homologyι_naturality, Category.assoc,
      IsIso.hom_inv_id, Category.comp_id]
  rw [h1]
  infer_instance

/-- Two cochain maps to the degree-zero relative differential sheaf that agree on
polynomial generators are equal. -/
@[blueprint "cotangent_degree_zero_augmentation_unique"]
theorem cotangentDegreeZeroAugmentation_unique
    (e f : K₀ ⟶ (CochainComplex.singleFunctor _ 0).obj Ω)
    (h : ∀ (V : C) (x : B.obj.obj (op V)),
      let e₀ := (((AlgebraicTopology.alternatingFaceMapComplex _).obj
          (cotangentSimplicialModuleOfSheafMap φ)).extendXIso ComplexShape.embeddingDownNat
            (show ComplexShape.embeddingDownNat.f 0 = 0 by rfl)).inv ≫ e.f 0 ≫
        (singleObjXSelf (ComplexShape.up ℤ) 0 Ω).hom
      let f₀ := (((AlgebraicTopology.alternatingFaceMapComplex _).obj
          (cotangentSimplicialModuleOfSheafMap φ)).extendXIso ComplexShape.embeddingDownNat
            (show ComplexShape.embeddingDownNat.f 0 = 0 by rfl)).inv ≫ f.f 0 ≫
        (singleObjXSelf (ComplexShape.up ℤ) 0 Ω).hom
      e₀.val.app (op V) (cotangentSheafGenerator φ 0 V (MvPolynomial.X x)) =
        f₀.val.app (op V) (cotangentSheafGenerator φ 0 V (MvPolynomial.X x))) : f = e := by
  apply HomologicalComplex.to_single_hom_ext
  apply (cancel_epi (X₀).inv).1
  apply (cancel_mono (singleObjXSelf (ComplexShape.up ℤ) 0 Ω).hom).1
  exact cotangentDegreeZero_hom_ext φ (fun V x => (h V x).symm)

end HodgeAtoms.Stack
