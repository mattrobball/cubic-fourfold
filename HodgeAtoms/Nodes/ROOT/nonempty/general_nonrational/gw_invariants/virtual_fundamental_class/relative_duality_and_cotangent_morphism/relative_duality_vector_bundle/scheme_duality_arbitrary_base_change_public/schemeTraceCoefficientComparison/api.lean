module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_duality_arbitrary_base_change_public.schemeTraceCoefficientComparison
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_duality_arbitrary_base_change_public.schemeTraceCoefficientComparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_duality_arbitrary_base_change_public.schemeDerivedSingleTensorIso.api
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Dualizable
import TauCeti.CategoryTheory.Monoidal.Rigid.OfClosed
import TauCeti.CategoryTheory.Monoidal.Rigid.Closed
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open MonoidalCategory MonoidalClosed

namespace HodgeAtoms

attribute [local instance] HasDerivedCategory.standard

local notation "single[" X "]" => DerivedCategory.singleFunctor (Scheme.Modules X) 0

set_option backward.isDefEq.respectTransparency false in
/-- Contravariant naturality of the shifted coefficient comparison. -/
theorem schemeTraceCoefficientComparison_naturality {C : Scheme.{0}}
    {W Z : C.Modules} (ω : C.Modules) (hW : Scheme.Modules.isFiniteLocallyFree C W)
    (hZ : Scheme.Modules.isFiniteLocallyFree C Z)
    (hω : Scheme.Modules.isFiniteLocallyFree C ω) (φ : W ⟶ Z) :
    letI : MonoidalCategory (DerivedCategory C.Modules) := schemeDerivedMonoidal C
    letI : MonoidalClosed (DerivedCategory C.Modules) := schemeDerivedClosed C
    (shiftFunctor (DerivedCategory C.Modules) (1 : ℤ)).map
        ((single[C]).map (((pre φ).app (𝟙_ C.Modules)) ⊗ₘ 𝟙 ω)) ≫
      schemeTraceCoefficientComparison W ω hW hω =
    schemeTraceCoefficientComparison Z ω hZ hω ≫
      ((pre ((single[C]).map φ)).app (𝟙_ (DerivedCategory C.Modules)) ⊗ₘ
        𝟙 ((DerivedCategory.singleFunctor C.Modules (-1)).obj ω)) := by
  letI : MonoidalCategory (DerivedCategory C.Modules) := schemeDerivedMonoidal C
  letI : MonoidalClosed (DerivedCategory C.Modules) := schemeDerivedClosed C
  let DW : C.Modules := SheafOfModules.dual W
  let DZ : C.Modules := SheafOfModules.dual Z
  have hDW : Scheme.Modules.isFiniteLocallyFree C DW := by
    letI := hW.1
    letI := hW.2
    exact SheafOfModules.isFiniteLocallyFree_ihom_unit (R := C.sheaf) W
  have hDZ : Scheme.Modules.isFiniteLocallyFree C DZ := by
    letI := hZ.1
    letI := hZ.2
    exact SheafOfModules.isFiniteLocallyFree_ihom_unit (R := C.sheaf) Z
  let d : DZ ⟶ DW := (pre φ).app (𝟙_ C.Modules)
  let d' := (pre ((single[C]).map φ)).app (𝟙_ (DerivedCategory C.Modules))
  have hd : (single[C]).map d ≫ schemeDerivedSingleDual C W hW =
      schemeDerivedSingleDual C Z hZ ≫ d' := by
    have hl := schemeDerivedSingleTensorIso_naturality C 0 (𝟙 W) d
      (schemeFiniteLocallyFree_flat C W hW) (schemeFiniteLocallyFree_flat C DZ hDZ)
      (schemeFiniteLocallyFree_flat C W hW) (schemeFiniteLocallyFree_flat C DW hDW)
    have hr := schemeDerivedSingleTensorIso_naturality C 0 φ (𝟙 DZ)
      (schemeFiniteLocallyFree_flat C W hW) (schemeFiniteLocallyFree_flat C DZ hDZ)
      (schemeFiniteLocallyFree_flat C Z hZ) (schemeFiniteLocallyFree_flat C DZ hDZ)
    simp only [CategoryTheory.Functor.map_id, id_tensorHom, tensorHom_id] at hl hr
    dsimp only [schemeDerivedSingleDual, d']
    erw [← curry_natural_left, curry_pre_app]
    congr 1
    erw [reassoc_of% hl, reassoc_of% hr, ← Category.assoc ((single[C]).map _),
      ← Functor.map_comp, ← Category.assoc ((single[C]).map _), ← Functor.map_comp]
    rw [show W ◁ d ≫ (ihom.ev W).app (𝟙_ C.Modules) =
      φ ▷ DZ ≫ (ihom.ev Z).app (𝟙_ C.Modules) from id_tensor_pre_app_comp_ev φ _]
  let E (V : C.Modules) (hV : Scheme.Modules.isFiniteLocallyFree C V) :=
    schemeDerivedSingleTensorIso C V ω (-1)
      (schemeFiniteLocallyFree_flat C V hV) (schemeFiniteLocallyFree_flat C ω hω)
  let T := DerivedCategory.singleFunctor C.Modules (-1)
  let s := ((DerivedCategory.singleFunctors C.Modules).shiftIso (1 : ℤ) (-1) 0
    (by decide)).hom
  have hi : T.map (d ⊗ₘ 𝟙 ω) ≫ (E DW hDW).inv =
      (E DZ hDZ).inv ≫ ((single[C]).map d ⊗ₘ 𝟙 (T.obj ω)) := by
    have ht := schemeDerivedSingleTensorIso_naturality C (-1) d (𝟙 ω)
      (schemeFiniteLocallyFree_flat C DZ hDZ) (schemeFiniteLocallyFree_flat C ω hω)
      (schemeFiniteLocallyFree_flat C DW hDW) (schemeFiniteLocallyFree_flat C ω hω)
    rw [CategoryTheory.Functor.map_id] at ht
    erw [← cancel_epi (E DZ hDZ).hom, Iso.hom_inv_id_assoc, ← Category.assoc, ← ht,
      Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hs : (shiftFunctor (DerivedCategory C.Modules) (1 : ℤ)).map
      ((single[C]).map (d ⊗ₘ 𝟙 ω)) ≫ s.app (DW ⊗ ω) =
      s.app (DZ ⊗ ω) ≫ T.map (d ⊗ₘ 𝟙 ω) := s.naturality (d ⊗ₘ 𝟙 ω)
  change (shiftFunctor (DerivedCategory C.Modules) (1 : ℤ)).map
    ((single[C]).map (d ⊗ₘ 𝟙 ω)) ≫ s.app (DW ⊗ ω) ≫ (E DW hDW).inv ≫ (schemeDerivedSingleDual C W hW ⊗ₘ 𝟙 (T.obj ω)) =
    (s.app (DZ ⊗ ω) ≫ (E DZ hDZ).inv ≫ (schemeDerivedSingleDual C Z hZ ⊗ₘ 𝟙 (T.obj ω))) ≫
      (d' ⊗ₘ 𝟙 (T.obj ω))
  rw [reassoc_of% hs, reassoc_of% hi, Category.assoc, Category.assoc,
    tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, hd]

set_option backward.isDefEq.respectTransparency false in
/-- For a finite locally free sheaf, the comparison from its sheaf dual in degree
zero to the derived internal dual is an isomorphism: the single complexes form an
exact pairing transported from the sheaf pairing. -/
theorem schemeDerivedSingleDual_isIso (X : Scheme.{0}) (V : X.Modules)
    (hV : Scheme.Modules.isFiniteLocallyFree X V) :
    letI : MonoidalCategory (DerivedCategory X.Modules) := schemeDerivedMonoidal X
    letI : MonoidalClosed (DerivedCategory X.Modules) := schemeDerivedClosed X
    IsIso (schemeDerivedSingleDual X V hV) := by
  letI : MonoidalCategory (DerivedCategory
      (SheafOfModules (TauCeti.SheafOfModules.ringCatSheaf X.sheaf))) :=
    derived_monoidal_structure X.sheaf
  letI : MonoidalCategory (DerivedCategory X.Modules) := schemeDerivedMonoidal X
  letI : MonoidalClosed (DerivedCategory X.Modules) := schemeDerivedClosed X
  letI : MonoidalCategory (CochainComplex
      (SheafOfModules (TauCeti.SheafOfModules.ringCatSheaf X.sheaf)) ℤ) :=
    (SchemeFlatCochain.sourceData X.sheaf).monoidal
  letI : (SchemeFlatCochain.sourceData X.sheaf).flatKFlat.IsMonoidal :=
    flat_kflat_monoidal_closure X.sheaf
  letI : (((SchemeFlatCochain.sourceData X.sheaf).flatKFlat).ι ⋙
      DerivedCategory.Q (C := SheafOfModules
        (TauCeti.SheafOfModules.ringCatSheaf X.sheaf))).Monoidal :=
    SchemeFlatCochain.quotientMonoidal X.sheaf
  have hVf : _root_.Flat X.sheaf V := schemeFiniteLocallyFree_flat X V hV
  have hDf : Scheme.Modules.isFiniteLocallyFree X (SheafOfModules.dual V) := by
    letI := hV.1
    letI := hV.2
    exact SheafOfModules.isFiniteLocallyFree_ihom_unit (R := X.sheaf) V
  have hDf' : _root_.Flat X.sheaf (SheafOfModules.dual V) :=
    schemeFiniteLocallyFree_flat X (SheafOfModules.dual V) hDf
  have hOf : _root_.Flat X.sheaf (𝟙_ X.Modules) := by
    change exactFunctor X.Modules X.Modules (tensorLeft (𝟙_ X.Modules))
    apply (exactFunctor X.Modules X.Modules).prop_of_iso
      (leftUnitorNatIso X.Modules).symm
    exact (CategoryTheory.exactFunctor_iff (C := X.Modules) (D := X.Modules)
      (𝟭 X.Modules)).2 ⟨inferInstance, inferInstance⟩
  have flat_tensor : ∀ {A B : X.Modules},
      Scheme.Modules.isFiniteLocallyFree X A →
      Scheme.Modules.isFiniteLocallyFree X B → _root_.Flat X.sheaf (A ⊗ B) := by
    intro A B hA hB
    exact schemeFiniteLocallyFree_flat X (A ⊗ B) (ObjectProperty.prop_tensor hA hB)
  have hVDf : _root_.Flat X.sheaf (V ⊗ SheafOfModules.dual V) :=
    flat_tensor hV hDf
  have hDVf : _root_.Flat X.sheaf (SheafOfModules.dual V ⊗ V) :=
    flat_tensor hDf hV
  letI := hV.1
  letI := hV.2
  haveI : IsIso ((TauCeti.dualTensorIhom V).app V) := inferInstance
  letI p : ExactPairing (SheafOfModules.dual V) V :=
    TauCeti.exactPairingOfIsIsoDualTensorIhom (Y := V)
  let ηs : 𝟙_ X.Modules ⟶ SheafOfModules.dual V ⊗ V :=
    @ExactPairing.coevaluation _ _ _ (SheafOfModules.dual V) V p
  let εs : V ⊗ SheafOfModules.dual V ⟶ 𝟙_ X.Modules :=
    @ExactPairing.evaluation _ _ _ (SheafOfModules.dual V) V p
  have hεs : εs = (ihom.ev V).app (𝟙_ X.Modules) :=
    TauCeti.exactPairingOfIsIsoDualTensorIhom_evaluation
  let εd : (single[X]).obj V ⊗ (single[X]).obj (SheafOfModules.dual V) ⟶
      𝟙_ (DerivedCategory X.Modules) :=
    (schemeDerivedSingleTensorIso X V (SheafOfModules.dual V) 0 hVf hDf').hom ≫
      (single[X]).map εs ≫ (schemeDerivedTensorUnitIso X).inv
  let ηd : 𝟙_ (DerivedCategory X.Modules) ⟶
      (single[X]).obj (SheafOfModules.dual V) ⊗ (single[X]).obj V :=
    (schemeDerivedTensorUnitIso X).hom ≫ (single[X]).map ηs ≫
      (schemeDerivedSingleTensorIso X (SheafOfModules.dual V) V 0 hDf' hVf).inv
  have hassoc1 := schemeDerivedSingleTensorIso_assoc_coherence X hVf hDf' hVf hVDf hDVf
  have hassoc2 := schemeDerivedSingleTensorIso_assoc_coherence X hDf' hVf hDf'
    hDVf hVDf
  have hU1V := schemeDerivedSingleTensorIso_leftUnitor_coherence X hVf hOf
  have hU2V := schemeDerivedSingleTensorIso_rightUnitor_coherence X hVf hOf
  have hU1D := schemeDerivedSingleTensorIso_leftUnitor_coherence X hDf' hOf
  have hU2D := schemeDerivedSingleTensorIso_rightUnitor_coherence X hDf' hOf
  have hU1inv : (single[X]).map (λ_ V).inv ≫
        ((schemeDerivedSingleTensorIso X (𝟙_ X.Modules) V 0 hOf hVf).inv ≫
          ((schemeDerivedTensorUnitIso X).inv ⊗ₘ 𝟙 ((single[X]).obj V))) =
      (λ_ ((single[X]).obj V)).inv := by
    apply Eq.symm
    rw [← CategoryTheory.IsIso.Iso.inv_hom]
    apply IsIso.inv_eq_of_hom_inv_id
    rw [← hU1V]
    simp only [Category.assoc, ← Functor.map_comp, Iso.hom_inv_id, Functor.map_id,
      Category.comp_id, Category.id_comp,
      CategoryTheory.MonoidalCategory.tensorHom_comp_tensorHom_assoc, id_tensorHom_id]
    simp
  have hU2inv : (single[X]).map (ρ_ (SheafOfModules.dual V)).inv ≫
        ((schemeDerivedSingleTensorIso X (SheafOfModules.dual V) (𝟙_ X.Modules)
          0 hDf' hOf).inv ≫
          (𝟙 ((single[X]).obj (SheafOfModules.dual V)) ⊗ₘ
            (schemeDerivedTensorUnitIso X).inv)) =
      (ρ_ ((single[X]).obj (SheafOfModules.dual V))).inv := by
    apply Eq.symm
    rw [← CategoryTheory.IsIso.Iso.inv_hom]
    apply IsIso.inv_eq_of_hom_inv_id
    rw [← hU2D]
    simp only [Category.assoc, ← Functor.map_comp, Iso.hom_inv_id, Functor.map_id,
      Category.comp_id, Category.id_comp,
      CategoryTheory.MonoidalCategory.tensorHom_comp_tensorHom_assoc, id_tensorHom_id]
    simp
  have hmid1 : (single[X]).obj V ◁
        (schemeDerivedSingleTensorIso X (SheafOfModules.dual V) V 0 hDf' hVf).inv ≫
        (α_ ((single[X]).obj V) ((single[X]).obj (SheafOfModules.dual V))
          ((single[X]).obj V)).inv ≫
        ((schemeDerivedSingleTensorIso X V (SheafOfModules.dual V) 0 hVf hDf').hom ▷
          (single[X]).obj V) =
      (schemeDerivedSingleTensorIso X V (SheafOfModules.dual V ⊗ V) 0 hVf hDVf).hom ≫
        (single[X]).map (α_ V (SheafOfModules.dual V) V).inv ≫
        (schemeDerivedSingleTensorIso X (V ⊗ SheafOfModules.dual V) V 0
          hVDf hVf).inv := by
    have hinv : inv ((α_ ((single[X]).obj V) ((single[X]).obj (SheafOfModules.dual V))
          ((single[X]).obj V)).hom ≫
        (𝟙 _ ⊗ₘ (schemeDerivedSingleTensorIso X (SheafOfModules.dual V) V 0 hDf' hVf).hom) ≫
          (schemeDerivedSingleTensorIso X V (SheafOfModules.dual V ⊗ V) 0 hVf hDVf).hom) =
      inv (((schemeDerivedSingleTensorIso X V (SheafOfModules.dual V) 0 hVf hDf').hom ⊗ₘ 𝟙 _) ≫
        (schemeDerivedSingleTensorIso X (V ⊗ SheafOfModules.dual V) V 0 hVDf hVf).hom ≫
          (single[X]).map (α_ V (SheafOfModules.dual V) V).hom) := by
      simp only [← hassoc1]
    simp only [IsIso.inv_comp, CategoryTheory.IsIso.Iso.inv_hom,
      ← CategoryTheory.Functor.map_inv] at hinv
    simp only [tensorHom_id, id_tensorHom] at hinv
    rw [← cancel_epi
      (schemeDerivedSingleTensorIso X V (SheafOfModules.dual V ⊗ V) 0 hVf hDVf).inv,
      ← cancel_mono ((schemeDerivedSingleTensorIso X V (SheafOfModules.dual V)
        0 hVf hDf').inv ▷ (single[X]).obj V)]
    simp only [Category.assoc, Iso.inv_hom_id, Iso.hom_inv_id, Iso.inv_hom_id_assoc,
      Iso.hom_inv_id_assoc, Category.comp_id, Category.id_comp, ← comp_whiskerRight,
      id_whiskerRight]
    convert hinv using 1 <;> simp [MonoidalCategory.inv_whiskerLeft,
      MonoidalCategory.inv_whiskerRight, ← CategoryTheory.Functor.map_inv]
  have hnat1 : (single[X]).obj V ◁ (single[X]).map ηs ≫
        (schemeDerivedSingleTensorIso X V (SheafOfModules.dual V ⊗ V) 0 hVf hDVf).hom =
      (schemeDerivedSingleTensorIso X V (𝟙_ X.Modules) 0 hVf hOf).hom ≫
        (single[X]).map (V ◁ ηs) := by
    simp only [← id_tensorHom]
    have h := schemeDerivedSingleTensorIso_naturality X 0 (𝟙 V) ηs hVf hOf hVf hDVf
    rw [CategoryTheory.Functor.map_id] at h
    exact h
  have hnat2 : (schemeDerivedSingleTensorIso X (V ⊗ SheafOfModules.dual V) V 0
        hVDf hVf).inv ≫ ((single[X]).map εs ▷ (single[X]).obj V) =
      (single[X]).map (εs ▷ V) ≫
        (schemeDerivedSingleTensorIso X (𝟙_ X.Modules) V 0 hOf hVf).inv := by
    rw [← cancel_epi (schemeDerivedSingleTensorIso X (V ⊗ SheafOfModules.dual V) V 0
        hVDf hVf).hom,
      ← cancel_mono (schemeDerivedSingleTensorIso X (𝟙_ X.Modules) V 0 hOf hVf).hom]
    simp only [Category.assoc, Iso.hom_inv_id, Iso.inv_hom_id, Iso.hom_inv_id_assoc,
      Iso.inv_hom_id_assoc, Category.comp_id, Category.id_comp, ← tensorHom_id,
      ← Functor.map_id]
    simpa using schemeDerivedSingleTensorIso_naturality X 0 εs (𝟙 V) hVDf hVf hOf hVf
  have hT1 : (single[X]).obj V ◁ ηd ≫ (α_ _ _ _).inv ≫ εd ▷ (single[X]).obj V =
      (ρ_ ((single[X]).obj V)).hom ≫ (λ_ ((single[X]).obj V)).inv := by
    show (single[X]).obj V ◁ ((schemeDerivedTensorUnitIso X).hom ≫
        (single[X]).map ηs ≫
        (schemeDerivedSingleTensorIso X (SheafOfModules.dual V) V 0 hDf' hVf).inv) ≫
        (α_ _ _ _).inv ≫
        (((schemeDerivedSingleTensorIso X V (SheafOfModules.dual V) 0 hVf hDf').hom ≫
          (single[X]).map εs ≫ (schemeDerivedTensorUnitIso X).inv) ▷
          (single[X]).obj V) = _
    simp only [whiskerLeft_comp, comp_whiskerRight, Category.assoc]
    simp only [reassoc_of% hmid1, reassoc_of% hnat1, reassoc_of% hnat2]
    simp only [← Functor.map_comp_assoc]
    rw [ExactPairing.coevaluation_evaluation, Functor.map_comp]
    simp only [Category.assoc]
    rw [← id_tensorHom, reassoc_of% hU2V, ← tensorHom_id, hU1inv]
  have hmid2 : (schemeDerivedSingleTensorIso X (SheafOfModules.dual V) V 0
        hDf' hVf).inv ▷ (single[X]).obj (SheafOfModules.dual V) ≫
        (α_ ((single[X]).obj (SheafOfModules.dual V)) ((single[X]).obj V)
          ((single[X]).obj (SheafOfModules.dual V))).hom ≫
        (𝟙 ((single[X]).obj (SheafOfModules.dual V)) ⊗ₘ
          (schemeDerivedSingleTensorIso X V (SheafOfModules.dual V) 0 hVf hDf').hom) =
      (schemeDerivedSingleTensorIso X (SheafOfModules.dual V ⊗ V)
          (SheafOfModules.dual V) 0 hDVf hDf').hom ≫
        (single[X]).map (α_ (SheafOfModules.dual V) V (SheafOfModules.dual V)).hom ≫
        (schemeDerivedSingleTensorIso X (SheafOfModules.dual V)
          (V ⊗ SheafOfModules.dual V) 0 hDf' hVDf).inv := by
    simp only [tensorHom_id] at hassoc2
    rw [← cancel_epi ((schemeDerivedSingleTensorIso X
        (SheafOfModules.dual V) V 0 hDf' hVf).hom ▷
        (single[X]).obj (SheafOfModules.dual V)),
      ← cancel_mono (schemeDerivedSingleTensorIso X (SheafOfModules.dual V)
        (V ⊗ SheafOfModules.dual V) 0 hDf' hVDf).hom]
    simp only [Category.assoc, ← comp_whiskerRight, Iso.inv_hom_id, Iso.hom_inv_id,
      Category.comp_id, Category.id_comp, id_whiskerRight, whiskerRight_id]
    simpa using hassoc2.symm
  have hnat3 : (single[X]).map ηs ▷ (single[X]).obj (SheafOfModules.dual V) ≫
        (schemeDerivedSingleTensorIso X (SheafOfModules.dual V ⊗ V)
          (SheafOfModules.dual V) 0 hDVf hDf').hom =
      (schemeDerivedSingleTensorIso X (𝟙_ X.Modules) (SheafOfModules.dual V)
        0 hOf hDf').hom ≫ (single[X]).map (ηs ▷ SheafOfModules.dual V) := by
    have h := schemeDerivedSingleTensorIso_naturality X 0 ηs
      (𝟙 (SheafOfModules.dual V)) hOf hDf' hDVf hDf'
    simpa using h
  have hnat4 : (schemeDerivedSingleTensorIso X (SheafOfModules.dual V)
        (V ⊗ SheafOfModules.dual V) 0 hDf' hVDf).inv ≫
        (𝟙 ((single[X]).obj (SheafOfModules.dual V)) ⊗ₘ (single[X]).map εs) =
      (single[X]).map (𝟙 (SheafOfModules.dual V) ⊗ₘ εs) ≫
        (schemeDerivedSingleTensorIso X (SheafOfModules.dual V) (𝟙_ X.Modules)
          0 hDf' hOf).inv := by
    rw [← cancel_epi (schemeDerivedSingleTensorIso X (SheafOfModules.dual V)
        (V ⊗ SheafOfModules.dual V) 0 hDf' hVDf).hom,
      ← cancel_mono (schemeDerivedSingleTensorIso X (SheafOfModules.dual V)
        (𝟙_ X.Modules) 0 hDf' hOf).hom]
    simp only [Category.assoc, Iso.hom_inv_id, Iso.inv_hom_id, Iso.hom_inv_id_assoc,
      Iso.inv_hom_id_assoc, Category.comp_id, Category.id_comp, ← Functor.map_id]
    simpa using schemeDerivedSingleTensorIso_naturality X 0
      (𝟙 (SheafOfModules.dual V)) εs hDf' hVDf hDf' hOf
  have hT2 : ηd ▷ (single[X]).obj (SheafOfModules.dual V) ≫ (α_ _ _ _).hom ≫
        (single[X]).obj (SheafOfModules.dual V) ◁ εd =
      (λ_ ((single[X]).obj (SheafOfModules.dual V))).hom ≫
        (ρ_ ((single[X]).obj (SheafOfModules.dual V))).inv := by
    show (((schemeDerivedTensorUnitIso X).hom ≫ (single[X]).map ηs ≫
        (schemeDerivedSingleTensorIso X (SheafOfModules.dual V) V 0 hDf' hVf).inv) ▷
        (single[X]).obj (SheafOfModules.dual V)) ≫ (α_ _ _ _).hom ≫
        ((single[X]).obj (SheafOfModules.dual V) ◁
          ((schemeDerivedSingleTensorIso X V (SheafOfModules.dual V) 0 hVf hDf').hom ≫
            (single[X]).map εs ≫ (schemeDerivedTensorUnitIso X).inv)) = _
    rw [comp_whiskerRight, comp_whiskerRight, whiskerLeft_comp, whiskerLeft_comp,
      ← id_tensorHom, ← id_tensorHom]
    simp only [Category.assoc]
    erw [reassoc_of% hmid2, reassoc_of% hnat3, reassoc_of% hnat4]
    simp only [← CategoryTheory.Functor.map_comp_assoc]
    rw [id_tensorHom, ExactPairing.evaluation_coevaluation, CategoryTheory.Functor.map_comp]
    try simp only [Category.assoc]
    rw [← tensorHom_id, reassoc_of% hU1D, ← id_tensorHom, hU2inv]
  letI : ExactPairing ((single[X]).obj (SheafOfModules.dual V)) ((single[X]).obj V) :=
    { coevaluation' := ηd, evaluation' := εd,
      coevaluation_evaluation' := hT1, evaluation_coevaluation' := hT2 }
  have hEq : schemeDerivedSingleDual X V hV =
      (TauCeti.ihomUnitIso ((single[X]).obj (SheafOfModules.dual V))
        ((single[X]).obj V)).inv := by
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_eq,
      TauCeti.whiskerLeft_ihomUnitIso_inv_comp_ev, ← MonoidalClosed.uncurry_eq]
    show MonoidalClosed.uncurry (schemeDerivedSingleDual X V hV) = εd
    have hdef : schemeDerivedSingleDual X V hV =
        MonoidalClosed.curry
          ((schemeDerivedSingleTensorIso X V (SheafOfModules.dual V) 0 hVf hDf').hom ≫
            (single[X]).map ((ihom.ev V).app (𝟙_ X.Modules)) ≫
              (schemeDerivedTensorUnitIso X).inv) := rfl
    rw [hdef, MonoidalClosed.uncurry_curry, ← hεs]
  rw [hEq]
  infer_instance

set_option backward.isDefEq.respectTransparency false in
/-- The coefficient comparison from the shifted single complex on the sheaf dual
tensored with a finite locally free coefficient to the trace source is an
isomorphism. -/
theorem schemeTraceCoefficientComparison_isIso {X : Scheme.{0}} (V ω : X.Modules)
    (hV : Scheme.Modules.isFiniteLocallyFree X V)
    (hω : Scheme.Modules.isFiniteLocallyFree X ω) :
    letI : MonoidalCategory (DerivedCategory X.Modules) := schemeDerivedMonoidal X
    letI : MonoidalClosed (DerivedCategory X.Modules) := schemeDerivedClosed X
    IsIso (schemeTraceCoefficientComparison V ω hV hω) := by
  letI : MonoidalCategory (DerivedCategory X.Modules) := schemeDerivedMonoidal X
  letI : MonoidalClosed (DerivedCategory X.Modules) := schemeDerivedClosed X
  haveI : IsIso (schemeDerivedSingleDual X V hV) :=
    schemeDerivedSingleDual_isIso X V hV
  change IsIso (((DerivedCategory.singleFunctors X.Modules).shiftIso (1 : ℤ) (-1) 0
      (by decide)).hom.app (SheafOfModules.dual V ⊗ ω) ≫
    (schemeDerivedSingleTensorIso X (SheafOfModules.dual V) ω (-1)
      (schemeFiniteLocallyFree_flat X (SheafOfModules.dual V)
        (by
          letI := hV.1
          letI := hV.2
          exact SheafOfModules.isFiniteLocallyFree_ihom_unit (R := X.sheaf) V))
      (schemeFiniteLocallyFree_flat X ω hω)).inv ≫
      (schemeDerivedSingleDual X V hV ⊗ₘ
        𝟙 ((DerivedCategory.singleFunctor X.Modules (-1)).obj ω)))
  infer_instance

end HodgeAtoms
