module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_c2_dual_tensor
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Pullback
import TauCeti.CategoryTheory.Monoidal.Closed.Functor
import StacksFrontier.Algebra.Homology.InternalHomComplex

public section

open AlgebraicGeometry CategoryTheory
open TauCeti.AlgebraicGeometry
open scoped MonoidalCategory

namespace HodgeAtoms.Stack

universe u

/-- Evaluation pairing `E ⊗ E^∨ ⟶ 𝒪_T` for a finite locally free sheaf `E`. -/
noncomputable def flfEval {T : Scheme.{u}} (E : FiniteLocallyFreeSheaf T) :
    E.obj ⊗ E.dual.obj ⟶ 𝟙_ T.Modules :=
  E.obj ◁ eqToHom (FiniteLocallyFreeSheaf.dual_obj E) ≫ (ihom.ev E.obj).app (𝟙_ T.Modules)

/-- Product evaluation pairing `(E ⊗ L) ⊗ (E^∨ ⊗ L^∨) ⟶ 𝒪_T`. -/
noncomputable def flfEvalTensor {T : Scheme.{u}} (E L : FiniteLocallyFreeSheaf T) :
    (E.obj ⊗ L.obj) ⊗ (E.dual.obj ⊗ L.dual.obj) ⟶ 𝟙_ T.Modules :=
  (α_ E.obj L.obj (E.dual.obj ⊗ L.dual.obj)).hom ≫
  E.obj ◁ ((α_ L.obj E.dual.obj L.dual.obj).inv ≫
    (β_ L.obj E.dual.obj).hom ▷ L.dual.obj ≫
    (α_ E.dual.obj L.obj L.dual.obj).hom) ≫
  (α_ E.obj E.dual.obj (L.obj ⊗ L.dual.obj)).inv ≫
  (flfEval E ⊗ₘ flfEval L) ≫
  (λ_ (𝟙_ T.Modules)).hom

/-- Two morphisms into `E.dual.obj`, for a finite locally free sheaf `E` on a scheme `T`,
are equal if their `flfEval` pairings agree: `E.obj ◁ f ≫ flfEval E = E.obj ◁ g ≫ flfEval E`
implies `f = g`. -/
theorem flf_dual_hom_ext {T : Scheme.{u}} (E : FiniteLocallyFreeSheaf T)
    {Z : T.Modules} {f g : Z ⟶ E.dual.obj}
    (h : E.obj ◁ f ≫ flfEval E = E.obj ◁ g ≫ flfEval E) :
    f = g := by
  have heq : f ≫ eqToHom (FiniteLocallyFreeSheaf.dual_obj E) =
      g ≫ eqToHom (FiniteLocallyFreeSheaf.dual_obj E) := by
    apply ((ihom.adjunction E.obj).homEquiv Z (𝟙_ T.Modules)).symm.injective
    rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit]
    change E.obj ◁ (f ≫ eqToHom (FiniteLocallyFreeSheaf.dual_obj E)) ≫
        (ihom.ev E.obj).app (𝟙_ T.Modules) =
      E.obj ◁ (g ≫ eqToHom (FiniteLocallyFreeSheaf.dual_obj E)) ≫
        (ihom.ev E.obj).app (𝟙_ T.Modules)
    rw [MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_comp,
      Category.assoc, Category.assoc]
    exact h
  exact (cancel_mono (eqToHom (FiniteLocallyFreeSheaf.dual_obj E))).mp heq

/-- Pulling back the evaluation pairing agrees with `pullbackDualIso`. -/
theorem flfEval_pullbackDualIso {T' T : Scheme.{u}} (g : T' ⟶ T)
    (E : FiniteLocallyFreeSheaf T) :
    ((eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj g E).symm) ⊗ₘ
        (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj g E.dual).symm ≫
          (FiniteLocallyFreeSheaf.pullbackDualIso g E).hom.hom)) ≫
      flfEval ((FiniteLocallyFreeSheaf.pullback g).obj E) =
    Functor.LaxMonoidal.μ (Scheme.Modules.pullback g) E.obj E.dual.obj ≫
      (Scheme.Modules.pullback g).map (flfEval E) ≫
      (Scheme.Modules.pullbackObjUnitIso g).hom := by
  have heq_ev : ∀ {M N : T'.Modules} (h : M = N),
      eqToHom (congrArg (fun X : T'.Modules => M ⊗ (ihom X).obj (𝟙_ T'.Modules)) h) ≫
        eqToHom (congrArg (fun X : T'.Modules => X ⊗ (ihom N).obj (𝟙_ T'.Modules)) h) ≫
        (ihom.ev N).app (𝟙_ T'.Modules) =
      (ihom.ev M).app (𝟙_ T'.Modules) := by
    rintro M _ rfl
    simp
  rw [flfEval, FiniteLocallyFreeSheaf.pullbackDualIso_hom_hom]
  simp only [MonoidalCategory.tensorHom_def, Category.assoc, eqToHom_trans_assoc,
    eqToHom_refl, Category.id_comp, ← MonoidalCategory.whiskerLeft_comp_assoc]
  rw [← MonoidalCategory.whisker_exchange_assoc]
  have hev := Functor.ihomComparison_ev (Scheme.Modules.pullback g) E.obj (𝟙_ T.Modules)
  have hcomp :
      ((Scheme.Modules.pullback g).obj E.obj ◁
        (ihom ((Scheme.Modules.pullback g).obj E.obj)).map
          (Scheme.Modules.pullbackObjUnitIso g).hom) ≫
      (ihom.ev ((Scheme.Modules.pullback g).obj E.obj)).app (𝟙_ T'.Modules) =
      (ihom.ev ((Scheme.Modules.pullback g).obj E.obj)).app
        ((Scheme.Modules.pullback g).obj (𝟙_ T.Modules)) ≫
      (Scheme.Modules.pullbackObjUnitIso g).hom :=
    (ihom.ev ((Scheme.Modules.pullback g).obj E.obj)).naturality
      (Scheme.Modules.pullbackObjUnitIso g).hom
  calc _ =
      ((Scheme.Modules.pullback g).obj E.obj ◁
        ((Scheme.Modules.pullback g).ihomComparison E.obj).app (𝟙_ T.Modules)) ≫
      ((Scheme.Modules.pullback g).obj E.obj ◁
        (ihom ((Scheme.Modules.pullback g).obj E.obj)).map
          (Scheme.Modules.pullbackObjUnitIso g).hom) ≫
      (ihom.ev ((Scheme.Modules.pullback g).obj E.obj)).app (𝟙_ T'.Modules) := by
        simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc, Category.comp_id]
        have h := FiniteLocallyFreeSheaf.pullback_obj_obj g E
        have hbase : ∀ {M N : T'.Modules} (hMN : M = N),
            (M ◁ eqToHom (congrArg (fun X : T'.Modules => (ihom X).obj (𝟙_ T'.Modules)) hMN)) ≫
              (eqToHom hMN ▷ ((ihom N).obj (𝟙_ T'.Modules))) ≫
              (ihom.ev N).app (𝟙_ T'.Modules) =
            (ihom.ev M).app (𝟙_ T'.Modules) := by
          rintro M _ rfl
          simp
        rw [hbase h.symm]
    _ = ((Scheme.Modules.pullback g).obj E.obj ◁
          ((Scheme.Modules.pullback g).ihomComparison E.obj).app (𝟙_ T.Modules)) ≫
        (ihom.ev ((Scheme.Modules.pullback g).obj E.obj)).app
          ((Scheme.Modules.pullback g).obj (𝟙_ T.Modules)) ≫
        (Scheme.Modules.pullbackObjUnitIso g).hom := by
        rw [hcomp]
    _ = Functor.LaxMonoidal.μ (Scheme.Modules.pullback g) E.obj ((ihom E.obj).obj (𝟙_ T.Modules)) ≫
        (Scheme.Modules.pullback g).map ((ihom.ev E.obj).app (𝟙_ T.Modules)) ≫
        (Scheme.Modules.pullbackObjUnitIso g).hom := by
        rw [← Category.assoc, hev, Category.assoc]
    _ = Functor.LaxMonoidal.μ (Scheme.Modules.pullback g) E.obj E.dual.obj ≫
        (Scheme.Modules.pullback g).map (flfEval E) ≫
        (Scheme.Modules.pullbackObjUnitIso g).hom := by
        have h := FiniteLocallyFreeSheaf.dual_obj E
        clear hev hcomp heq_ev
        cases h
        simp [flfEval]

/-- Abstract symmetric-monoidal coherence comparing the two ways of pairing
`(A ⊗ B) ⊗ (C ⊗ D)` via `eA : A ⊗ C ⟶ 𝟙` and `eB : B ⊗ D ⟶ 𝟙`. -/
private theorem dual_tensor_eval_coher
    {𝒞 : Type*} [Category 𝒞] [MonoidalCategory 𝒞] [SymmetricCategory 𝒞]
    (A B C D : 𝒞) (eA : A ⊗ C ⟶ 𝟙_ 𝒞) (eB : B ⊗ D ⟶ 𝟙_ 𝒞) :
    (β_ B A).inv ▷ (C ⊗ D) ≫
      (α_ B A (C ⊗ D)).hom ≫
      B ◁ ((α_ A C D).inv ≫ eA ▷ D ≫ (λ_ D).hom) ≫
      eB =
    (α_ A B (C ⊗ D)).hom ≫
      A ◁ ((α_ B C D).inv ≫ (β_ B C).hom ▷ D ≫ (α_ C B D).hom) ≫
      (α_ A C (B ⊗ D)).inv ≫
      (eA ⊗ₘ eB) ≫
      (λ_ (𝟙_ 𝒞)).hom := by
  have hswap : (B ◁ eA) ▷ D =
      ((β_ B (A ⊗ C)).hom ▷ D) ≫ ((eA ▷ B) ▷ D) ≫ ((β_ (𝟙_ 𝒞) B).hom ▷ D) := by
    rw [← MonoidalCategory.comp_whiskerRight, ← MonoidalCategory.comp_whiskerRight]
    congr 1
    have hnat := BraidedCategory.braiding_naturality_right B eA
    rw [← Category.assoc, ← hnat, Category.assoc, SymmetricCategory.symmetry, Category.comp_id]
  have hlhs :
      B ◁ ((α_ A C D).inv ≫ eA ▷ D ≫ (λ_ D).hom) =
        B ◁ (α_ A C D).inv ≫ (α_ B (A ⊗ C) D).inv ≫ ((B ◁ eA) ▷ D) ≫
          (α_ B (𝟙_ 𝒞) D).hom ≫ B ◁ (λ_ D).hom := by
    simp only [MonoidalCategory.whiskerLeft_comp]
    congr 1
    have := MonoidalCategory.associator_inv_naturality_middle B eA D
    rw [← Category.assoc, ← this, Category.assoc, Iso.inv_hom_id_assoc]
  have heAB : (eA ⊗ₘ eB) ≫ (λ_ (𝟙_ 𝒞)).hom =
      eA ▷ (B ⊗ D) ≫ (λ_ (B ⊗ D)).hom ≫ eB := by
    rw [MonoidalCategory.tensorHom_def, Category.assoc, MonoidalCategory.leftUnitor_naturality]
  rw [heAB, hlhs, hswap]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  have hunit_B : (α_ B (𝟙_ 𝒞) D).hom ≫ B ◁ (λ_ D).hom = (ρ_ B).hom ▷ D := by
    rw [← MonoidalCategory.triangle]
  have hunit_l : ((β_ (𝟙_ 𝒞) B).hom ▷ D) ≫ (ρ_ B).hom ▷ D = (λ_ B).hom ▷ D := by
    rw [← MonoidalCategory.comp_whiskerRight]
    congr 1
    exact braiding_rightUnitor B
  have hunit_tail : (α_ B (𝟙_ 𝒞) D).hom ≫ B ◁ (λ_ D).hom = (ρ_ B).hom ▷ D := hunit_B
  have heA_tail : ((eA ▷ B) ▷ D) ≫ (λ_ B).hom ▷ D =
      (α_ (A ⊗ C) B D).hom ≫ eA ▷ (B ⊗ D) ≫ (λ_ (B ⊗ D)).hom := by
    have h1 : (λ_ (B ⊗ D)).hom = (α_ (𝟙_ 𝒞) B D).inv ≫ (λ_ B).hom ▷ D := by simp
    rw [h1, ← Category.assoc,
      show (α_ (A ⊗ C) B D).hom ≫ eA ▷ (B ⊗ D) = ((eA ▷ B) ▷ D) ≫ (α_ (𝟙_ 𝒞) B D).hom from
        (MonoidalCategory.associator_naturality_left eA B D).symm]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
  have hpent1 :
      (α_ B A (C ⊗ D)).hom ≫ B ◁ (α_ A C D).inv ≫ (α_ B (A ⊗ C) D).inv =
        (α_ (B ⊗ A) C D).inv ≫ (α_ B A C).hom ▷ D := by
    have hp := MonoidalCategory.pentagon B A C D
    apply (cancel_epi (α_ (B ⊗ A) C D).hom).mp
    simp only [Iso.hom_inv_id_assoc]
    apply (cancel_mono (α_ B (A ⊗ C) D).hom).mp
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    apply (cancel_mono (B ◁ (α_ A C D).hom)).mp
    simpa only [Category.assoc, ← MonoidalCategory.whiskerLeft_comp, Iso.inv_hom_id,
      MonoidalCategory.whiskerLeft_id, Category.comp_id] using hp.symm
  have hhex : (α_ B A C).hom ≫ (β_ B (A ⊗ C)).hom =
      (β_ B A).hom ▷ C ≫ (α_ A B C).hom ≫ A ◁ (β_ B C).hom ≫ (α_ A C B).inv := by
    have h := BraidedCategory.hexagon_forward B A C
    rw [← Category.assoc] at h
    have := congrArg (· ≫ (α_ A C B).inv) h
    simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id] using this
  have hfront :
      (β_ B A).inv ▷ (C ⊗ D) ≫ (α_ B A (C ⊗ D)).hom ≫
        B ◁ (α_ A C D).inv ≫ (α_ B (A ⊗ C) D).inv ≫
        (β_ B (A ⊗ C)).hom ▷ D ≫ (α_ (A ⊗ C) B D).hom =
      (α_ A B (C ⊗ D)).hom ≫
        A ◁ (α_ B C D).inv ≫ A ◁ ((β_ B C).hom ▷ D) ≫ A ◁ (α_ C B D).hom ≫
        (α_ A C (B ⊗ D)).inv := by
    rw [show (β_ B A).inv ▷ (C ⊗ D) ≫ (α_ B A (C ⊗ D)).hom ≫ B ◁ (α_ A C D).inv ≫
          (α_ B (A ⊗ C) D).inv ≫ (β_ B (A ⊗ C)).hom ▷ D ≫ (α_ (A ⊗ C) B D).hom =
        (β_ B A).inv ▷ (C ⊗ D) ≫
          ((α_ B A (C ⊗ D)).hom ≫ B ◁ (α_ A C D).inv ≫ (α_ B (A ⊗ C) D).inv) ≫
          (β_ B (A ⊗ C)).hom ▷ D ≫ (α_ (A ⊗ C) B D).hom by simp only [Category.assoc]]
    rw [hpent1]
    simp only [Category.assoc]
    rw [← MonoidalCategory.comp_whiskerRight_assoc, hhex]
    simp only [MonoidalCategory.comp_whiskerRight, Category.assoc]
    rw [← Category.assoc ((β_ B A).inv ▷ (C ⊗ D)),
      MonoidalCategory.associator_inv_naturality_left, Category.assoc]
    rw [← MonoidalCategory.comp_whiskerRight_assoc ((β_ B A).inv ▷ C) ((β_ B A).hom ▷ C)]
    rw [← MonoidalCategory.comp_whiskerRight (β_ B A).inv (β_ B A).hom]
    simp only [Iso.inv_hom_id, MonoidalCategory.id_whiskerRight, Category.id_comp]
    -- Now pure pentagon identity:
    have hp2 : (α_ (A ⊗ B) C D).inv ≫ (α_ A B C).hom ▷ D =
        (α_ A B (C ⊗ D)).hom ≫ A ◁ (α_ B C D).inv ≫ (α_ A (B ⊗ C) D).inv := by
      have hp := MonoidalCategory.pentagon A B C D
      apply (cancel_epi (α_ (A ⊗ B) C D).hom).mp
      simp only [Iso.hom_inv_id_assoc]
      apply (cancel_mono (α_ A (B ⊗ C) D).hom).mp
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
      apply (cancel_mono (A ◁ (α_ B C D).hom)).mp
      simpa only [Category.assoc, ← MonoidalCategory.whiskerLeft_comp, Iso.inv_hom_id,
        MonoidalCategory.whiskerLeft_id, Category.comp_id] using hp
    have hp3 : (α_ A C B).inv ▷ D ≫ (α_ (A ⊗ C) B D).hom =
        (α_ A (C ⊗ B) D).hom ≫ A ◁ (α_ C B D).hom ≫ (α_ A C (B ⊗ D)).inv := by
      have hp := MonoidalCategory.pentagon A C B D
      apply (cancel_epi ((α_ A C B).hom ▷ D)).mp
      simp only [← MonoidalCategory.comp_whiskerRight_assoc, Iso.hom_inv_id,
        MonoidalCategory.id_whiskerRight, Category.id_comp]
      apply (cancel_mono (α_ A C (B ⊗ D)).hom).mp
      simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id] using hp.symm
    have hnat : (α_ A (B ⊗ C) D).inv ≫ (A ◁ (β_ B C).hom) ▷ D =
        A ◁ ((β_ B C).hom ▷ D) ≫ (α_ A (C ⊗ B) D).inv := by
      exact (MonoidalCategory.associator_inv_naturality_middle A (β_ B C).hom D).symm
    rw [show (α_ (A ⊗ B) C D).inv ≫ (α_ A B C).hom ▷ D ≫ (A ◁ (β_ B C).hom) ▷ D ≫ (α_ A C B).inv ▷ D ≫
          (α_ (A ⊗ C) B D).hom =
        ((α_ (A ⊗ B) C D).inv ≫ (α_ A B C).hom ▷ D) ≫ (A ◁ (β_ B C).hom) ▷ D ≫
          ((α_ A C B).inv ▷ D ≫ (α_ (A ⊗ C) B D).hom) by simp only [Category.assoc]]
    rw [hp2, hp3]
    simp only [Category.assoc]
    rw [← Category.assoc (α_ A (B ⊗ C) D).inv, hnat]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [← Category.assoc ((α_ B (𝟙_ 𝒞) D).hom), hunit_tail]
  rw [← Category.assoc ((β_ (𝟙_ 𝒞) B).hom ▷ D), hunit_l]
  rw [← Category.assoc ((eA ▷ B) ▷ D), heA_tail]
  simp only [Category.assoc]
  have := congrArg (· ≫ eA ▷ (B ⊗ D) ≫ (λ_ (B ⊗ D)).hom ≫ eB) hfront
  simpa only [Category.assoc] using this

/-- The product evaluation pairing `flfEvalTensor E L` agrees with `flfEval (E ⊗ L)`
via `finiteLocallyFree_dualTensorIso E L`. -/
theorem flfEvalTensor_comp_dualTensorIso {T : Scheme.{u}}
    (E L : FiniteLocallyFreeSheaf T) :
    let μEL : E.obj ⊗ L.obj ≅ (E ⊗ L).obj :=
      Functor.Monoidal.μIso (Scheme.Modules.isFiniteLocallyFree T).ι E L
    let μDL : E.dual.obj ⊗ L.dual.obj ≅ (E.dual ⊗ L.dual).obj :=
      Functor.Monoidal.μIso (Scheme.Modules.isFiniteLocallyFree T).ι E.dual L.dual
    (μEL.hom ⊗ₘ (μDL.hom ≫ (finiteLocallyFree_dualTensorIso E L).inv.hom)) ≫
      flfEval (E ⊗ L) =
    flfEvalTensor E L := by
  intro μEL μDL
  have hcomp_inv :
      (μDL.hom ≫ (finiteLocallyFree_dualTensorIso E L).inv.hom) ≫
        eqToHom (FiniteLocallyFreeSheaf.dual_obj (E ⊗ L)) =
      (TauCeti.dualTensorIhom (C := T.Modules) E.obj).app L.dual.obj ≫
        (ihom E.obj).map (eqToHom (FiniteLocallyFreeSheaf.dual_obj L)) ≫
        (ihomTensorIso E.obj L.obj).inv ≫
        (ihomPreIso μEL).inv :=
    finiteLocallyFree_dualTensorIso_inv_hom E L
  rw [flfEval, MonoidalCategory.tensorHom_def, Category.assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc,
    ← Category.assoc, ← MonoidalCategory.whisker_exchange, Category.assoc,
    hcomp_inv]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [ihomPreIso_inv_ev μEL]
  rw [ihomTensorIso_inv_ev E.obj L.obj]
  simp only [eqToHom_refl, CategoryTheory.Functor.map_id, MonoidalCategory.whiskerLeft_id,
    Category.id_comp, MonoidalCategory.whisker_exchange_assoc,
    MonoidalCategory.associator_naturality_right_assoc]
  rw [← MonoidalCategory.whiskerLeft_comp_assoc,
    TauCeti.whiskerLeft_dualTensorIhom_app_comp_ev E.obj ((ihom L.obj).obj (𝟙_ T.Modules))]
  simp only [Category.assoc, MonoidalCategory.whiskerLeft_comp]
  dsimp only [flfEvalTensor, flfEval]
  simp only [eqToHom_refl, MonoidalCategory.whiskerLeft_id, Category.id_comp]
  simpa only [MonoidalCategory.whiskerLeft_comp, Category.assoc] using
    dual_tensor_eval_coher E.obj L.obj
      ((ihom E.obj).obj (𝟙_ T.Modules)) ((ihom L.obj).obj (𝟙_ T.Modules))
      ((ihom.ev E.obj).app (𝟙_ T.Modules)) ((ihom.ev L.obj).app (𝟙_ T.Modules))

/-- A braided strong monoidal functor preserves the product evaluation pairing `flfEvalTensor`. -/
private theorem flfEvalTensor_map_monoidal
    {𝒞 𝒟 : Type*} [Category 𝒞] [MonoidalCategory 𝒞] [SymmetricCategory 𝒞]
    [Category 𝒟] [MonoidalCategory 𝒟] [SymmetricCategory 𝒟]
    (F : 𝒞 ⥤ 𝒟) [F.Braided]
    (A B C D : 𝒞) (eA : A ⊗ C ⟶ 𝟙_ 𝒞) (eB : B ⊗ D ⟶ 𝟙_ 𝒞) :
    (Functor.LaxMonoidal.μ F A B ⊗ₘ Functor.LaxMonoidal.μ F C D) ≫
      Functor.LaxMonoidal.μ F (A ⊗ B) (C ⊗ D) ≫
      F.map ((α_ A B (C ⊗ D)).hom ≫
        A ◁ ((α_ B C D).inv ≫ (β_ B C).hom ▷ D ≫ (α_ C B D).hom) ≫
        (α_ A C (B ⊗ D)).inv ≫ (eA ⊗ₘ eB) ≫ (λ_ (𝟙_ 𝒞)).hom) ≫
      Functor.OplaxMonoidal.η F =
    (α_ (F.obj A) (F.obj B) (F.obj C ⊗ F.obj D)).hom ≫
      F.obj A ◁ ((α_ (F.obj B) (F.obj C) (F.obj D)).inv ≫
        (β_ (F.obj B) (F.obj C)).hom ▷ F.obj D ≫ (α_ (F.obj C) (F.obj B) (F.obj D)).hom) ≫
      (α_ (F.obj A) (F.obj C) (F.obj B ⊗ F.obj D)).inv ≫
      ((Functor.LaxMonoidal.μ F A C ≫ F.map eA ≫ Functor.OplaxMonoidal.η F) ⊗ₘ
       (Functor.LaxMonoidal.μ F B D ≫ F.map eB ≫ Functor.OplaxMonoidal.η F)) ≫
      (λ_ (𝟙_ 𝒟)).hom := by
  have hassoc_inv : ∀ (X Y Z : 𝒞),
      F.obj X ◁ Functor.LaxMonoidal.μ F Y Z ≫
        Functor.LaxMonoidal.μ F X (Y ⊗ Z) ≫
        F.map (α_ X Y Z).inv =
      (α_ (F.obj X) (F.obj Y) (F.obj Z)).inv ≫
        Functor.LaxMonoidal.μ F X Y ▷ F.obj Z ≫
        Functor.LaxMonoidal.μ F (X ⊗ Y) Z := by
    intro X Y Z
    have ha := Functor.LaxMonoidal.associativity F X Y Z
    apply (cancel_mono (F.map (α_ X Y Z).hom)).mp
    simp only [Category.assoc, ← F.map_comp, Iso.inv_hom_id, F.map_id, Category.comp_id]
    apply (cancel_epi (α_ (F.obj X) (F.obj Y) (F.obj Z)).hom).mp
    simp only [Iso.hom_inv_id_assoc]
    exact ha.symm
  have hmid :
      F.obj B ◁ Functor.LaxMonoidal.μ F C D ≫
        Functor.LaxMonoidal.μ F B (C ⊗ D) ≫
        F.map ((α_ B C D).inv ≫ (β_ B C).hom ▷ D ≫ (α_ C B D).hom) =
      (α_ (F.obj B) (F.obj C) (F.obj D)).inv ≫
        (β_ (F.obj B) (F.obj C)).hom ▷ F.obj D ≫
        (α_ (F.obj C) (F.obj B) (F.obj D)).hom ≫
        F.obj C ◁ Functor.LaxMonoidal.μ F B D ≫
        Functor.LaxMonoidal.μ F C (B ⊗ D) := by
    simp only [Functor.map_comp]
    rw [show F.obj B ◁ Functor.LaxMonoidal.μ F C D ≫ Functor.LaxMonoidal.μ F B (C ⊗ D) ≫
          F.map (α_ B C D).inv ≫ F.map ((β_ B C).hom ▷ D) ≫ F.map (α_ C B D).hom =
        (F.obj B ◁ Functor.LaxMonoidal.μ F C D ≫ Functor.LaxMonoidal.μ F B (C ⊗ D) ≫
          F.map (α_ B C D).inv) ≫ F.map ((β_ B C).hom ▷ D) ≫ F.map (α_ C B D).hom by
      simp only [Category.assoc]]
    rw [hassoc_inv B C D]
    simp only [Category.assoc]
    rw [← Functor.LaxMonoidal.μ_natural_left_assoc]
    rw [← MonoidalCategory.comp_whiskerRight_assoc, Functor.LaxBraided.braided B C,
      MonoidalCategory.comp_whiskerRight_assoc]
    rw [Functor.LaxMonoidal.associativity F C B D]
  have hswap :
      (Functor.LaxMonoidal.μ F A B ⊗ₘ Functor.LaxMonoidal.μ F C D) ≫
        Functor.LaxMonoidal.μ F (A ⊗ B) (C ⊗ D) ≫
        F.map ((α_ A B (C ⊗ D)).hom ≫
          A ◁ ((α_ B C D).inv ≫ (β_ B C).hom ▷ D ≫ (α_ C B D).hom) ≫
          (α_ A C (B ⊗ D)).inv) =
      (α_ (F.obj A) (F.obj B) (F.obj C ⊗ F.obj D)).hom ≫
        F.obj A ◁ ((α_ (F.obj B) (F.obj C) (F.obj D)).inv ≫
          (β_ (F.obj B) (F.obj C)).hom ▷ F.obj D ≫ (α_ (F.obj C) (F.obj B) (F.obj D)).hom) ≫
        (α_ (F.obj A) (F.obj C) (F.obj B ⊗ F.obj D)).inv ≫
        (Functor.LaxMonoidal.μ F A C ⊗ₘ Functor.LaxMonoidal.μ F B D) ≫
        Functor.LaxMonoidal.μ F (A ⊗ C) (B ⊗ D) := by
    simp only [Functor.map_comp, MonoidalCategory.tensorHom_def, Category.assoc]
    rw [← MonoidalCategory.whisker_exchange_assoc,
      Functor.LaxMonoidal.associativity_assoc F A B (C ⊗ D),
      MonoidalCategory.associator_naturality_right_assoc]
    rw [show F.obj A ◁ F.obj B ◁ Functor.LaxMonoidal.μ F C D ≫
          F.obj A ◁ Functor.LaxMonoidal.μ F B (C ⊗ D) ≫
          Functor.LaxMonoidal.μ F A (B ⊗ (C ⊗ D)) ≫
          F.map (A ◁ ((α_ B C D).inv ≫ (β_ B C).hom ▷ D ≫ (α_ C B D).hom)) ≫
          F.map (α_ A C (B ⊗ D)).inv =
        F.obj A ◁ (F.obj B ◁ Functor.LaxMonoidal.μ F C D ≫
          Functor.LaxMonoidal.μ F B (C ⊗ D) ≫
          F.map ((α_ B C D).inv ≫ (β_ B C).hom ▷ D ≫ (α_ C B D).hom)) ≫
          Functor.LaxMonoidal.μ F A (C ⊗ (B ⊗ D)) ≫
          F.map (α_ A C (B ⊗ D)).inv by
      simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc,
        Functor.LaxMonoidal.μ_natural_right_assoc]]
    rw [hmid]
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [hassoc_inv A C (B ⊗ D)]
    simp only [MonoidalCategory.associator_inv_naturality_right_assoc]
    rw [← MonoidalCategory.whisker_exchange_assoc]
  simp only [Functor.map_comp, Category.assoc]
  have h1 :
      (Functor.LaxMonoidal.μ F A B ⊗ₘ Functor.LaxMonoidal.μ F C D) ≫
        Functor.LaxMonoidal.μ F (A ⊗ B) (C ⊗ D) ≫
        F.map ((α_ A B (C ⊗ D)).hom ≫
          A ◁ ((α_ B C D).inv ≫ (β_ B C).hom ▷ D ≫ (α_ C B D).hom) ≫
          (α_ A C (B ⊗ D)).inv) ≫
        F.map (eA ⊗ₘ eB) ≫ F.map (λ_ (𝟙_ 𝒞)).hom ≫ Functor.OplaxMonoidal.η F =
      (α_ (F.obj A) (F.obj B) (F.obj C ⊗ F.obj D)).hom ≫
        F.obj A ◁ ((α_ (F.obj B) (F.obj C) (F.obj D)).inv ≫
          (β_ (F.obj B) (F.obj C)).hom ▷ F.obj D ≫ (α_ (F.obj C) (F.obj B) (F.obj D)).hom) ≫
        (α_ (F.obj A) (F.obj C) (F.obj B ⊗ F.obj D)).inv ≫
        (Functor.LaxMonoidal.μ F A C ⊗ₘ Functor.LaxMonoidal.μ F B D) ≫
        Functor.LaxMonoidal.μ F (A ⊗ C) (B ⊗ D) ≫
        F.map (eA ⊗ₘ eB) ≫ F.map (λ_ (𝟙_ 𝒞)).hom ≫ Functor.OplaxMonoidal.η F := by
    have := congrArg (· ≫ F.map (eA ⊗ₘ eB) ≫ F.map (λ_ (𝟙_ 𝒞)).hom ≫ Functor.OplaxMonoidal.η F) hswap
    simpa only [Category.assoc] using this
  have htail :
      Functor.LaxMonoidal.μ F (A ⊗ C) (B ⊗ D) ≫
        F.map (eA ⊗ₘ eB) ≫ F.map (λ_ (𝟙_ 𝒞)).hom ≫ Functor.OplaxMonoidal.η F =
      (F.map eA ⊗ₘ F.map eB) ≫
        (Functor.OplaxMonoidal.η F ⊗ₘ Functor.OplaxMonoidal.η F) ≫
        (λ_ (𝟙_ 𝒟)).hom := by
    rw [← Functor.LaxMonoidal.μ_natural_assoc]
    have hunit : Functor.LaxMonoidal.μ F (𝟙_ 𝒞) (𝟙_ 𝒞) ≫ F.map (λ_ (𝟙_ 𝒞)).hom ≫
          Functor.OplaxMonoidal.η F =
        (Functor.OplaxMonoidal.η F ⊗ₘ Functor.OplaxMonoidal.η F) ≫ (λ_ (𝟙_ 𝒟)).hom := by
      have hl : (λ_ (F.obj (𝟙_ 𝒞))).hom =
          Functor.LaxMonoidal.ε F ▷ F.obj (𝟙_ 𝒞) ≫
            Functor.LaxMonoidal.μ F (𝟙_ 𝒞) (𝟙_ 𝒞) ≫ F.map (λ_ (𝟙_ 𝒞)).hom :=
        Functor.LaxMonoidal.left_unitality F (𝟙_ 𝒞)
      apply (cancel_epi (Functor.LaxMonoidal.ε F ▷ F.obj (𝟙_ 𝒞))).mp
      rw [show Functor.LaxMonoidal.ε F ▷ F.obj (𝟙_ 𝒞) ≫
            Functor.LaxMonoidal.μ F (𝟙_ 𝒞) (𝟙_ 𝒞) ≫ F.map (λ_ (𝟙_ 𝒞)).hom ≫
            Functor.OplaxMonoidal.η F =
          (Functor.LaxMonoidal.ε F ▷ F.obj (𝟙_ 𝒞) ≫
            Functor.LaxMonoidal.μ F (𝟙_ 𝒞) (𝟙_ 𝒞) ≫ F.map (λ_ (𝟙_ 𝒞)).hom) ≫
            Functor.OplaxMonoidal.η F by simp only [Category.assoc], ← hl]
      rw [MonoidalCategory.tensorHom_def, Category.assoc,
        MonoidalCategory.leftUnitor_naturality,
        ← MonoidalCategory.comp_whiskerRight_assoc,
        Functor.Monoidal.ε_η, MonoidalCategory.id_whiskerRight, Category.id_comp]
    exact congrArg ((F.map eA ⊗ₘ F.map eB) ≫ ·) hunit
  have hcombine :
      ((Functor.LaxMonoidal.μ F A C ≫ F.map eA ≫ Functor.OplaxMonoidal.η F) ⊗ₘ
       (Functor.LaxMonoidal.μ F B D ≫ F.map eB ≫ Functor.OplaxMonoidal.η F)) =
      (Functor.LaxMonoidal.μ F A C ⊗ₘ Functor.LaxMonoidal.μ F B D) ≫
        (F.map eA ⊗ₘ F.map eB) ≫
        (Functor.OplaxMonoidal.η F ⊗ₘ Functor.OplaxMonoidal.η F) := by
    simp only [MonoidalCategory.tensorHom_comp_tensorHom]
  rw [hcombine]
  have hL :
      (Functor.LaxMonoidal.μ F A B ⊗ₘ Functor.LaxMonoidal.μ F C D) ≫
        Functor.LaxMonoidal.μ F (A ⊗ B) (C ⊗ D) ≫
        F.map (α_ A B (C ⊗ D)).hom ≫
        F.map (A ◁ ((α_ B C D).inv ≫ (β_ B C).hom ▷ D ≫ (α_ C B D).hom)) ≫
        F.map (α_ A C (B ⊗ D)).inv ≫
        F.map (eA ⊗ₘ eB) ≫ F.map (λ_ (𝟙_ 𝒞)).hom ≫ Functor.OplaxMonoidal.η F =
      (Functor.LaxMonoidal.μ F A B ⊗ₘ Functor.LaxMonoidal.μ F C D) ≫
        Functor.LaxMonoidal.μ F (A ⊗ B) (C ⊗ D) ≫
        F.map ((α_ A B (C ⊗ D)).hom ≫
          A ◁ ((α_ B C D).inv ≫ (β_ B C).hom ▷ D ≫ (α_ C B D).hom) ≫
          (α_ A C (B ⊗ D)).inv) ≫
        F.map (eA ⊗ₘ eB) ≫ F.map (λ_ (𝟙_ 𝒞)).hom ≫ Functor.OplaxMonoidal.η F := by
    simp only [Functor.map_comp, Category.assoc]
  rw [hL, h1]
  simp only [Category.assoc]
  rw [htail]

/-- Naturality of the middle-swap associator-braiding isomorphism in any symmetric monoidal
category. -/
private theorem tensor_mid_naturality
    {𝒞 : Type*} [Category 𝒞] [MonoidalCategory 𝒞] [SymmetricCategory 𝒞]
    {A A' B B' C C' D D' : 𝒞}
    (fA : A ⟶ A') (fB : B ⟶ B') (fC : C ⟶ C') (fD : D ⟶ D') :
    ((fA ⊗ₘ fB) ⊗ₘ (fC ⊗ₘ fD)) ≫
      (α_ A' B' (C' ⊗ D')).hom ≫
      A' ◁ ((α_ B' C' D').inv ≫ (β_ B' C').hom ▷ D' ≫ (α_ C' B' D').hom) ≫
      (α_ A' C' (B' ⊗ D')).inv =
    (α_ A B (C ⊗ D)).hom ≫
      A ◁ ((α_ B C D).inv ≫ (β_ B C).hom ▷ D ≫ (α_ C B D).hom) ≫
      (α_ A C (B ⊗ D)).inv ≫
      ((fA ⊗ₘ fC) ⊗ₘ (fB ⊗ₘ fD)) := by
  have h1 := MonoidalCategory.associator_naturality fA fB (fC ⊗ₘ fD)
  have h2 := MonoidalCategory.associator_inv_naturality fB fC fD
  have h3 := BraidedCategory.braiding_naturality fB fC
  have h4 := MonoidalCategory.associator_naturality fC fB fD
  have h5 := MonoidalCategory.associator_inv_naturality fA fC (fB ⊗ₘ fD)
  have hmid :
      (fB ⊗ₘ (fC ⊗ₘ fD)) ≫ (α_ B' C' D').inv ≫ (β_ B' C').hom ▷ D' ≫ (α_ C' B' D').hom =
      (α_ B C D).inv ≫ (β_ B C).hom ▷ D ≫ (α_ C B D).hom ≫ (fC ⊗ₘ (fB ⊗ₘ fD)) := by
    rw [← Category.assoc, h2, Category.assoc]
    rw [← Category.assoc ((fB ⊗ₘ fC) ⊗ₘ fD)]
    rw [show ((fB ⊗ₘ fC) ⊗ₘ fD) ≫ (β_ B' C').hom ▷ D' =
          ((β_ B C).hom ▷ D) ≫ ((fC ⊗ₘ fB) ⊗ₘ fD) by
      rw [← MonoidalCategory.tensorHom_id, ← MonoidalCategory.tensorHom_id,
        MonoidalCategory.tensorHom_comp_tensorHom,
        MonoidalCategory.tensorHom_comp_tensorHom, h3, Category.comp_id, Category.id_comp]]
    rw [Category.assoc, h4]
  rw [← Category.assoc, h1, Category.assoc]
  rw [← Category.assoc (fA ⊗ₘ (fB ⊗ₘ (fC ⊗ₘ fD)))]
  rw [show (fA ⊗ₘ (fB ⊗ₘ (fC ⊗ₘ fD))) ≫
        (A' ◁ ((α_ B' C' D').inv ≫ (β_ B' C').hom ▷ D' ≫ (α_ C' B' D').hom)) =
      (fA ⊗ₘ ((fB ⊗ₘ (fC ⊗ₘ fD)) ≫ ((α_ B' C' D').inv ≫ (β_ B' C').hom ▷ D' ≫ (α_ C' B' D').hom))) by
    rw [← MonoidalCategory.id_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom, Category.comp_id]]
  rw [hmid]
  rw [show (fA ⊗ₘ ((α_ B C D).inv ≫ (β_ B C).hom ▷ D ≫ (α_ C B D).hom ≫ (fC ⊗ₘ (fB ⊗ₘ fD)))) =
      (A ◁ ((α_ B C D).inv ≫ (β_ B C).hom ▷ D ≫ (α_ C B D).hom)) ≫
        (fA ⊗ₘ (fC ⊗ₘ (fB ⊗ₘ fD))) by
    rw [← MonoidalCategory.id_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom,
      Category.id_comp]
    simp only [Category.assoc]]
  simp only [Category.assoc, h5]

/-- Evaluation pairing is dinatural with respect to `FiniteLocallyFreeSheaf.dualFunctor.map`. -/
private theorem flfEval_dualFunctor_map {T : Scheme.{u}} {A B : FiniteLocallyFreeSheaf T} (φ : A ⟶ B) :
    (A.obj ◁ (FiniteLocallyFreeSheaf.dualFunctor.map φ.op).hom) ≫ flfEval A =
    (φ.hom ▷ B.dual.obj) ≫ flfEval B := by
  dsimp only [flfEval]
  simp only [FiniteLocallyFreeSheaf.dualFunctor_map_hom, eqToHom_refl,
    MonoidalCategory.whiskerLeft_id, Category.id_comp]
  exact MonoidalClosed.id_tensor_pre_app_comp_ev φ.hom (𝟙_ T.Modules)

/-- `finiteLocallyFree_dualTensorIso` is natural with respect to pullback along `g : T' ⟶ T`,
expressed on underlying `Scheme.Modules`. -/
theorem finiteLocallyFree_dualTensorIso_naturality {T' T : Scheme.{u}} (g : T' ⟶ T)
    (E L : FiniteLocallyFreeSheaf T) :
    let pb := FiniteLocallyFreeSheaf.pullback g
    let μDL_T : E.dual.obj ⊗ L.dual.obj ≅ (E.dual ⊗ L.dual).obj :=
      Functor.Monoidal.μIso (Scheme.Modules.isFiniteLocallyFree T).ι E.dual L.dual
    let μEL_T : E.obj ⊗ L.obj ≅ (E ⊗ L).obj :=
      Functor.Monoidal.μIso (Scheme.Modules.isFiniteLocallyFree T).ι E L
    let μDL_T' : (pb.obj E).dual.obj ⊗ (pb.obj L).dual.obj ≅ ((pb.obj E).dual ⊗ (pb.obj L).dual).obj :=
      Functor.Monoidal.μIso (Scheme.Modules.isFiniteLocallyFree T').ι (pb.obj E).dual (pb.obj L).dual
    let μEL_T' : (pb.obj E).obj ⊗ (pb.obj L).obj ≅ (pb.obj E ⊗ pb.obj L).obj :=
      Functor.Monoidal.μIso (Scheme.Modules.isFiniteLocallyFree T').ι (pb.obj E) (pb.obj L)
    let p_E : (Scheme.Modules.pullback g).obj E.obj ≅ (pb.obj E).obj :=
      eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj g E).symm
    let p_L : (Scheme.Modules.pullback g).obj L.obj ≅ (pb.obj L).obj :=
      eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj g L).symm
    let p_Ed : (Scheme.Modules.pullback g).obj E.dual.obj ≅ (pb.obj E).dual.obj :=
      eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj g E.dual).symm ≪≫
        (ObjectProperty.ι _).mapIso (FiniteLocallyFreeSheaf.pullbackDualIso g E)
    let p_Ld : (Scheme.Modules.pullback g).obj L.dual.obj ≅ (pb.obj L).dual.obj :=
      eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj g L.dual).symm ≪≫
        (ObjectProperty.ι _).mapIso (FiniteLocallyFreeSheaf.pullbackDualIso g L)
    let p_ELd : (Scheme.Modules.pullback g).obj (E ⊗ L).dual.obj ≅ (pb.obj E ⊗ pb.obj L).dual.obj :=
      eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj g (E ⊗ L).dual).symm ≪≫
        (ObjectProperty.ι _).mapIso (FiniteLocallyFreeSheaf.pullbackDualIso g (E ⊗ L)) ≪≫
        (ObjectProperty.ι _).mapIso
          (FiniteLocallyFreeSheaf.dualFunctor.mapIso
            (ObjectProperty.isoMk (Scheme.Modules.isFiniteLocallyFree T')
              (μEL_T'.symm ≪≫ (MonoidalCategory.tensorIso p_E.symm p_L.symm) ≪≫
                (Functor.Monoidal.μIso (Scheme.Modules.pullback g) E.obj L.obj) ≪≫
                (Scheme.Modules.pullback g).mapIso μEL_T ≪≫
                eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj g (E ⊗ L)).symm)).op)
    (Scheme.Modules.pullback g).map ((finiteLocallyFree_dualTensorIso E L).hom.hom ≫ μDL_T.inv) ≫
      Functor.OplaxMonoidal.δ (Scheme.Modules.pullback g) E.dual.obj L.dual.obj ≫
      (p_Ed.hom ⊗ₘ p_Ld.hom) =
    p_ELd.hom ≫ (finiteLocallyFree_dualTensorIso (pb.obj E) (pb.obj L)).hom.hom ≫ μDL_T'.inv := by
  intro pb μDL_T μEL_T μDL_T' μEL_T' p_E p_L p_Ed p_Ld p_ELd
  let dT' := finiteLocallyFree_dualTensorIso (pb.obj E) (pb.obj L)
  apply (cancel_mono (μDL_T'.hom ≫ dT'.inv.hom)).mp
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  have hcancel : dT'.hom.hom ≫ dT'.inv.hom = 𝟙 _ :=
    congrArg (fun φ => φ.hom) dT'.hom_inv_id
  rw [hcancel, Category.comp_id]
  apply flf_dual_hom_ext (pb.obj E ⊗ pb.obj L)
  apply (cancel_epi (μEL_T'.hom ▷ _)).mp
  -- Evaluate LHS and RHS against `flfEvalTensor` via `flfEvalTensor_comp_dualTensorIso`
  have hLHS :
      (μEL_T'.hom ▷ (Scheme.Modules.pullback g).obj (E ⊗ L).dual.obj) ≫
        ((pb.obj E ⊗ pb.obj L).obj ◁
          ((Scheme.Modules.pullback g).map ((finiteLocallyFree_dualTensorIso E L).hom.hom ≫ μDL_T.inv) ≫
            Functor.OplaxMonoidal.δ (Scheme.Modules.pullback g) E.dual.obj L.dual.obj ≫
            (p_Ed.hom ⊗ₘ p_Ld.hom) ≫ μDL_T'.hom ≫ dT'.inv.hom)) ≫
        flfEval (pb.obj E ⊗ pb.obj L) =
      ((p_E.inv ⊗ₘ p_L.inv) ≫
        Functor.LaxMonoidal.μ (Scheme.Modules.pullback g) E.obj L.obj) ▷
          (Scheme.Modules.pullback g).obj (E ⊗ L).dual.obj ≫
        Functor.LaxMonoidal.μ (Scheme.Modules.pullback g) (E.obj ⊗ L.obj) (E ⊗ L).dual.obj ≫
        (Scheme.Modules.pullback g).map
          ((μEL_T.hom ▷ (E ⊗ L).dual.obj) ≫ flfEval (E ⊗ L)) ≫
        (Scheme.Modules.pullbackObjUnitIso g).hom := by
    rw [← MonoidalCategory.tensorHom_def_assoc]
    have h1 := flfEvalTensor_comp_dualTensorIso (pb.obj E) (pb.obj L)
    rw [show (μEL_T'.hom ⊗ₘ
          ((Scheme.Modules.pullback g).map ((finiteLocallyFree_dualTensorIso E L).hom.hom ≫ μDL_T.inv) ≫
            Functor.OplaxMonoidal.δ (Scheme.Modules.pullback g) E.dual.obj L.dual.obj ≫
            (p_Ed.hom ⊗ₘ p_Ld.hom) ≫ μDL_T'.hom ≫ dT'.inv.hom)) ≫
          flfEval (pb.obj E ⊗ pb.obj L) =
        (𝟙 _ ⊗ₘ
          ((Scheme.Modules.pullback g).map ((finiteLocallyFree_dualTensorIso E L).hom.hom ≫ μDL_T.inv) ≫
            Functor.OplaxMonoidal.δ (Scheme.Modules.pullback g) E.dual.obj L.dual.obj ≫
            (p_Ed.hom ⊗ₘ p_Ld.hom))) ≫
          flfEvalTensor (pb.obj E) (pb.obj L) by
      rw [← h1]
      have hcomp := (MonoidalCategory.tensorHom_comp_tensorHom
        (𝟙 ((pb.obj E).obj ⊗ (pb.obj L).obj))
        ((Scheme.Modules.pullback g).map ((finiteLocallyFree_dualTensorIso E L).hom.hom ≫ μDL_T.inv) ≫
          Functor.OplaxMonoidal.δ (Scheme.Modules.pullback g) E.dual.obj L.dual.obj ≫
          (p_Ed.hom ⊗ₘ p_Ld.hom))
        μEL_T'.hom
        (μDL_T'.hom ≫ dT'.inv.hom))
      rw [Category.id_comp] at hcomp
      rw [show (μEL_T'.hom ⊗ₘ
            ((Scheme.Modules.pullback g).map ((finiteLocallyFree_dualTensorIso E L).hom.hom ≫ μDL_T.inv) ≫
              Functor.OplaxMonoidal.δ (Scheme.Modules.pullback g) E.dual.obj L.dual.obj ≫
              (p_Ed.hom ⊗ₘ p_Ld.hom) ≫ μDL_T'.hom ≫ dT'.inv.hom)) =
          (𝟙 _ ⊗ₘ
            ((Scheme.Modules.pullback g).map ((finiteLocallyFree_dualTensorIso E L).hom.hom ≫ μDL_T.inv) ≫
              Functor.OplaxMonoidal.δ (Scheme.Modules.pullback g) E.dual.obj L.dual.obj ≫
              (p_Ed.hom ⊗ₘ p_Ld.hom))) ≫
            (μEL_T'.hom ⊗ₘ (μDL_T'.hom ≫ dT'.inv.hom)) from by
        have := hcomp.symm
        simpa only [Category.assoc] using this]
      rw [Category.assoc, h1]]
    -- Apply `flfEval_pullbackDualIso` on `E` and `L` via `flfEvalTensor_map_monoidal`.
    let F := Scheme.Modules.pullback g
    have hE := flfEval_pullbackDualIso g E
    have hL := flfEval_pullbackDualIso g L
    have hmono := flfEvalTensor_map_monoidal F E.obj L.obj E.dual.obj L.dual.obj
      (flfEval E) (flfEval L)
    have hEvalT := flfEvalTensor_comp_dualTensorIso E L
    have hmid :
        ((p_E.hom ⊗ₘ p_L.hom) ⊗ₘ (p_Ed.hom ⊗ₘ p_Ld.hom)) ≫ flfEvalTensor (pb.obj E) (pb.obj L) =
        (Functor.LaxMonoidal.μ F E.obj L.obj ⊗ₘ Functor.LaxMonoidal.μ F E.dual.obj L.dual.obj) ≫
          Functor.LaxMonoidal.μ F (E.obj ⊗ L.obj) (E.dual.obj ⊗ L.dual.obj) ≫
          F.map (flfEvalTensor E L) ≫ (Scheme.Modules.pullbackObjUnitIso g).hom := by
      have hη : Functor.OplaxMonoidal.η F = (Scheme.Modules.pullbackObjUnitIso g).hom :=
        Scheme.Modules.pullback_η g
      dsimp only [flfEvalTensor]
      rw [← hη, hmono]
      have hmid' := tensor_mid_naturality p_E.hom p_L.hom p_Ed.hom p_Ld.hom
      have hmid'' := congrArg (· ≫ (flfEval (pb.obj E) ⊗ₘ flfEval (pb.obj L)) ≫ (λ_ (𝟙_ T'.Modules)).hom) hmid'
      simp only [Category.assoc] at hmid''
      refine hmid''.trans ?_
      simp only [MonoidalCategory.tensorHom_comp_tensorHom_assoc]
      have hE' : (p_E.hom ⊗ₘ p_Ed.hom) ≫ flfEval (pb.obj E) =
          Functor.LaxMonoidal.μ F E.obj E.dual.obj ≫ F.map (flfEval E) ≫ Functor.OplaxMonoidal.η F := by
        rw [hη]; exact hE
      have hL' : (p_L.hom ⊗ₘ p_Ld.hom) ≫ flfEval (pb.obj L) =
          Functor.LaxMonoidal.μ F L.obj L.dual.obj ≫ F.map (flfEval L) ≫ Functor.OplaxMonoidal.η F := by
        rw [hη]; exact hL
      rw [hE', hL']
    have hinv_EL : (p_E.inv ⊗ₘ p_L.inv) ≫ (p_E.hom ⊗ₘ p_L.hom) = 𝟙 _ := by
      rw [MonoidalCategory.tensorHom_comp_tensorHom, p_E.inv_hom_id, p_L.inv_hom_id,
        MonoidalCategory.id_tensorHom_id]
    have hstep := congrArg (((p_E.inv ⊗ₘ p_L.inv) ⊗ₘ
        (F.map ((finiteLocallyFree_dualTensorIso E L).hom.hom ≫ μDL_T.inv) ≫
          Functor.OplaxMonoidal.δ F E.dual.obj L.dual.obj)) ≫ ·) hmid
    rw [MonoidalCategory.tensorHom_comp_tensorHom_assoc, hinv_EL, Category.assoc] at hstep
    rw [hstep, MonoidalCategory.tensorHom_comp_tensorHom_assoc]
    rw [show ((p_E.inv ⊗ₘ p_L.inv) ≫ Functor.LaxMonoidal.μ F E.obj L.obj ⊗ₘ
          (F.map ((finiteLocallyFree_dualTensorIso E L).hom.hom ≫ μDL_T.inv) ≫
            Functor.OplaxMonoidal.δ F E.dual.obj L.dual.obj) ≫
            Functor.LaxMonoidal.μ F E.dual.obj L.dual.obj) =
        ((p_E.inv ⊗ₘ p_L.inv) ≫ Functor.LaxMonoidal.μ F E.obj L.obj ⊗ₘ
          F.map ((finiteLocallyFree_dualTensorIso E L).hom.hom ≫ μDL_T.inv)) by
      congr 1
      rw [Category.assoc, Functor.Monoidal.δ_μ, Category.comp_id]]
    have hEvalT' : flfEvalTensor E L =
        (μEL_T.hom ⊗ₘ (μDL_T.hom ≫ (finiteLocallyFree_dualTensorIso E L).inv.hom)) ≫
          flfEval (E ⊗ L) := hEvalT.symm
    have hd_cancel : (finiteLocallyFree_dualTensorIso E L).hom.hom ≫
        (finiteLocallyFree_dualTensorIso E L).inv.hom = 𝟙 _ :=
      congrArg (fun φ => φ.hom) (finiteLocallyFree_dualTensorIso E L).hom_inv_id
    rw [hEvalT']
    rw [show (μEL_T.hom ⊗ₘ (μDL_T.hom ≫ (finiteLocallyFree_dualTensorIso E L).inv.hom)) =
          (𝟙 (E.obj ⊗ L.obj) ⊗ₘ (μDL_T.hom ≫ (finiteLocallyFree_dualTensorIso E L).inv.hom)) ≫
            (μEL_T.hom ▷ (E ⊗ L).dual.obj) by
      rw [← MonoidalCategory.tensorHom_id, MonoidalCategory.tensorHom_comp_tensorHom,
        Category.id_comp, Category.comp_id]]
    rw [show F.map (((𝟙 (E.obj ⊗ L.obj) ⊗ₘ (μDL_T.hom ≫ (finiteLocallyFree_dualTensorIso E L).inv.hom)) ≫
            μEL_T.hom ▷ (E ⊗ L).dual.obj) ≫ flfEval (E ⊗ L)) =
        F.map (𝟙 (E.obj ⊗ L.obj) ⊗ₘ (μDL_T.hom ≫ (finiteLocallyFree_dualTensorIso E L).inv.hom)) ≫
          F.map (μEL_T.hom ▷ (E ⊗ L).dual.obj ≫ flfEval (E ⊗ L)) by
      rw [Category.assoc, F.map_comp]]
    rw [Category.assoc (F.map _), ← Functor.LaxMonoidal.μ_natural_assoc]
    simp only [MonoidalCategory.tensorHom_comp_tensorHom_assoc, Category.assoc]
    rw [show (F.map ((finiteLocallyFree_dualTensorIso E L).hom.hom ≫ μDL_T.inv) ≫
          F.map (μDL_T.hom ≫ (finiteLocallyFree_dualTensorIso E L).inv.hom)) = 𝟙 _ by
      rw [← F.map_comp, Category.assoc, Iso.inv_hom_id_assoc, hd_cancel, F.map_id]]
    rw [F.map_id, Category.comp_id, MonoidalCategory.tensorHom_id]
  have hRHS :
      (μEL_T'.hom ▷ (Scheme.Modules.pullback g).obj (E ⊗ L).dual.obj) ≫
        ((pb.obj E ⊗ pb.obj L).obj ◁ p_ELd.hom) ≫
        flfEval (pb.obj E ⊗ pb.obj L) =
      ((p_E.inv ⊗ₘ p_L.inv) ≫
        Functor.LaxMonoidal.μ (Scheme.Modules.pullback g) E.obj L.obj) ▷
          (Scheme.Modules.pullback g).obj (E ⊗ L).dual.obj ≫
        Functor.LaxMonoidal.μ (Scheme.Modules.pullback g) (E.obj ⊗ L.obj) (E ⊗ L).dual.obj ≫
        (Scheme.Modules.pullback g).map
          ((μEL_T.hom ▷ (E ⊗ L).dual.obj) ≫ flfEval (E ⊗ L)) ≫
        (Scheme.Modules.pullbackObjUnitIso g).hom := by
    let F := Scheme.Modules.pullback g
    let αIso : pb.obj E ⊗ pb.obj L ≅ pb.obj (E ⊗ L) :=
      ObjectProperty.isoMk (Scheme.Modules.isFiniteLocallyFree T')
        (μEL_T'.symm ≪≫ (MonoidalCategory.tensorIso p_E.symm p_L.symm) ≪≫
          (Functor.Monoidal.μIso F E.obj L.obj) ≪≫
          F.mapIso μEL_T ≪≫
          eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj g (E ⊗ L)).symm)
    have hEL := flfEval_pullbackDualIso g (E ⊗ L)
    have hdin := flfEval_dualFunctor_map αIso.hom
    have hsplit : p_ELd.hom =
        (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj g (E ⊗ L).dual).symm ≫
          (FiniteLocallyFreeSheaf.pullbackDualIso g (E ⊗ L)).hom.hom) ≫
        (FiniteLocallyFreeSheaf.dualFunctor.map αIso.hom.op).hom := rfl
    rw [hsplit]
    erw [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    erw [hdin]
    rw [MonoidalCategory.whisker_exchange_assoc,
      ← Category.assoc _ (αIso.hom.hom ▷ _), ← MonoidalCategory.comp_whiskerRight]
    have hcomp_α : μEL_T'.hom ≫ αIso.hom.hom =
        (p_E.inv ⊗ₘ p_L.inv) ≫ Functor.LaxMonoidal.μ F E.obj L.obj ≫
          F.map μEL_T.hom ≫ eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj g (E ⊗ L)).symm := by
      dsimp only [αIso, ObjectProperty.isoMk]
      simp only [ObjectProperty.homMk_hom, Iso.trans_hom, Iso.symm_hom, MonoidalCategory.tensorIso_hom,
        Functor.Monoidal.μIso_hom, Functor.mapIso_hom, eqToIso.hom, Iso.hom_inv_id_assoc]
    rw [hcomp_α]
    simp only [MonoidalCategory.comp_whiskerRight, Category.assoc]
    rw [← MonoidalCategory.tensorHom_def_assoc]
    rw [hEL]
    rw [← Category.assoc (F.map μEL_T.hom ▷ _),
      show (F.map μEL_T.hom ▷ F.obj (E ⊗ L).dual.obj) ≫
          Functor.LaxMonoidal.μ F (E ⊗ L).obj (E ⊗ L).dual.obj =
        Functor.LaxMonoidal.μ F (E.obj ⊗ L.obj) (E ⊗ L).dual.obj ≫
          F.map (μEL_T.hom ▷ (E ⊗ L).dual.obj) from
        Functor.LaxMonoidal.μ_natural_left F μEL_T.hom (E ⊗ L).dual.obj]
    simp only [Category.assoc, Functor.map_comp]
    rfl
  exact hLHS.trans hRHS.symm

end HodgeAtoms.Stack
