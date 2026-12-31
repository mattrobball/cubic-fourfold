module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.Additive
public import Mathlib.Algebra.Homology.Monoidal
public import Mathlib.CategoryTheory.Monoidal.Preadditive
public import TauCeti.Algebra.Homology.Monoidal.Summand

public section

open CategoryTheory MonoidalCategory HomologicalComplex
open scoped MonoidalCategory

namespace HodgeAtoms

set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

/-- The cochain-level tensor comparison square for a natural transformation between
composites of additive functors, from the ordinary square on degree summands. -/
theorem cochainTensorComparisonSquare
    {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
    [Preadditive A] [Preadditive B] [Preadditive C] [Preadditive D]
    [MonoidalCategory A] [MonoidalCategory B] [MonoidalCategory C] [MonoidalCategory D]
    [MonoidalPreadditive A] [MonoidalPreadditive B]
    [MonoidalPreadditive C] [MonoidalPreadditive D]
    (F : A ⥤ B) (G : B ⥤ D) (H : A ⥤ C) (J : C ⥤ D)
    [F.Additive] [G.Additive] [H.Additive] [J.Additive]
    (t : F ⋙ G ⟶ H ⋙ J)
    (K M : CochainComplex A ℤ)
    [HasTensor K M]
    [HasTensor ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K)
      ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj M)]
    [HasTensor
      ((G.mapHomologicalComplex (ComplexShape.up ℤ)).obj
        ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K))
      ((G.mapHomologicalComplex (ComplexShape.up ℤ)).obj
        ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj M))]
    [HasTensor ((H.mapHomologicalComplex (ComplexShape.up ℤ)).obj K)
      ((H.mapHomologicalComplex (ComplexShape.up ℤ)).obj M)]
    [HasTensor
      ((J.mapHomologicalComplex (ComplexShape.up ℤ)).obj
        ((H.mapHomologicalComplex (ComplexShape.up ℤ)).obj K))
      ((J.mapHomologicalComplex (ComplexShape.up ℤ)).obj
        ((H.mapHomologicalComplex (ComplexShape.up ℤ)).obj M))]
    [HasTensor
      (((F ⋙ G).mapHomologicalComplex (ComplexShape.up ℤ)).obj K)
      (((F ⋙ G).mapHomologicalComplex (ComplexShape.up ℤ)).obj M)]
    [HasTensor
      (((H ⋙ J).mapHomologicalComplex (ComplexShape.up ℤ)).obj K)
      (((H ⋙ J).mapHomologicalComplex (ComplexShape.up ℤ)).obj M)]
    (μF : ∀ X Y : A, F.obj X ⊗ F.obj Y ⟶ F.obj (X ⊗ Y))
    (μG : ∀ X Y : B, G.obj X ⊗ G.obj Y ⟶ G.obj (X ⊗ Y))
    (δH : ∀ X Y : A, H.obj (X ⊗ Y) ⟶ H.obj X ⊗ H.obj Y)
    (μJ : ∀ X Y : C, J.obj X ⊗ J.obj Y ⟶ J.obj (X ⊗ Y))
    (μFc : HomologicalComplex.tensorObj
        ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K)
        ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj M) ⟶
      (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (HomologicalComplex.tensorObj K M))
    (μGc : HomologicalComplex.tensorObj
        ((G.mapHomologicalComplex (ComplexShape.up ℤ)).obj
          ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K))
        ((G.mapHomologicalComplex (ComplexShape.up ℤ)).obj
          ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj M)) ⟶
      (G.mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (HomologicalComplex.tensorObj
          ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K)
          ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj M)))
    (δHc : (H.mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (HomologicalComplex.tensorObj K M) ⟶
      HomologicalComplex.tensorObj
        ((H.mapHomologicalComplex (ComplexShape.up ℤ)).obj K)
        ((H.mapHomologicalComplex (ComplexShape.up ℤ)).obj M))
    (μJc : HomologicalComplex.tensorObj
        ((J.mapHomologicalComplex (ComplexShape.up ℤ)).obj
          ((H.mapHomologicalComplex (ComplexShape.up ℤ)).obj K))
        ((J.mapHomologicalComplex (ComplexShape.up ℤ)).obj
          ((H.mapHomologicalComplex (ComplexShape.up ℤ)).obj M)) ⟶
      (J.mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (HomologicalComplex.tensorObj
          ((H.mapHomologicalComplex (ComplexShape.up ℤ)).obj K)
          ((H.mapHomologicalComplex (ComplexShape.up ℤ)).obj M)))
    (hμF : ∀ (p q n : ℤ) (hpq : p + q = n),
      HomologicalComplex.ιTensorObj
          ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K)
          ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj M) p q n hpq ≫
        μFc.f n =
      μF (K.X p) (M.X q) ≫
        F.map (HomologicalComplex.ιTensorObj K M p q n hpq))
    (hμG : ∀ (p q n : ℤ) (hpq : p + q = n),
      HomologicalComplex.ιTensorObj
          ((G.mapHomologicalComplex (ComplexShape.up ℤ)).obj
            ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K))
          ((G.mapHomologicalComplex (ComplexShape.up ℤ)).obj
            ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj M)) p q n hpq ≫
        μGc.f n =
      μG (F.obj (K.X p)) (F.obj (M.X q)) ≫
        G.map (HomologicalComplex.ιTensorObj
          ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K)
          ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj M) p q n hpq))
    (hδH : ∀ (p q n : ℤ) (hpq : p + q = n),
      H.map (HomologicalComplex.ιTensorObj K M p q n hpq) ≫ δHc.f n =
      δH (K.X p) (M.X q) ≫
        HomologicalComplex.ιTensorObj
          ((H.mapHomologicalComplex (ComplexShape.up ℤ)).obj K)
          ((H.mapHomologicalComplex (ComplexShape.up ℤ)).obj M) p q n hpq)
    (hμJ : ∀ (p q n : ℤ) (hpq : p + q = n),
      HomologicalComplex.ιTensorObj
          ((J.mapHomologicalComplex (ComplexShape.up ℤ)).obj
            ((H.mapHomologicalComplex (ComplexShape.up ℤ)).obj K))
          ((J.mapHomologicalComplex (ComplexShape.up ℤ)).obj
            ((H.mapHomologicalComplex (ComplexShape.up ℤ)).obj M)) p q n hpq ≫
        μJc.f n =
      μJ (H.obj (K.X p)) (H.obj (M.X q)) ≫
        J.map (HomologicalComplex.ιTensorObj
          ((H.mapHomologicalComplex (ComplexShape.up ℤ)).obj K)
          ((H.mapHomologicalComplex (ComplexShape.up ℤ)).obj M) p q n hpq))
    (hsq : ∀ p q : ℤ,
      μG (F.obj (K.X p)) (F.obj (M.X q)) ≫
        G.map (μF (K.X p) (M.X q)) ≫
        t.app (K.X p ⊗ M.X q) ≫ J.map (δH (K.X p) (M.X q)) =
      (t.app (K.X p) ⊗ₘ t.app (M.X q)) ≫
        μJ (H.obj (K.X p)) (H.obj (M.X q))) :
    μGc ≫ (G.mapHomologicalComplex (ComplexShape.up ℤ)).map μFc ≫
        (NatTrans.mapHomologicalComplex t (ComplexShape.up ℤ)).app
          (HomologicalComplex.tensorObj K M) ≫
        (J.mapHomologicalComplex (ComplexShape.up ℤ)).map δHc =
      HomologicalComplex.tensorHom
          ((NatTrans.mapHomologicalComplex t (ComplexShape.up ℤ)).app K)
          ((NatTrans.mapHomologicalComplex t (ComplexShape.up ℤ)).app M) ≫
        μJc := by
  let PF : CochainComplex A ℤ ⥤ CochainComplex B ℤ :=
    F.mapHomologicalComplex (ComplexShape.up ℤ)
  let PG : CochainComplex B ℤ ⥤ CochainComplex D ℤ :=
    G.mapHomologicalComplex (ComplexShape.up ℤ)
  let PH : CochainComplex A ℤ ⥤ CochainComplex C ℤ :=
    H.mapHomologicalComplex (ComplexShape.up ℤ)
  let PJ : CochainComplex C ℤ ⥤ CochainComplex D ℤ :=
    J.mapHomologicalComplex (ComplexShape.up ℤ)
  let T := NatTrans.mapHomologicalComplex t (ComplexShape.up ℤ)
  ext n : 1
  refine HomologicalComplex.mapBifunctor.hom_ext
    (K₁ := PG.obj (PF.obj K)) (K₂ := PG.obj (PF.obj M))
    (F := curriedTensor D) (c := ComplexShape.up ℤ)
    (c₁ := ComplexShape.up ℤ) (c₂ := ComplexShape.up ℤ)
    (fun p q (hpq : p + q = n) => ?_)
  let ιD := HomologicalComplex.ιTensorObj
    (PG.obj (PF.obj K)) (PG.obj (PF.obj M)) p q n hpq
  let ιF := HomologicalComplex.ιTensorObj
    (PF.obj K) (PF.obj M) p q n hpq
  let ιH := HomologicalComplex.ιTensorObj
    (PH.obj K) (PH.obj M) p q n hpq
  let ιJ := HomologicalComplex.ιTensorObj
    (PJ.obj (PH.obj K)) (PJ.obj (PH.obj M)) p q n hpq
  have hιDeq : ιD = HomologicalComplex.ιTensorObj
      (((F ⋙ G).mapHomologicalComplex (ComplexShape.up ℤ)).obj K)
      (((F ⋙ G).mapHomologicalComplex (ComplexShape.up ℤ)).obj M) p q n hpq := rfl
  have hιJeq : ιJ = HomologicalComplex.ιTensorObj
      (((H ⋙ J).mapHomologicalComplex (ComplexShape.up ℤ)).obj K)
      (((H ⋙ J).mapHomologicalComplex (ComplexShape.up ℤ)).obj M) p q n hpq := rfl
  have hnat_ιA :
      G.map (F.map (HomologicalComplex.ιTensorObj K M p q n hpq)) ≫
          t.app ((HomologicalComplex.tensorObj K M).X n) =
        t.app (K.X p ⊗ M.X q) ≫
          J.map (H.map (HomologicalComplex.ιTensorObj K M p q n hpq)) := by
    have h := t.naturality (HomologicalComplex.ιTensorObj K M p q n hpq)
    simpa only [CategoryTheory.Functor.comp_map] using h
  have hnatδ :
      G.map (F.map (HomologicalComplex.ιTensorObj K M p q n hpq)) ≫
          t.app ((HomologicalComplex.tensorObj K M).X n) ≫ J.map (δHc.f n) =
        t.app (K.X p ⊗ M.X q) ≫ J.map (δH (K.X p) (M.X q)) ≫
          J.map (HomologicalComplex.ιTensorObj
            (PH.obj K) (PH.obj M) p q n hpq) := by
    calc
      G.map (F.map (HomologicalComplex.ιTensorObj K M p q n hpq)) ≫
            t.app ((HomologicalComplex.tensorObj K M).X n) ≫ J.map (δHc.f n)
          = (G.map (F.map (HomologicalComplex.ιTensorObj K M p q n hpq)) ≫
              t.app ((HomologicalComplex.tensorObj K M).X n)) ≫
              J.map (δHc.f n) := by
                rw [Category.assoc]
      _ = (t.app (K.X p ⊗ M.X q) ≫
              J.map (H.map (HomologicalComplex.ιTensorObj K M p q n hpq))) ≫
              J.map (δHc.f n) := by
                rw [hnat_ιA]
      _ = t.app (K.X p ⊗ M.X q) ≫
              (J.map (H.map (HomologicalComplex.ιTensorObj K M p q n hpq)) ≫
                J.map (δHc.f n)) := by
                rw [Category.assoc]
      _ = t.app (K.X p ⊗ M.X q) ≫
              J.map (H.map (HomologicalComplex.ιTensorObj K M p q n hpq) ≫
                δHc.f n) := by
                rw [← J.map_comp]
      _ = t.app (K.X p ⊗ M.X q) ≫
              J.map (δH (K.X p) (M.X q) ≫
                HomologicalComplex.ιTensorObj
                  (PH.obj K) (PH.obj M) p q n hpq) := by
                rw [hδH p q n hpq]
      _ = t.app (K.X p ⊗ M.X q) ≫ J.map (δH (K.X p) (M.X q)) ≫
              J.map (HomologicalComplex.ιTensorObj
                (PH.obj K) (PH.obj M) p q n hpq) := by
                rw [J.map_comp]
  have hL :
      ιD ≫ (μGc ≫ PG.map μFc ≫
          T.app (HomologicalComplex.tensorObj K M) ≫ PJ.map δHc).f n
        = (μG (F.obj (K.X p)) (F.obj (M.X q)) ≫
            G.map (μF (K.X p) (M.X q)) ≫
            t.app (K.X p ⊗ M.X q) ≫ J.map (δH (K.X p) (M.X q))) ≫
          J.map (HomologicalComplex.ιTensorObj
            (PH.obj K) (PH.obj M) p q n hpq) := by
    calc
      ιD ≫ (μGc ≫ PG.map μFc ≫
            T.app (HomologicalComplex.tensorObj K M) ≫ PJ.map δHc).f n
          = ιD ≫ μGc.f n ≫ (PG.map μFc).f n ≫
              (T.app (HomologicalComplex.tensorObj K M)).f n ≫
              (PJ.map δHc).f n := by
                simp only [HomologicalComplex.comp_f]
      _ = ιD ≫ μGc.f n ≫ G.map (μFc.f n) ≫
              t.app ((HomologicalComplex.tensorObj K M).X n) ≫
              J.map (δHc.f n) := by
                dsimp only [PG, PJ, T]
                simp only [Functor.mapHomologicalComplex_map_f,
                  NatTrans.mapHomologicalComplex_app_f]
      _ = (ιD ≫ μGc.f n) ≫ G.map (μFc.f n) ≫
              t.app ((HomologicalComplex.tensorObj K M).X n) ≫
              J.map (δHc.f n) := by
                rw [Category.assoc]
      _ = (μG (F.obj (K.X p)) (F.obj (M.X q)) ≫ G.map ιF) ≫
              G.map (μFc.f n) ≫
              t.app ((HomologicalComplex.tensorObj K M).X n) ≫
              J.map (δHc.f n) := by
                dsimp only [ιD, ιF, PF, PG]
                rw [hμG p q n hpq]
      _ = μG (F.obj (K.X p)) (F.obj (M.X q)) ≫ G.map ιF ≫
              G.map (μFc.f n) ≫
              t.app ((HomologicalComplex.tensorObj K M).X n) ≫
              J.map (δHc.f n) := by
                rw [Category.assoc]
      _ = μG (F.obj (K.X p)) (F.obj (M.X q)) ≫
              (G.map ιF ≫ G.map (μFc.f n)) ≫
              t.app ((HomologicalComplex.tensorObj K M).X n) ≫
              J.map (δHc.f n) := by
                simp only [Category.assoc]
      _ = μG (F.obj (K.X p)) (F.obj (M.X q)) ≫
              G.map (ιF ≫ μFc.f n) ≫
              t.app ((HomologicalComplex.tensorObj K M).X n) ≫
              J.map (δHc.f n) := by
                rw [← G.map_comp]
      _ = μG (F.obj (K.X p)) (F.obj (M.X q)) ≫
              G.map (μF (K.X p) (M.X q) ≫
                F.map (HomologicalComplex.ιTensorObj K M p q n hpq)) ≫
              t.app ((HomologicalComplex.tensorObj K M).X n) ≫
              J.map (δHc.f n) := by
                dsimp only [ιF, PF]
                rw [hμF p q n hpq]
      _ = μG (F.obj (K.X p)) (F.obj (M.X q)) ≫
              G.map (μF (K.X p) (M.X q)) ≫
              G.map (F.map (HomologicalComplex.ιTensorObj K M p q n hpq)) ≫
              t.app ((HomologicalComplex.tensorObj K M).X n) ≫
              J.map (δHc.f n) := by
                rw [G.map_comp]
                simp only [Category.assoc]
      _ = μG (F.obj (K.X p)) (F.obj (M.X q)) ≫
              G.map (μF (K.X p) (M.X q)) ≫
              t.app (K.X p ⊗ M.X q) ≫ J.map (δH (K.X p) (M.X q)) ≫
              J.map (HomologicalComplex.ιTensorObj
                (PH.obj K) (PH.obj M) p q n hpq) := by
                rw [hnatδ]
      _ = (μG (F.obj (K.X p)) (F.obj (M.X q)) ≫
              G.map (μF (K.X p) (M.X q)) ≫
              t.app (K.X p ⊗ M.X q) ≫ J.map (δH (K.X p) (M.X q))) ≫
            J.map (HomologicalComplex.ιTensorObj
              (PH.obj K) (PH.obj M) p q n hpq) := by
                simp only [Category.assoc]
  have hR :
      ιD ≫ (HomologicalComplex.tensorHom (T.app K) (T.app M) ≫ μJc).f n
        = ((t.app (K.X p) ⊗ₘ t.app (M.X q)) ≫
            μJ (H.obj (K.X p)) (H.obj (M.X q))) ≫
          J.map (HomologicalComplex.ιTensorObj
            (PH.obj K) (PH.obj M) p q n hpq) := by
    calc
      ιD ≫ (HomologicalComplex.tensorHom (T.app K) (T.app M) ≫ μJc).f n
          = ιD ≫ (HomologicalComplex.tensorHom (T.app K) (T.app M)).f n ≫
              μJc.f n := by
                simp only [HomologicalComplex.comp_f]
      _ = (ιD ≫ (HomologicalComplex.tensorHom (T.app K) (T.app M)).f n) ≫
              μJc.f n := by
                rw [Category.assoc]
      _ = (((T.app K).f p ⊗ₘ (T.app M).f q) ≫ ιJ) ≫ μJc.f n := by
                rw [hιDeq]
                rw [HomologicalComplex.ι_tensorHom (T.app K) (T.app M) p q n hpq]
                rw [← hιJeq]
      _ = ((t.app (K.X p) ⊗ₘ t.app (M.X q)) ≫ ιJ) ≫ μJc.f n := by
                dsimp only [T]
                simp only [NatTrans.mapHomologicalComplex_app_f]
      _ = (t.app (K.X p) ⊗ₘ t.app (M.X q)) ≫ (ιJ ≫ μJc.f n) := by
                rw [Category.assoc]
      _ = (t.app (K.X p) ⊗ₘ t.app (M.X q)) ≫
              (μJ (H.obj (K.X p)) (H.obj (M.X q)) ≫ J.map ιH) := by
                dsimp only [ιJ, ιH, PH, PJ]
                rw [hμJ p q n hpq]
      _ = ((t.app (K.X p) ⊗ₘ t.app (M.X q)) ≫
              μJ (H.obj (K.X p)) (H.obj (M.X q))) ≫
            J.map (HomologicalComplex.ιTensorObj
              (PH.obj K) (PH.obj M) p q n hpq) := by
                rw [Category.assoc]
  rw [hL, hR, hsq p q]

end HodgeAtoms
