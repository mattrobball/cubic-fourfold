module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Whiskering

public section

open CategoryTheory

namespace HodgeAtoms

/-- The pullback-side pasting identity for two composable squares of derived pullback
functors, stated for arbitrary categories, functors and isomorphisms. The six hypotheses
are the componentwise coherence laws (vertical composition, two whiskerings and three
associativities) for the chosen pullback isomorphisms. -/
theorem pastingPullbackGeneral
    {A B C D E F : Type*} [Category A] [Category B] [Category C] [Category D]
    [Category E] [Category F]
    (Lf : A ⥤ B) (Lg : A ⥤ C) (Lq : C ⥤ D) (Lj : C ⥤ E) (Lr : E ⥤ F)
    (Lk : B ⥤ D) (Li : D ⥤ F)
    (Lgq : A ⥤ D) (Lfk : A ⥤ D) (Ljr : C ⥤ F) (Lqi : C ⥤ F)
    (Ljg : A ⥤ E) (Lik : B ⥤ F) (Ljgr : A ⥤ F) (Lfik : A ⥤ F)
    (La1 : A ⥤ F) (La2 : A ⥤ F) (La3 : A ⥤ F) (La4 : A ⥤ F)
    (cgj : Ljg ≅ Lg ⋙ Lj) (cki : Lik ≅ Lk ⋙ Li)
    (cgq : Lgq ≅ Lg ⋙ Lq) (cfk : Lfk ≅ Lf ⋙ Lk)
    (cjr : Ljr ≅ Lj ⋙ Lr) (cqi : Lqi ≅ Lq ⋙ Li)
    (cjgr : Ljgr ≅ Ljg ⋙ Lr) (cfik : Lfik ≅ Lf ⋙ Lik)
    (cgjr : La4 ≅ Lg ⋙ Ljr) (cgiq : La3 ≅ Lg ⋙ Lqi)
    (ckfi : La1 ≅ Lfk ⋙ Li) (cqgi : La2 ≅ Lgq ⋙ Li)
    (θ₁ : Lfk ≅ Lgq) (θ₂ : Lqi ≅ Ljr) (θ₀ : Lfik ≅ Ljgr)
    (A₁ : Lfik ≅ La1) (A₂ : La1 ≅ La2) (A₃ : La3 ≅ La2)
    (A₄ : La3 ≅ La4) (A₅ : La4 ≅ Ljgr)
    (hOuter : θ₀ = A₁ ≪≫ A₂ ≪≫ A₃.symm ≪≫ A₄ ≪≫ A₅)
    (hW1 : A₂ ≪≫ cqgi = ckfi ≪≫ Functor.isoWhiskerRight θ₁ Li)
    (hW2 : A₄ ≪≫ cgjr = cgiq ≪≫ Functor.isoWhiskerLeft Lg θ₂)
    (hA1 : A₁ ≪≫ ckfi ≪≫ Functor.isoWhiskerRight cfk Li =
      cfik ≪≫ Functor.isoWhiskerLeft Lf cki)
    (hA2 : A₃ ≪≫ cqgi ≪≫ Functor.isoWhiskerRight cgq Li =
      cgiq ≪≫ Functor.isoWhiskerLeft Lg cqi)
    (hA3 : A₅ ≪≫ cjgr ≪≫ Functor.isoWhiskerRight cgj Lr =
      cgjr ≪≫ Functor.isoWhiskerLeft Lg cjr) :
    cjgr.symm ≪≫ θ₀.symm ≪≫ cfik =
      Functor.isoWhiskerRight cgj Lr ≪≫
        Functor.isoWhiskerLeft Lg (cjr.symm ≪≫ θ₂.symm ≪≫ cqi) ≪≫
        Functor.isoWhiskerRight (cgq.symm ≪≫ θ₁.symm ≪≫ cfk) Li ≪≫
        Functor.isoWhiskerLeft Lf cki.symm := by
  have hθ : θ₀.symm = A₅.symm ≪≫ A₄.symm ≪≫ A₃ ≪≫ A₂.symm ≪≫ A₁.symm := by
    rw [hOuter]
    simp only [Iso.trans_symm, Iso.symm_symm_eq, Iso.trans_assoc]
  have hE1 : cjgr.symm ≪≫ A₅.symm =
      Functor.isoWhiskerRight cgj Lr ≪≫
        (Functor.isoWhiskerLeft Lg cjr).symm ≪≫ cgjr.symm := by
    have hA3' : A₅ ≪≫ cjgr = cgjr ≪≫ Functor.isoWhiskerLeft Lg cjr ≪≫
        (Functor.isoWhiskerRight cgj Lr).symm := by
      have h := congrArg (fun e => e ≪≫ (Functor.isoWhiskerRight cgj Lr).symm) hA3
      simpa only [Iso.trans_assoc, Iso.self_symm_id, Iso.trans_refl] using h
    rw [← Iso.trans_symm, hA3']
    simp only [Iso.trans_symm, Iso.symm_symm_eq, Iso.trans_assoc]
  have hE2 : cgjr.symm ≪≫ A₄.symm =
      (Functor.isoWhiskerLeft Lg θ₂).symm ≪≫ cgiq.symm := by
    rw [← Iso.trans_symm, hW2, Iso.trans_symm]
  have hV2 : (Functor.isoWhiskerLeft Lg cjr).symm ≪≫
      (Functor.isoWhiskerLeft Lg θ₂).symm =
      Functor.isoWhiskerLeft Lg (cjr.symm ≪≫ θ₂.symm) := by
    rw [Functor.isoWhiskerLeft_symm, Functor.isoWhiskerLeft_symm,
      ← Functor.isoWhiskerLeft_trans]
  have hE3 : cgiq.symm ≪≫ A₃ =
      Functor.isoWhiskerLeft Lg cqi ≪≫
        (Functor.isoWhiskerRight cgq Li).symm ≪≫ cqgi.symm := by
    have hA2' : A₃ ≪≫ cqgi = cgiq ≪≫ Functor.isoWhiskerLeft Lg cqi ≪≫
        (Functor.isoWhiskerRight cgq Li).symm := by
      have h := congrArg (fun e => e ≪≫ (Functor.isoWhiskerRight cgq Li).symm) hA2
      simpa only [Iso.trans_assoc, Iso.self_symm_id, Iso.trans_refl] using h
    calc cgiq.symm ≪≫ A₃
        = cgiq.symm ≪≫ (A₃ ≪≫ cqgi) ≪≫ cqgi.symm := by
            simp only [Iso.trans_assoc, Iso.self_symm_id, Iso.trans_refl]
      _ = cgiq.symm ≪≫ ((cgiq ≪≫ Functor.isoWhiskerLeft Lg cqi ≪≫
              (Functor.isoWhiskerRight cgq Li).symm) ≪≫ cqgi.symm) := by
            rw [hA2']
      _ = Functor.isoWhiskerLeft Lg cqi ≪≫
              (Functor.isoWhiskerRight cgq Li).symm ≪≫ cqgi.symm := by
            simp only [← Iso.trans_assoc, Iso.symm_self_id, Iso.refl_trans]
  have hV3 : Functor.isoWhiskerLeft Lg (cjr.symm ≪≫ θ₂.symm) ≪≫
      Functor.isoWhiskerLeft Lg cqi =
      Functor.isoWhiskerLeft Lg (cjr.symm ≪≫ θ₂.symm ≪≫ cqi) := by
    rw [← Functor.isoWhiskerLeft_trans]
    simp only [Iso.trans_assoc]
  have hE4 : cqgi.symm ≪≫ A₂.symm =
      (Functor.isoWhiskerRight θ₁ Li).symm ≪≫ ckfi.symm := by
    rw [← Iso.trans_symm, hW1, Iso.trans_symm]
  have hWr1 : (Functor.isoWhiskerRight cgq Li).symm ≪≫
      (Functor.isoWhiskerRight θ₁ Li).symm =
      Functor.isoWhiskerRight (cgq.symm ≪≫ θ₁.symm) Li := by
    rw [Functor.isoWhiskerRight_symm, Functor.isoWhiskerRight_symm,
      ← Functor.isoWhiskerRight_trans]
  have hE5 : ckfi.symm ≪≫ A₁.symm ≪≫ cfik =
      Functor.isoWhiskerRight cfk Li ≪≫ Functor.isoWhiskerLeft Lf cki.symm := by
    have hA1' : A₁ ≪≫ ckfi = cfik ≪≫ Functor.isoWhiskerLeft Lf cki ≪≫
        (Functor.isoWhiskerRight cfk Li).symm := by
      have h := congrArg (fun e => e ≪≫ (Functor.isoWhiskerRight cfk Li).symm) hA1
      simpa only [Iso.trans_assoc, Iso.self_symm_id, Iso.trans_refl] using h
    calc ckfi.symm ≪≫ A₁.symm ≪≫ cfik
        = (ckfi.symm ≪≫ A₁.symm) ≪≫ cfik := by
            simp only [Iso.trans_assoc]
      _ = (A₁ ≪≫ ckfi).symm ≪≫ cfik := by
            rw [Iso.trans_symm]
      _ = (cfik ≪≫ Functor.isoWhiskerLeft Lf cki ≪≫
              (Functor.isoWhiskerRight cfk Li).symm).symm ≪≫ cfik := by
            rw [hA1']
      _ = Functor.isoWhiskerRight cfk Li ≪≫
              Functor.isoWhiskerLeft Lf cki.symm := by
            simp only [Iso.trans_symm, Iso.symm_symm_eq, Iso.trans_assoc,
              Iso.symm_self_id, Iso.trans_refl, Functor.isoWhiskerLeft_symm]
  have hWr2 : Functor.isoWhiskerRight (cgq.symm ≪≫ θ₁.symm) Li ≪≫
      Functor.isoWhiskerRight cfk Li =
      Functor.isoWhiskerRight (cgq.symm ≪≫ θ₁.symm ≪≫ cfk) Li := by
    rw [← Functor.isoWhiskerRight_trans]
    simp only [Iso.trans_assoc]
  calc
    cjgr.symm ≪≫ θ₀.symm ≪≫ cfik
        = cjgr.symm ≪≫ A₅.symm ≪≫ A₄.symm ≪≫ A₃ ≪≫ A₂.symm ≪≫ A₁.symm ≪≫
            cfik := by
            rw [hθ]
            simp only [Iso.trans_assoc]
    _ = Functor.isoWhiskerRight cgj Lr ≪≫
          (Functor.isoWhiskerLeft Lg cjr).symm ≪≫ cgjr.symm ≪≫
          A₄.symm ≪≫ A₃ ≪≫ A₂.symm ≪≫ A₁.symm ≪≫ cfik := by
            rw [← Iso.trans_assoc cjgr.symm A₅.symm
              (A₄.symm ≪≫ A₃ ≪≫ A₂.symm ≪≫ A₁.symm ≪≫ cfik), hE1]
            simp only [Iso.trans_assoc]
    _ = Functor.isoWhiskerRight cgj Lr ≪≫
          (Functor.isoWhiskerLeft Lg cjr).symm ≪≫
          (Functor.isoWhiskerLeft Lg θ₂).symm ≪≫ cgiq.symm ≪≫
          A₃ ≪≫ A₂.symm ≪≫ A₁.symm ≪≫ cfik := by
            rw [← Iso.trans_assoc cgjr.symm A₄.symm
              (A₃ ≪≫ A₂.symm ≪≫ A₁.symm ≪≫ cfik), hE2]
            simp only [Iso.trans_assoc]
    _ = Functor.isoWhiskerRight cgj Lr ≪≫
          Functor.isoWhiskerLeft Lg (cjr.symm ≪≫ θ₂.symm) ≪≫
          cgiq.symm ≪≫ A₃ ≪≫ A₂.symm ≪≫ A₁.symm ≪≫ cfik := by
            rw [← Iso.trans_assoc (Functor.isoWhiskerLeft Lg cjr).symm
              (Functor.isoWhiskerLeft Lg θ₂).symm
              (cgiq.symm ≪≫ A₃ ≪≫ A₂.symm ≪≫ A₁.symm ≪≫ cfik), hV2]
    _ = Functor.isoWhiskerRight cgj Lr ≪≫
          Functor.isoWhiskerLeft Lg (cjr.symm ≪≫ θ₂.symm) ≪≫
          Functor.isoWhiskerLeft Lg cqi ≪≫
          (Functor.isoWhiskerRight cgq Li).symm ≪≫
          cqgi.symm ≪≫ A₂.symm ≪≫ A₁.symm ≪≫ cfik := by
            rw [← Iso.trans_assoc cgiq.symm A₃
              (A₂.symm ≪≫ A₁.symm ≪≫ cfik), hE3]
            simp only [Iso.trans_assoc]
    _ = Functor.isoWhiskerRight cgj Lr ≪≫
          Functor.isoWhiskerLeft Lg (cjr.symm ≪≫ θ₂.symm ≪≫ cqi) ≪≫
          (Functor.isoWhiskerRight cgq Li).symm ≪≫
          cqgi.symm ≪≫ A₂.symm ≪≫ A₁.symm ≪≫ cfik := by
            rw [← Iso.trans_assoc (Functor.isoWhiskerLeft Lg (cjr.symm ≪≫ θ₂.symm))
              (Functor.isoWhiskerLeft Lg cqi)
              ((Functor.isoWhiskerRight cgq Li).symm ≪≫
                cqgi.symm ≪≫ A₂.symm ≪≫ A₁.symm ≪≫ cfik), hV3]
    _ = Functor.isoWhiskerRight cgj Lr ≪≫
          Functor.isoWhiskerLeft Lg (cjr.symm ≪≫ θ₂.symm ≪≫ cqi) ≪≫
          (Functor.isoWhiskerRight cgq Li).symm ≪≫
          (Functor.isoWhiskerRight θ₁ Li).symm ≪≫
          ckfi.symm ≪≫ A₁.symm ≪≫ cfik := by
            rw [← Iso.trans_assoc cqgi.symm A₂.symm
              (A₁.symm ≪≫ cfik), hE4]
            simp only [Iso.trans_assoc]
    _ = Functor.isoWhiskerRight cgj Lr ≪≫
          Functor.isoWhiskerLeft Lg (cjr.symm ≪≫ θ₂.symm ≪≫ cqi) ≪≫
          Functor.isoWhiskerRight (cgq.symm ≪≫ θ₁.symm) Li ≪≫
          ckfi.symm ≪≫ A₁.symm ≪≫ cfik := by
            rw [← Iso.trans_assoc (Functor.isoWhiskerRight cgq Li).symm
              (Functor.isoWhiskerRight θ₁ Li).symm
              (ckfi.symm ≪≫ A₁.symm ≪≫ cfik), hWr1]
    _ = Functor.isoWhiskerRight cgj Lr ≪≫
          Functor.isoWhiskerLeft Lg (cjr.symm ≪≫ θ₂.symm ≪≫ cqi) ≪≫
          Functor.isoWhiskerRight (cgq.symm ≪≫ θ₁.symm) Li ≪≫
          Functor.isoWhiskerRight cfk Li ≪≫
          Functor.isoWhiskerLeft Lf cki.symm := by
            rw [hE5]
    _ = Functor.isoWhiskerRight cgj Lr ≪≫
          Functor.isoWhiskerLeft Lg (cjr.symm ≪≫ θ₂.symm ≪≫ cqi) ≪≫
          Functor.isoWhiskerRight (cgq.symm ≪≫ θ₁.symm ≪≫ cfk) Li ≪≫
          Functor.isoWhiskerLeft Lf cki.symm := by
            rw [← Iso.trans_assoc
              (Functor.isoWhiskerRight (cgq.symm ≪≫ θ₁.symm) Li)
              (Functor.isoWhiskerRight cfk Li)
              (Functor.isoWhiskerLeft Lf cki.symm), hWr2]

end HodgeAtoms
