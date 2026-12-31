module

public import Mathlib.CategoryTheory.Triangulated.Pretriangulated
public import Mathlib.CategoryTheory.Retract

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace HodgeAtoms.Stack

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  {K B D Y : C} {k : K ⟶ B} {d : B ⟶ D} {j : D ⟶ K⟦(1 : ℤ)⟧}

/-- Normalize a modified pair of inclusion and projection maps on a cone.
The error in their composite squares to zero by exactness. -/
theorem bigJFixed_moving_adjust (W : Triangle.mk k d j ∈ distTriang C)
    (N : Retract Y D) (w : D ⟶ D) (i : Y ⟶ D) (r : D ⟶ Y)
    (p : B ⟶ B) (q : K⟦(1 : ℤ)⟧ ⟶ K⟦(1 : ℤ)⟧)
    (hp : d ≫ N.r ≫ N.i = p ≫ d) (hq : N.r ≫ N.i ≫ j = j ≫ q)
    (hi : i ≫ j = N.i ≫ j) (hr : d ≫ r = d ≫ N.r)
    (hd : d ≫ N.r ≫ i = d ≫ N.r ≫ N.i)
    (hj : r ≫ N.i ≫ j = N.r ≫ N.i ≫ j)
    (hw : i ≫ w = 0) (hw' : w ≫ r = 0) :
    ∃ M : Retract Y D, d ≫ M.r ≫ M.i = d ≫ N.r ≫ N.i ∧
      M.r ≫ M.i ≫ j = N.r ≫ N.i ≫ j ∧ M.i ≫ w = 0 ∧ w ≫ M.r = 0 := by
  let a := i ≫ r
  have hl : d ≫ N.r ≫ a = d ≫ N.r := by
    unfold a
    rw [← Category.assoc N.r,← Category.assoc,hd,hp,Category.assoc,hr,← Category.assoc,
      ← hp,Category.assoc,Category.assoc,N.retract,Category.comp_id]
  have ht : a ≫ N.i ≫ j = N.i ≫ j := by
    unfold a
    rw [Category.assoc,hj,hq,← Category.assoc,hi,Category.assoc,← hq,N.retract_assoc]
  let e := 𝟙 Y - a
  have h₁ : (e ≫ N.i) ≫ j = 0 := by
    rw [Category.assoc]
    unfold e
    rw [Preadditive.sub_comp,Category.id_comp,ht,sub_self]
  have h₂ : d ≫ N.r ≫ e = 0 := by
    unfold e
    rw [Preadditive.comp_sub,Category.comp_id,Preadditive.comp_sub,hl,sub_self]
  obtain ⟨f,hf⟩ := Triangle.coyoneda_exact₃ _ W (e ≫ N.i) h₁
  change e ≫ N.i = f ≫ d at hf
  have hz : e ≫ e = 0 := by
    calc
      _ = (e ≫ N.i) ≫ N.r ≫ e := by rw [Category.assoc,N.retract_assoc]
      _ = 0 := by rw [hf,Category.assoc,h₂,comp_zero]
  have h : IsIso a := by
    have eq : a = 𝟙 Y - e := by unfold e; abel
    rw [eq]
    refine ⟨𝟙 Y + e,?_,?_⟩ <;>
      simp only [Preadditive.sub_comp,Preadditive.add_comp,Preadditive.comp_add,
        Preadditive.comp_sub,Category.id_comp,Category.comp_id,hz] <;> abel
  have hl' : (d ≫ N.r) ≫ inv a = d ≫ N.r := by
    rw [IsIso.comp_inv_eq,Category.assoc,hl]
  refine ⟨⟨i,r ≫ inv a,by rw [← Category.assoc]; exact IsIso.hom_inv_id a⟩,?_,?_,hw,?_⟩
  · change d ≫ (r ≫ inv a) ≫ i = _
    rw [← Category.assoc,← Category.assoc,hr,hl',Category.assoc,hd]
  · change (r ≫ inv a) ≫ i ≫ j = _
    have hh : inv a ≫ N.i ≫ j = N.i ≫ j := by rw [IsIso.inv_comp_eq,ht]
    rw [Category.assoc,hi,hh,hj]
  · change w ≫ r ≫ inv a = 0
    rw [← Category.assoc,hw',zero_comp]

/-- A cone projector compatible at the endpoints admits a correction
annihilated on both sides by the square of the difference operator. -/
theorem bigJFixed_moving_square (W : Triangle.mk k d j ∈ distTriang C)
    (N : Retract Y D) (v : D ⟶ D) (p : B ⟶ B) (q : K⟦(1 : ℤ)⟧ ⟶ K⟦(1 : ℤ)⟧)
    (hp : d ≫ N.r ≫ N.i = p ≫ d) (hq : N.r ≫ N.i ≫ j = j ≫ q)
    (a : B ⟶ B) (b : K⟦(1 : ℤ)⟧ ⟶ K⟦(1 : ℤ)⟧)
    (ha : d ≫ v = a ≫ d) (hb : v ≫ j = j ≫ b)
    (ha₁ : p ≫ a = 0) (ha₂ : a ≫ p = 0) (hb₁ : q ≫ b = 0) (hb₂ : b ≫ q = 0)
    (ia : IsIso (a + p)) (ib : IsIso (b + q)) (iv : IsIso (v + N.r ≫ N.i)) :
    ∃ M : Retract Y D, d ≫ M.r ≫ M.i = p ≫ d ∧ M.r ≫ M.i ≫ j = j ≫ q ∧
      M.i ≫ (v ≫ v) = 0 ∧ (v ≫ v) ≫ M.r = 0 := by
  let g := v + N.r ≫ N.i
  have hg : d ≫ g = (a + p) ≫ d := by
    unfold g
    rw [Preadditive.comp_add,ha,hp,Preadditive.add_comp]
  have hg' : g ≫ j = j ≫ b + j ≫ q := by
    unfold g
    rw [Preadditive.add_comp,hb,Category.assoc,hq]
  let m := inv g
  have hm : d ≫ m = inv (a + p) ≫ d := by
    unfold m
    rw [IsIso.comp_inv_eq,Category.assoc,hg,IsIso.inv_hom_id_assoc]
  have hm' : m ≫ j = j ≫ inv (b + q) := by
    unfold m
    rw [IsIso.inv_comp_eq,← Category.assoc,hg',← Preadditive.comp_add,Category.assoc,
      IsIso.hom_inv_id,Category.comp_id]
  have l : (p ≫ d) ≫ v = 0 := by rw [Category.assoc,ha,← Category.assoc,ha₁,zero_comp]
  have r : v ≫ j ≫ q = 0 := by rw [← Category.assoc,hb,Category.assoc,hb₂,comp_zero]
  have he : d ≫ v ≫ N.r = 0 := by
    rw [← Category.assoc,ha,Category.assoc]
    calc
      _ = a ≫ (d ≫ N.r ≫ N.i) ≫ N.r := by simp only [Category.assoc,N.retract,Category.comp_id]
      _ = 0 := by rw [hp,← Category.assoc,← Category.assoc,ha₂,zero_comp,zero_comp]
  have hf : N.i ≫ v ≫ j = 0 := by
    calc
      _ = N.i ≫ (N.r ≫ N.i ≫ j) ≫ b := by rw [Category.assoc, N.retract_assoc,hb,Category.assoc]
      _ = 0 := by rw [hq,Category.assoc,hb₁,comp_zero,comp_zero]
  have hi : (N.i ≫ m) ≫ j = N.i ≫ j := by
    rw [Category.assoc,hm',← Category.assoc,IsIso.comp_inv_eq,Preadditive.comp_add,
      Category.assoc,← hb,hf,zero_add,Category.assoc,← hq,N.retract_assoc]
  have hr : d ≫ m ≫ N.r = d ≫ N.r := by
    rw [← Category.assoc,hm,Category.assoc,IsIso.inv_comp_eq,Preadditive.add_comp,
      ← Category.assoc,← ha,Category.assoc,he,zero_add,← Category.assoc,← hp,Category.assoc,
      Category.assoc,N.retract,Category.comp_id]
  have hd : d ≫ N.r ≫ N.i ≫ m = d ≫ N.r ≫ N.i := by
    rw [← Category.assoc N.r,← Category.assoc,hp]
    unfold m
    rw [IsIso.comp_inv_eq]
    unfold g
    rw [Preadditive.comp_add,l,zero_add,← hp,Category.assoc,
      Category.assoc,N.retract_assoc]
  have hj : (m ≫ N.r) ≫ N.i ≫ j = N.r ≫ N.i ≫ j := by
    rw [Category.assoc,hq]
    unfold m
    rw [IsIso.inv_comp_eq]
    unfold g
    rw [Preadditive.add_comp,r,zero_add,← hq,Category.assoc,N.retract_assoc]
  have hw : (N.i ≫ m) ≫ v ≫ v = 0 := by
    let x := (N.i ≫ m) ≫ v
    have hx : x ≫ j = 0 := by
      unfold x
      rw [Category.assoc,hb,← Category.assoc,hi,Category.assoc,← hb,hf]
    have hx' : x ≫ N.r ≫ N.i = x := by
      have h : x + (N.i ≫ m) ≫ N.r ≫ N.i = N.i := by
        unfold x
        rw [← Preadditive.comp_add,Category.assoc,show m ≫ (v + N.r ≫ N.i) = 𝟙 _ from
          IsIso.inv_hom_id g,Category.comp_id]
      apply add_right_cancel (b := (N.i ≫ m) ≫ N.r ≫ N.i)
      rw [h]
      simpa only [Preadditive.add_comp,Category.assoc,N.retract_assoc] using
        congrArg (· ≫ N.r ≫ N.i) h
    obtain ⟨f,hf'⟩ := Triangle.coyoneda_exact₃ _ W x hx
    change x = f ≫ d at hf'
    rw [← Category.assoc]
    change x ≫ v = 0
    have vanish : d ≫ N.r ≫ N.i ≫ v = 0 := by
      simpa only [Category.assoc] using (show (d ≫ N.r ≫ N.i) ≫ v = 0 by rw [hp,l])
    rw [← hx',hf']
    simp only [Category.assoc,vanish,comp_zero]
  have hw' : (v ≫ v) ≫ m ≫ N.r = 0 := by
    let x := v ≫ m ≫ N.r
    have hx : d ≫ x = 0 := by
      unfold x
      rw [← Category.assoc,ha,Category.assoc,hr,← Category.assoc,← ha,Category.assoc,he]
    have hx' : (N.r ≫ N.i) ≫ x = x := by
      have h : x + (N.r ≫ N.i) ≫ m ≫ N.r = N.r := by
        unfold x
        rw [← Preadditive.add_comp,← Category.assoc,show (v + N.r ≫ N.i) ≫ m = 𝟙 _ from
          IsIso.hom_inv_id g,Category.id_comp]
      have H := congrArg ((N.r ≫ N.i) ≫ ·) h
      apply add_right_cancel (b := (N.r ≫ N.i) ≫ m ≫ N.r)
      rw [h]
      simpa only [Preadditive.comp_add,Category.assoc,N.retract_assoc,N.retract,Category.comp_id] using H
    obtain ⟨f,hf'⟩ := Triangle.yoneda_exact₃ _ W x hx
    change x = j ≫ f at hf'
    rw [Category.assoc]
    change v ≫ x = 0
    rw [← hx',hf',← Category.assoc (N.r ≫ N.i),Category.assoc N.r,hq,
      ← Category.assoc,r,zero_comp]
  obtain ⟨M,h₁,h₂,h₃,h₄⟩ := bigJFixed_moving_adjust W N (v ≫ v) (N.i ≫ m) (m ≫ N.r)
    p q hp hq hi hr hd hj hw hw'
  exact ⟨M,h₁.trans hp,h₂.trans hq,h₃,h₄⟩
end HodgeAtoms.Stack
