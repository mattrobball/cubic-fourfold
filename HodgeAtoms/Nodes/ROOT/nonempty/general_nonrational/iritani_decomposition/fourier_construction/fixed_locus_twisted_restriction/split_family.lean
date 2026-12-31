module

public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.Algebra.BigOperators.Fin

public section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace HodgeAtoms.Stack

/-- A map `a₀` and a finite family of maps `a j` into an object `G` of a preadditive
category make `G` their direct sum: all of them have retractions, the mixed composites
vanish, and the projectors add up to the identity. -/
structure BigJSplitFamily {C : Type*} [Category* C] [Preadditive C] {G A₀ : C} {n : ℕ}
    {A : Fin n → C} (a₀ : A₀ ⟶ G) (a : ∀ j, A j ⟶ G) : Prop where
  split : ∃ (p₀ : G ⟶ A₀) (p : ∀ j, G ⟶ A j),
    a₀ ≫ p₀ = 𝟙 A₀ ∧ (∀ j, a₀ ≫ p j = 0) ∧ (∀ j, a j ≫ p₀ = 0) ∧ (∀ j, a j ≫ p j = 𝟙 (A j)) ∧
    (∀ i j, i ≠ j → a i ≫ p j = 0) ∧ p₀ ≫ a₀ + ∑ j, p j ≫ a j = 𝟙 G

/-- An isomorphism with an empty family is a direct sum decomposition. -/
theorem bigJSplitFamily_of_isIso {C : Type*} [Category* C] [Preadditive C] {G A₀ : C}
    {A : Fin 0 → C} (a₀ : A₀ ⟶ G) [IsIso a₀] (a : ∀ j, A j ⟶ G) : BigJSplitFamily a₀ a :=
  ⟨⟨inv a₀, fun j => j.elim0, by simp, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0,
    fun i => i.elim0, by simp⟩⟩

/-- One more summand. Apply an additive functor to a direct sum decomposition of `Gt` and
let the image of `Gt` and one more object `B` make up `G'`. Then the images of the old
summands and `B`, taken up to isomorphism of their sources, make up `G'`. -/
theorem BigJSplitFamily.step {C D : Type*} [Category* C] [Category* D] [Preadditive C]
    [Preadditive D] (F : C ⥤ D) [F.Additive] {Gt A₀ : C} {n : ℕ} {A : Fin n → C}
    {a₀ : A₀ ⟶ Gt} {a : ∀ j, A j ⟶ Gt} (h : BigJSplitFamily a₀ a)
    {G' B : D} {l : F.obj Gt ⟶ G'} {r : B ⟶ G'}
    (hlr : ∃ (pl : G' ⟶ F.obj Gt) (qr : G' ⟶ B), l ≫ pl = 𝟙 _ ∧ r ≫ qr = 𝟙 _ ∧ l ≫ qr = 0 ∧
      r ≫ pl = 0 ∧ pl ≫ l + qr ≫ r = 𝟙 _)
    {A₀' : D} {A' : Fin (n+1) → D} {a₀' : A₀' ⟶ G'} {a' : ∀ j, A' j ⟶ G'}
    (c₀ : A₀' ≅ F.obj A₀) (h₀ : a₀' = c₀.hom ≫ F.map a₀ ≫ l)
    (c : A' 0 ≅ B) (hc : a' 0 = c.hom ≫ r)
    (cs : ∀ j : Fin n, A' j.succ ≅ F.obj (A j))
    (hs : ∀ j, a' j.succ = (cs j).hom ≫ F.map (a j) ≫ l) :
    BigJSplitFamily a₀' a' := by
  obtain ⟨p₀, p, h1, h2, h3, h4, h5, h6⟩ := h.split
  obtain ⟨pl, qr, k1, k2, k3, k4, k5⟩ := hlr
  subst h₀
  have key : ∀ {X Y : C} {X' Y' : D} (cx : X' ≅ F.obj X) (cy : Y' ≅ F.obj Y) (u : X ⟶ Gt)
      (v : Gt ⟶ Y), (cx.hom ≫ F.map u ≫ l) ≫ pl ≫ F.map v ≫ cy.inv =
        cx.hom ≫ F.map (u ≫ v) ≫ cy.inv := by
    intro X Y X' Y' cx cy u v
    simp only [Category.assoc, F.map_comp, reassoc_of% k1]
  have key2 : ∀ {X : C} {X' : D} (cx : X' ≅ F.obj X) (u : Gt ⟶ X) (v : X ⟶ Gt),
      (pl ≫ F.map u ≫ cx.inv) ≫ cx.hom ≫ F.map v ≫ l = pl ≫ F.map (u ≫ v) ≫ l := by
    intro X X' cx u v
    simp only [Category.assoc, Iso.inv_hom_id_assoc, F.map_comp]
  refine ⟨⟨pl ≫ F.map p₀ ≫ c₀.inv,
    Fin.cases (qr ≫ c.inv) (fun j => pl ≫ F.map (p j) ≫ (cs j).inv), ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [key c₀ c₀ a₀ p₀, h1, F.map_id, Category.id_comp, c₀.hom_inv_id]
  · intro j
    refine Fin.cases ?_ (fun j => ?_) j
    · simp only [Fin.cases_zero, Category.assoc, reassoc_of% k3, zero_comp, comp_zero]
    · simp only [Fin.cases_succ]
      rw [key c₀ (cs j) a₀ (p j), h2 j, F.map_zero, zero_comp, comp_zero]
  · intro j
    refine Fin.cases ?_ (fun j => ?_) j
    · rw [hc]
      simp only [Category.assoc, reassoc_of% k4, zero_comp, comp_zero]
    · rw [hs j, key (cs j) c₀ (a j) p₀, h3 j, F.map_zero, zero_comp, comp_zero]
  · intro j
    refine Fin.cases ?_ (fun j => ?_) j
    · rw [hc]
      simp only [Fin.cases_zero, Category.assoc, reassoc_of% k2, Iso.hom_inv_id]
    · rw [hs j]
      simp only [Fin.cases_succ]
      rw [key (cs j) (cs j) (a j) (p j), h4 j, F.map_id, Category.id_comp, Iso.hom_inv_id]
  · intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · intro j
      refine Fin.cases ?_ (fun j => ?_) j
      · intro hne
        exact absurd rfl hne
      · intro _
        rw [hc]
        simp only [Fin.cases_succ, Category.assoc, reassoc_of% k4, zero_comp, comp_zero]
    · intro j
      refine Fin.cases ?_ (fun j => ?_) j
      · intro _
        rw [hs i]
        simp only [Fin.cases_zero, Category.assoc, reassoc_of% k3, zero_comp, comp_zero]
      · intro hij
        rw [hs i]
        simp only [Fin.cases_succ]
        rw [key (cs i) (cs j) (a i) (p j), h5 i j (fun e => hij (congrArg Fin.succ e)),
          F.map_zero, zero_comp, comp_zero]
  · have total : pl ≫ F.map (p₀ ≫ a₀ + ∑ j, p j ≫ a j) ≫ l = pl ≫ l := by
      rw [h6, F.map_id, Category.id_comp]
    rw [F.map_add, F.map_sum, Preadditive.add_comp, Preadditive.comp_add, Preadditive.sum_comp,
      Preadditive.comp_sum] at total
    rw [Fin.sum_univ_succ]
    simp only [Fin.cases_zero, Fin.cases_succ]
    rw [hc, key2 c₀ p₀ a₀]
    simp only [hs, key2]
    have hq : (qr ≫ c.inv) ≫ c.hom ≫ r = qr ≫ r := by
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [hq, add_comm (qr ≫ r), ← add_assoc, total, k5]

end HodgeAtoms.Stack
