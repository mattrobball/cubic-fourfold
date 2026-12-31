module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.split_family
public import Mathlib.CategoryTheory.Preadditive.Biproducts

public section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace HodgeAtoms.Stack

/-- A map out of a seed plus a finite sum, followed by a map into a seed plus a finite sum,
is zero when every component is zero. -/
theorem bigJFixed_desc_lift_zero {C : Type*} [Category* C] [Preadditive C]
    {G X₀ Y₀ : C} {n : ℕ} {X Y : Fin n → C} [HasBinaryBiproducts C]
    [HasBiproduct X] [HasBiproduct Y]
    (u₀ : X₀ ⟶ G) (u : ∀ j, X j ⟶ G) (q₀ : G ⟶ Y₀) (q : ∀ j, G ⟶ Y j)
    (h₀₀ : u₀ ≫ q₀ = 0) (h₀ : ∀ j, u₀ ≫ q j = 0) (h₁ : ∀ j, u j ≫ q₀ = 0)
    (h : ∀ i j, u i ≫ q j = 0) :
    biprod.desc u₀ (biproduct.desc u) ≫ biprod.lift q₀ (biproduct.lift q) = 0 := by
  apply biprod.hom_ext'
  · apply biprod.hom_ext
    · simp [h₀₀]
    · apply biproduct.hom_ext
      intro j
      simp [h₀]
  · apply biproduct.hom_ext'
    intro i
    apply biprod.hom_ext
    · simp [h₁]
    · apply biproduct.hom_ext
      intro j
      simp [h]

/-- A map out of a seed plus a finite sum, followed by a map back into it, is the identity
when the diagonal components are identities and the other components are zero. -/
theorem bigJFixed_desc_lift_id {C : Type*} [Category* C] [Preadditive C]
    {G X₀ : C} {n : ℕ} {X : Fin n → C} [HasBinaryBiproducts C] [HasBiproduct X]
    (u₀ : X₀ ⟶ G) (u : ∀ j, X j ⟶ G) (q₀ : G ⟶ X₀) (q : ∀ j, G ⟶ X j)
    (h₀₀ : u₀ ≫ q₀ = 𝟙 X₀) (h₀ : ∀ j, u₀ ≫ q j = 0) (h₁ : ∀ j, u j ≫ q₀ = 0)
    (hd : ∀ j, u j ≫ q j = 𝟙 (X j)) (h : ∀ i j, i ≠ j → u i ≫ q j = 0) :
    biprod.desc u₀ (biproduct.desc u) ≫ biprod.lift q₀ (biproduct.lift q) =
      𝟙 (X₀ ⊞ ⨁ X) := by
  apply biprod.hom_ext'
  · apply biprod.hom_ext
    · simp [h₀₀]
    · apply biproduct.hom_ext
      intro j
      simp [h₀]
  · apply biproduct.hom_ext'
    intro i
    apply biprod.hom_ext
    · simp [h₁]
    · apply biproduct.hom_ext
      intro j
      by_cases hij : i = j
      · subst hij
        simp [hd]
      · simp [h i j hij, biproduct.ι_π_ne X hij]

/-- A direct sum decomposition by a seed and a finite family, each summand split into a
first part and a rest: the object is the sum of all first parts plus the sum of all rests,
and the two inclusions are the families of restricted maps. -/
theorem BigJSplitFamily.exists_rest_iso {C : Type*} [Category* C] [Preadditive C]
    [HasBinaryBiproducts C] {G A₀ : C} {n : ℕ} {A : Fin n → C}
    {a₀ : A₀ ⟶ G} {a : ∀ j, A j ⟶ G} (h : BigJSplitFamily a₀ a)
    {V₀ M₀ : C} {V M : Fin n → C} [HasBiproduct V] [HasBiproduct M]
    (k₀ : V₀ ⊞ M₀ ≅ A₀) (k : ∀ j, V j ⊞ M j ≅ A j) :
    ∃ e : (V₀ ⊞ ⨁ V) ⊞ (M₀ ⊞ ⨁ M) ≅ G,
      biprod.inl ≫ e.hom = biprod.desc (biprod.inl ≫ k₀.hom ≫ a₀)
        (biproduct.desc fun j => biprod.inl ≫ (k j).hom ≫ a j) ∧
      biprod.inr ≫ e.hom = biprod.desc (biprod.inr ≫ k₀.hom ≫ a₀)
        (biproduct.desc fun j => biprod.inr ≫ (k j).hom ≫ a j) := by
  obtain ⟨p₀, p, h1, h2, h3, h4, h5, h6⟩ := h.split
  have key : ∀ {X V M : C} (κ : V ⊞ M ≅ X) (π : G ⟶ X) (α : X ⟶ G),
      (π ≫ κ.inv ≫ biprod.fst) ≫ biprod.inl ≫ κ.hom ≫ α +
        (π ≫ κ.inv ≫ biprod.snd) ≫ biprod.inr ≫ κ.hom ≫ α = π ≫ α := by
    intro X V M κ π α
    have e : (π ≫ κ.inv ≫ biprod.fst) ≫ biprod.inl ≫ κ.hom ≫ α +
        (π ≫ κ.inv ≫ biprod.snd) ≫ biprod.inr ≫ κ.hom ≫ α =
        π ≫ κ.inv ≫ (biprod.fst ≫ biprod.inl + biprod.snd ≫ biprod.inr) ≫ κ.hom ≫ α := by
      simp only [Category.assoc, Preadditive.comp_add, Preadditive.add_comp]
    rw [e, biprod.total, Category.id_comp, Iso.inv_hom_id_assoc]
  have t1 : biprod.desc (biprod.inl ≫ k₀.hom ≫ a₀)
        (biproduct.desc fun j => biprod.inl ≫ (k j).hom ≫ a j) ≫
      biprod.lift (p₀ ≫ k₀.inv ≫ biprod.fst)
        (biproduct.lift fun j => p j ≫ (k j).inv ≫ biprod.fst) = 𝟙 (V₀ ⊞ ⨁ V) :=
    bigJFixed_desc_lift_id _ _ _ _ (by simp [reassoc_of% h1])
      (fun j => by simp [reassoc_of% h2 j]) (fun j => by simp [reassoc_of% h3 j])
      (fun j => by simp [reassoc_of% h4 j]) (fun i j hij => by simp [reassoc_of% h5 i j hij])
  have t2 : biprod.desc (biprod.inr ≫ k₀.hom ≫ a₀)
        (biproduct.desc fun j => biprod.inr ≫ (k j).hom ≫ a j) ≫
      biprod.lift (p₀ ≫ k₀.inv ≫ biprod.snd)
        (biproduct.lift fun j => p j ≫ (k j).inv ≫ biprod.snd) = 𝟙 (M₀ ⊞ ⨁ M) :=
    bigJFixed_desc_lift_id _ _ _ _ (by simp [reassoc_of% h1])
      (fun j => by simp [reassoc_of% h2 j]) (fun j => by simp [reassoc_of% h3 j])
      (fun j => by simp [reassoc_of% h4 j]) (fun i j hij => by simp [reassoc_of% h5 i j hij])
  have t3 : biprod.desc (biprod.inl ≫ k₀.hom ≫ a₀)
        (biproduct.desc fun j => biprod.inl ≫ (k j).hom ≫ a j) ≫
      biprod.lift (p₀ ≫ k₀.inv ≫ biprod.snd)
        (biproduct.lift fun j => p j ≫ (k j).inv ≫ biprod.snd) = 0 :=
    bigJFixed_desc_lift_zero _ _ _ _ (by simp [reassoc_of% h1])
      (fun j => by simp [reassoc_of% h2 j]) (fun j => by simp [reassoc_of% h3 j])
      (fun i j => by
        by_cases hij : i = j
        · subst hij
          simp [reassoc_of% h4 i]
        · simp [reassoc_of% h5 i j hij])
  have t4 : biprod.desc (biprod.inr ≫ k₀.hom ≫ a₀)
        (biproduct.desc fun j => biprod.inr ≫ (k j).hom ≫ a j) ≫
      biprod.lift (p₀ ≫ k₀.inv ≫ biprod.fst)
        (biproduct.lift fun j => p j ≫ (k j).inv ≫ biprod.fst) = 0 :=
    bigJFixed_desc_lift_zero _ _ _ _ (by simp [reassoc_of% h1])
      (fun j => by simp [reassoc_of% h2 j]) (fun j => by simp [reassoc_of% h3 j])
      (fun i j => by
        by_cases hij : i = j
        · subst hij
          simp [reassoc_of% h4 i]
        · simp [reassoc_of% h5 i j hij])
  have t5 : biprod.lift (p₀ ≫ k₀.inv ≫ biprod.fst)
        (biproduct.lift fun j => p j ≫ (k j).inv ≫ biprod.fst) ≫
      biprod.desc (biprod.inl ≫ k₀.hom ≫ a₀)
        (biproduct.desc fun j => biprod.inl ≫ (k j).hom ≫ a j) +
      biprod.lift (p₀ ≫ k₀.inv ≫ biprod.snd)
        (biproduct.lift fun j => p j ≫ (k j).inv ≫ biprod.snd) ≫
      biprod.desc (biprod.inr ≫ k₀.hom ≫ a₀)
        (biproduct.desc fun j => biprod.inr ≫ (k j).hom ≫ a j) = 𝟙 G := by
    simp only [biprod.lift_desc, biproduct.lift_desc]
    rw [add_add_add_comm, ← Finset.sum_add_distrib]
    simp only [key]
    exact h6
  have gen : ∀ {X Y : C} (α : X ⟶ G) (β : Y ⟶ G) (πX : G ⟶ X) (πY : G ⟶ Y),
      α ≫ πX = 𝟙 X → β ≫ πY = 𝟙 Y → α ≫ πY = 0 → β ≫ πX = 0 → πX ≫ α + πY ≫ β = 𝟙 G →
      ∃ e : X ⊞ Y ≅ G, biprod.inl ≫ e.hom = α ∧ biprod.inr ≫ e.hom = β := by
    intro X Y α β πX πY g₁ g₂ g₃ g₄ g₅
    refine ⟨⟨biprod.desc α β, biprod.lift πX πY, ?_, ?_⟩, biprod.inl_desc _ _,
      biprod.inr_desc _ _⟩
    · apply biprod.hom_ext'
      · apply biprod.hom_ext
        · simp [g₁]
        · simp [g₃]
      · apply biprod.hom_ext
        · simp [g₄]
        · simp [g₂]
    · rw [biprod.lift_desc]
      exact g₅
  exact gen _ _ _ _ t1 t2 t3 t4 t5

end HodgeAtoms.Stack
