module

public import Mathlib.CategoryTheory.Category.Cat
public import Mathlib.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
public import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
public import TauCeti.CategoryTheory.Category.Cat

public noncomputable section

open CategoryTheory Bicategory

open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- A 2-cell in `Cat` remembered with all of its boundaries. -/
def catCell {C D : Cat.{1,1}} {F G : C ⟶ D} (α : F ⟶ G) :
    Σ (C D : Cat.{1,1}) (F G : C ⟶ D), (F ⟶ G) :=
  ⟨C, D, F, G, α⟩

/-- `γ` is `α` followed by `β`, after identifying their boundary data. -/
def CatPastes {C D : Cat.{1,1}} {F H : C ⟶ D} (γ : F ⟶ H)
    {C₁ D₁ : Cat.{1,1}} {F₁ G₁ : C₁ ⟶ D₁} (α : F₁ ⟶ G₁)
    {C₂ D₂ : Cat.{1,1}} {G₂ H₂ : C₂ ⟶ D₂} (β : G₂ ⟶ H₂) : Prop :=
  ∃ (G : C ⟶ D) (α' : F ⟶ G) (β' : G ⟶ H),
    γ = α' ≫ β' ∧ catCell α' = catCell α ∧ catCell β' = catCell β

theorem CatPastes.congr
    {C D : Cat.{1,1}} {F H : C ⟶ D} {γ : F ⟶ H}
    {C₁ D₁ : Cat.{1,1}} {F₁ G₁ : C₁ ⟶ D₁} {α : F₁ ⟶ G₁}
    {C₂ D₂ : Cat.{1,1}} {G₂ H₂ : C₂ ⟶ D₂} {β : G₂ ⟶ H₂}
    (h : CatPastes γ α β)
    {C' D' : Cat.{1,1}} {F' H' : C' ⟶ D'} {γ' : F' ⟶ H'}
    {C₁' D₁' : Cat.{1,1}} {F₁' G₁' : C₁' ⟶ D₁'} {α' : F₁' ⟶ G₁'}
    {C₂' D₂' : Cat.{1,1}} {G₂' H₂' : C₂' ⟶ D₂'} {β' : G₂' ⟶ H₂'}
    (hγ : catCell γ = catCell γ')
    (hα : catCell α = catCell α')
    (hβ : catCell β = catCell β') :
    CatPastes γ' α' β' := by
  dsimp only [catCell] at hγ hα hβ
  cases hγ
  cases hα
  cases hβ
  exact h

theorem CatPastes.cancel3
    {C D : Cat.{1,1}} {F F' G H : C ⟶ D}
    {d e : F ⟶ H} {ρ₁₂ : F ⟶ G} {ρ₁ : F ⟶ F'} {ρ₂ : F' ⟶ G} {l : G ⟶ H}
    [IsIso l]
    (h1 : CatPastes d ρ₁₂ l) (h2 : CatPastes e ρ₂ l) (h3 : CatPastes d ρ₁ e) :
    CatPastes ρ₁₂ ρ₁ ρ₂ := by
  obtain ⟨G₁, x, y, hd, hx, hy⟩ := h1
  dsimp only [catCell] at hx hy
  cases hx
  cases hy
  obtain ⟨G₂, x₂, y₂, he, hx₂, hy₂⟩ := h2
  dsimp only [catCell] at hx₂ hy₂
  cases hx₂
  cases hy₂
  obtain ⟨G₃, x₃, y₃, hd₃, hx₃, hy₃⟩ := h3
  dsimp only [catCell] at hx₃ hy₃
  cases hx₃
  cases hy₃
  refine ⟨_, ρ₁, ρ₂, ?_, rfl, rfl⟩
  rw [← cancel_mono l, ← hd, hd₃, he, Category.assoc]

theorem CatPastes.cancel_id
    {C D : Cat.{1,1}} {F H : C ⟶ D} {d : F ⟶ H}
    {ρ : F ⟶ F} [IsIso d] (h : CatPastes d ρ d) :
    ∃ h : F = F, ρ = eqToHom h := by
  obtain ⟨G, x, y, hd, hx, hy⟩ := h
  cases hx
  cases hy
  refine ⟨rfl, ?_⟩
  rw [← cancel_mono d, ← hd]
  simp

lemma catCell_of_heq {Γ : Type*} [Bicategory Γ]
    {A A' B B' : Γ ⥤ᵖ Cat.{1,1}} (hA : A = A') (hB : B = B')
    {f g : A ⟶ B} {f' g' : A' ⟶ B'} (hf : HEq f f') (hg : HEq g g')
    {α : f ≅ g} {β : f' ≅ g'} (h : HEq α β) (U : Γ) :
    catCell (α.hom.as.app U) = catCell (β.hom.as.app U) := by
  subst hA hB
  cases eq_of_heq hf
  cases eq_of_heq hg
  cases eq_of_heq h
  rfl

lemma isIso_component {Γ : Type*} [Bicategory Γ]
    {A B : Γ ⥤ᵖ Cat.{1,1}} {f g : A ⟶ B} (α : f ≅ g) (U : Γ) :
    IsIso (α.hom.as.app U) :=
  ⟨α.inv.as.app U, congrArg (fun z => z.as.app U) α.hom_inv_id,
    congrArg (fun z => z.as.app U) α.inv_hom_id⟩

lemma eq_eqToHom_of_comp {C : Type*} [Category C] {X Y : C}
    (a : X ⟶ Y) (b : Y ⟶ X) (h : X = Y) (ha : a = eqToHom h)
    (hab : a ≫ b = 𝟙 X) : b = eqToHom h.symm := by
  subst h
  subst ha
  simpa using hab

lemma eqToHom_of_heq_id {C D E : Cat.{1,1}} (h : C = D) (h' : E = C)
    {F G : C ⟶ D} (hF : F = eqToHom h) (hG : G = eqToHom h)
    (α : F ⟶ G) (hα : HEq α (𝟙 (𝟙 E))) : ∃ k, α = eqToHom k := by
  subst h
  subst h'
  subst hF
  subst hG
  refine ⟨rfl, ?_⟩
  exact eq_of_heq hα

theorem cat_refinement_paste
    {M₀ M₁ F₀' F₁' F₀ F₁ L₀ L₁ : Cat.{1,1}}
    {j₀ : M₀ ⟶ F₀'} {j₁ : M₁ ⟶ F₁'} {f' : F₀' ⟶ F₁'}
    {χ₀ : F₀' ⟶ F₀} {χ₁ : F₁' ⟶ F₁} {f : F₀ ⟶ F₁}
    {l₀ : M₀ ⟶ L₀} {l₁ : M₁ ⟶ L₁} {k₀ : L₀ ⟶ F₀} {k₁ : L₁ ⟶ F₁}
    {g : L₀ ⟶ L₁} {a : M₀ ⟶ M₁}
    {n : f' ≫ χ₁ ⟶ χ₀ ≫ f}
    {u₀ : j₀ ≫ χ₀ ⟶ l₀ ≫ k₀}
    {u₁ : l₁ ≫ k₁ ⟶ j₁ ≫ χ₁}
    (hj₀ : ∃ h, j₀ = eqToHom h) (hj₁ : ∃ h, j₁ = eqToHom h)
    (hχ₀ : ∃ h, χ₀ = eqToHom h) (hχ₁ : ∃ h, χ₁ = eqToHom h)
    (hl₀ : ∃ h, l₀ = eqToHom h) (hl₁ : ∃ h, l₁ = eqToHom h)
    (hk₀ : ∃ h, k₀ = eqToHom h) (hk₁ : ∃ h, k₁ = eqToHom h)
    (hn : ∃ h, n = eqToHom h) (hu₀ : ∃ h, u₀ = eqToHom h)
    (hu₁ : ∃ h, u₁ = eqToHom h)
    {direct : j₀ ≫ f' ⟶ a ≫ j₁}
    {cell : k₀ ≫ f ⟶ g ≫ k₁}
    {loc : l₀ ≫ g ⟶ a ≫ l₁} :
    (direct ▷ χ₁ =
      (α_ j₀ f' χ₁).hom ≫ j₀ ◁ n ≫ (α_ j₀ χ₀ f).inv ≫ u₀ ▷ f ≫
        (α_ l₀ k₀ f).hom ≫ l₀ ◁ (𝟙 _ ≫ cell ≫ 𝟙 _) ≫
        (α_ l₀ g k₁).inv ≫ loc ▷ k₁ ≫ (α_ a l₁ k₁).hom ≫ a ◁ u₁ ≫
        (α_ a j₁ χ₁).inv) →
    CatPastes direct cell loc := by
  obtain ⟨h, hj₀⟩ := hj₀
  cases h
  simp only [CategoryTheory.eqToHom_refl] at hj₀
  subst hj₀
  obtain ⟨h, hj₁⟩ := hj₁
  cases h
  simp only [CategoryTheory.eqToHom_refl] at hj₁
  subst hj₁
  obtain ⟨h, hχ₀⟩ := hχ₀
  cases h
  simp only [CategoryTheory.eqToHom_refl] at hχ₀
  subst hχ₀
  obtain ⟨h, hχ₁⟩ := hχ₁
  cases h
  simp only [CategoryTheory.eqToHom_refl] at hχ₁
  subst hχ₁
  obtain ⟨h, hl₀⟩ := hl₀
  cases h
  simp only [CategoryTheory.eqToHom_refl] at hl₀
  subst hl₀
  obtain ⟨h, hl₁⟩ := hl₁
  cases h
  simp only [CategoryTheory.eqToHom_refl] at hl₁
  subst hl₁
  obtain ⟨h, hk₀⟩ := hk₀
  cases h
  simp only [CategoryTheory.eqToHom_refl] at hk₀
  subst hk₀
  obtain ⟨h, hk₁⟩ := hk₁
  cases h
  simp only [CategoryTheory.eqToHom_refl] at hk₁
  subst hk₁
  obtain ⟨hn_eq, hn⟩ := hn
  obtain ⟨hu₀_eq, hu₀⟩ := hu₀
  obtain ⟨hu₁_eq, hu₁⟩ := hu₁
  have hf : f' = f := by simpa using hn_eq
  subst hf
  have hn_id : n = 𝟙 _ := by
    rw [hn]
    exact CategoryTheory.eqToHom_refl _ hn_eq
  have hu₀_id : u₀ = 𝟙 _ := by
    rw [hu₀]
    exact CategoryTheory.eqToHom_refl _ hu₀_eq
  have hu₁_id : u₁ = 𝟙 _ := by
    rw [hu₁]
    exact CategoryTheory.eqToHom_refl _ hu₁_eq
  revert loc
  revert cell
  revert direct
  intro direct cell loc H
  rw [hn_id, hu₀_id, hu₁_id] at H
  refine ⟨g, cell, loc, ?_, rfl, rfl⟩
  ext x
  have this := congrArg (fun z => z.toNatTrans.app x) H
  simp only [CategoryTheory.Cat.Hom₂.comp_app,
    CategoryTheory.Cat.whiskerLeft_app, CategoryTheory.Cat.whiskerRight_app,
    CategoryTheory.Cat.associator_hom, CategoryTheory.Cat.associator_inv,
    CategoryTheory.Cat.leftUnitor_hom, CategoryTheory.Cat.leftUnitor_inv,
    CategoryTheory.Cat.rightUnitor_hom, CategoryTheory.Cat.rightUnitor_inv,
    CategoryTheory.Cat.Hom₂.id_app, CategoryTheory.Cat.Hom.id_toFunctor,
    CategoryTheory.Cat.Hom.comp_toFunctor, CategoryTheory.Functor.id_map,
    CategoryTheory.Functor.map_id, CategoryTheory.Functor.id_obj,
    CategoryTheory.Functor.comp_obj, CategoryTheory.Functor.comp_map,
    Category.id_comp, Category.comp_id] at this
  simpa using this

theorem cat_successive_paste
    {M₀ M₁ N₀ N₁ F₀' F₁' F₀ F₁ L₀ L₁ : Cat.{1,1}}
    {j₀ : M₀ ⟶ F₀'} {j₁ : M₁ ⟶ F₁'} {f' : F₀' ⟶ F₁'}
    {χ₀ : F₀' ⟶ F₀} {χ₁ : F₁' ⟶ F₁} {f : F₀ ⟶ F₁}
    {l₀ : N₀ ⟶ L₀} {l₁ : N₁ ⟶ L₁} {k₀ : L₀ ⟶ F₀} {k₁ : L₁ ⟶ F₁}
    {g : L₀ ⟶ L₁} {a' : N₀ ⟶ N₁} {a : M₀ ⟶ M₁}
    {d₀ : M₀ ⟶ N₀} {d₁ : M₁ ⟶ N₁}
    {n : f' ≫ χ₁ ⟶ χ₀ ≫ f}
    {σ₀ : j₀ ≫ χ₀ ⟶ d₀ ≫ (l₀ ≫ k₀)}
    {σ₁ : d₁ ≫ (l₁ ≫ k₁) ⟶ j₁ ≫ χ₁}
    {V : d₀ ≫ a' ⟶ a ≫ d₁}
    (hj₀ : ∃ h, j₀ = eqToHom h) (hj₁ : ∃ h, j₁ = eqToHom h)
    (hχ₀ : ∃ h, χ₀ = eqToHom h) (hχ₁ : ∃ h, χ₁ = eqToHom h)
    (hl₀ : ∃ h, l₀ = eqToHom h) (hl₁ : ∃ h, l₁ = eqToHom h)
    (hk₀ : ∃ h, k₀ = eqToHom h) (hk₁ : ∃ h, k₁ = eqToHom h)
    (hd₀ : ∃ h, d₀ = eqToHom h) (hd₁ : ∃ h, d₁ = eqToHom h)
    (hn : ∃ h, n = eqToHom h) (hσ₀ : ∃ h, σ₀ = eqToHom h)
    (hσ₁ : ∃ h, σ₁ = eqToHom h) (hV : ∃ h, V = eqToHom h)
    {ρ : j₀ ≫ f' ⟶ a ≫ j₁}
    {cell : k₀ ≫ f ⟶ g ≫ k₁}
    {loc : l₀ ≫ g ⟶ a' ≫ l₁}
    (paste : CatPastes ρ cell loc) :
    ρ ▷ χ₁ =
      (α_ j₀ f' χ₁).hom ≫ j₀ ◁ n ≫ (α_ j₀ χ₀ f).inv ≫ σ₀ ▷ f ≫
        (α_ d₀ (l₀ ≫ k₀) f).hom ≫
        d₀ ◁ ((α_ l₀ k₀ f).hom ≫ l₀ ◁ (𝟙 _ ≫ cell ≫ 𝟙 _) ≫
          (α_ l₀ g k₁).inv ≫ loc ▷ k₁ ≫ (α_ a' l₁ k₁).hom) ≫
        (α_ d₀ a' (l₁ ≫ k₁)).inv ≫ V ▷ (l₁ ≫ k₁) ≫
        (α_ a d₁ (l₁ ≫ k₁)).hom ≫ a ◁ σ₁ ≫ (α_ a j₁ χ₁).inv := by
  obtain ⟨h, hj₀⟩ := hj₀
  cases h
  simp only [CategoryTheory.eqToHom_refl] at hj₀
  subst hj₀
  obtain ⟨h, hj₁⟩ := hj₁
  cases h
  simp only [CategoryTheory.eqToHom_refl] at hj₁
  subst hj₁
  obtain ⟨h, hχ₀⟩ := hχ₀
  cases h
  simp only [CategoryTheory.eqToHom_refl] at hχ₀
  subst hχ₀
  obtain ⟨h, hχ₁⟩ := hχ₁
  cases h
  simp only [CategoryTheory.eqToHom_refl] at hχ₁
  subst hχ₁
  obtain ⟨h, hl₀⟩ := hl₀
  cases h
  simp only [CategoryTheory.eqToHom_refl] at hl₀
  subst hl₀
  obtain ⟨h, hl₁⟩ := hl₁
  cases h
  simp only [CategoryTheory.eqToHom_refl] at hl₁
  subst hl₁
  obtain ⟨h, hk₀⟩ := hk₀
  cases h
  simp only [CategoryTheory.eqToHom_refl] at hk₀
  subst hk₀
  obtain ⟨h, hk₁⟩ := hk₁
  cases h
  simp only [CategoryTheory.eqToHom_refl] at hk₁
  subst hk₁
  obtain ⟨h, hd₀⟩ := hd₀
  cases h
  simp only [CategoryTheory.eqToHom_refl] at hd₀
  subst hd₀
  obtain ⟨h, hd₁⟩ := hd₁
  cases h
  simp only [CategoryTheory.eqToHom_refl] at hd₁
  subst hd₁
  obtain ⟨hn_eq, hn⟩ := hn
  obtain ⟨hσ₀_eq, hσ₀⟩ := hσ₀
  obtain ⟨hσ₁_eq, hσ₁⟩ := hσ₁
  obtain ⟨hV_eq, hV⟩ := hV
  have hf : f' = f := by simpa using hn_eq
  subst hf
  have ha : a' = a := by simpa using hV_eq
  subst ha
  have hn_id : n = 𝟙 _ := by
    rw [hn]
    exact CategoryTheory.eqToHom_refl _ hn_eq
  have hσ₀_id : σ₀ = 𝟙 _ := by
    rw [hσ₀]
    exact CategoryTheory.eqToHom_refl _ hσ₀_eq
  have hσ₁_id : σ₁ = 𝟙 _ := by
    rw [hσ₁]
    exact CategoryTheory.eqToHom_refl _ hσ₁_eq
  have hV_id : V = 𝟙 _ := by
    rw [hV]
    exact CategoryTheory.eqToHom_refl _ hV_eq
  rw [hn_id, hσ₀_id, hσ₁_id, hV_id]
  obtain ⟨G, x, y, hρ, hx, hy⟩ := paste
  cases hx
  cases hy
  subst hρ
  ext z
  simp only [CategoryTheory.Cat.Hom₂.comp_app, CategoryTheory.Cat.Hom₂.id_app,
    CategoryTheory.Cat.whiskerLeft_app, CategoryTheory.Cat.whiskerRight_app,
    CategoryTheory.Cat.associator_hom, CategoryTheory.Cat.associator_inv,
    CategoryTheory.Cat.leftUnitor_hom, CategoryTheory.Cat.leftUnitor_inv,
    CategoryTheory.Cat.rightUnitor_hom, CategoryTheory.Cat.rightUnitor_inv,
    CategoryTheory.Cat.Hom.id_toFunctor, CategoryTheory.Cat.Hom.comp_toFunctor,
    CategoryTheory.Functor.id_map, CategoryTheory.Functor.map_id,
    CategoryTheory.Functor.id_obj, CategoryTheory.Functor.comp_obj,
    CategoryTheory.Functor.comp_map, Category.id_comp, Category.comp_id]

theorem cat_identity_paste
    {M₀ M₁ F₀' F₁' F₀ F₁ : Cat.{1,1}}
    {k₀ : M₀ ⟶ F₀'} {u₀ : F₀' ⟶ F₀}
    {k₁ : M₁ ⟶ F₁'} {u₁ : F₁' ⟶ F₁}
    {i₀ : M₀ ⟶ F₀} {i₁ : M₁ ⟶ F₁}
    {c : F₀ ⟶ F₁} {rc : F₀' ⟶ F₁'} {c' : M₀ ⟶ M₁}
    {σ₀ : i₀ ⟶ k₀ ≫ u₀} {n : u₀ ≫ c ⟶ rc ≫ u₁}
    {ρ : k₀ ≫ rc ⟶ c' ≫ k₁} {σ₁ : k₁ ≫ u₁ ⟶ i₁}
    {w : c' ≫ i₁ ⟶ i₀ ≫ c}
    (hk₀ : ∃ h, k₀ = eqToHom h) (hu₀ : ∃ h, u₀ = eqToHom h)
    (hk₁ : ∃ h, k₁ = eqToHom h) (hu₁ : ∃ h, u₁ = eqToHom h)
    (hi₀ : ∃ h, i₀ = eqToHom h) (hi₁ : ∃ h, i₁ = eqToHom h)
    (hσ₀ : ∃ h, σ₀ = eqToHom h) (hn : ∃ h, n = eqToHom h)
    (hρ : ∃ h, ρ = eqToHom h) (hσ₁ : ∃ h, σ₁ = eqToHom h)
    (hw : ∃ h, w = eqToHom h) :
    σ₀ ▷ c ≫ (α_ k₀ u₀ c).hom ≫ k₀ ◁ n ≫ (α_ k₀ rc u₁).inv ≫
      ρ ▷ u₁ ≫ (α_ c' k₁ u₁).hom ≫ c' ◁ σ₁ ≫ w = 𝟙 _ := by
  obtain ⟨h, hk₀⟩ := hk₀
  cases h
  simp only [CategoryTheory.eqToHom_refl] at hk₀
  subst hk₀
  obtain ⟨h, hu₀⟩ := hu₀
  cases h
  simp only [CategoryTheory.eqToHom_refl] at hu₀
  subst hu₀
  obtain ⟨h, hk₁⟩ := hk₁
  cases h
  simp only [CategoryTheory.eqToHom_refl] at hk₁
  subst hk₁
  obtain ⟨h, hu₁⟩ := hu₁
  cases h
  simp only [CategoryTheory.eqToHom_refl] at hu₁
  subst hu₁
  obtain ⟨h, hi₀⟩ := hi₀
  cases h
  simp only [CategoryTheory.eqToHom_refl] at hi₀
  subst hi₀
  obtain ⟨h, hi₁⟩ := hi₁
  cases h
  simp only [CategoryTheory.eqToHom_refl] at hi₁
  subst hi₁
  obtain ⟨hσ₀_eq, hσ₀⟩ := hσ₀
  obtain ⟨hn_eq, hn⟩ := hn
  obtain ⟨hρ_eq, hρ⟩ := hρ
  obtain ⟨hσ₁_eq, hσ₁⟩ := hσ₁
  obtain ⟨hw_eq, hw⟩ := hw
  have hc : c = rc := by simpa using hn_eq
  subst hc
  have hc' : c = c' := by simpa using hw_eq.symm
  subst hc'
  have hσ₀_id : σ₀ = 𝟙 _ := by
    rw [hσ₀]
    exact CategoryTheory.eqToHom_refl _ hσ₀_eq
  have hn_id : n = 𝟙 _ := by
    rw [hn]
    exact CategoryTheory.eqToHom_refl _ hn_eq
  have hρ_id : ρ = 𝟙 _ := by
    rw [hρ]
    exact CategoryTheory.eqToHom_refl _ hρ_eq
  have hσ₁_id : σ₁ = 𝟙 _ := by
    rw [hσ₁]
    exact CategoryTheory.eqToHom_refl _ hσ₁_eq
  have hw_id : w = 𝟙 _ := by
    rw [hw]
    exact CategoryTheory.eqToHom_refl _ hw_eq
  rw [hσ₀_id, hn_id, hρ_id, hσ₁_id, hw_id]
  simp only [CategoryTheory.Cat.Hom₂.comp_app, CategoryTheory.Cat.Hom₂.id_app,
    CategoryTheory.Cat.whiskerLeft_app, CategoryTheory.Cat.whiskerRight_app,
    CategoryTheory.Cat.associator_hom, CategoryTheory.Cat.associator_inv,
    CategoryTheory.Cat.leftUnitor_hom, CategoryTheory.Cat.leftUnitor_inv,
    CategoryTheory.Cat.rightUnitor_hom, CategoryTheory.Cat.rightUnitor_inv,
    CategoryTheory.Cat.Hom.id_toFunctor, CategoryTheory.Cat.Hom.comp_toFunctor,
    CategoryTheory.Functor.id_map, CategoryTheory.Functor.map_id,
    CategoryTheory.Functor.id_obj, CategoryTheory.Functor.comp_obj,
    CategoryTheory.Functor.comp_map,
    CategoryTheory.Bicategory.id_whiskerRight,
    CategoryTheory.Bicategory.id_whiskerLeft,
    CategoryTheory.Bicategory.whiskerLeft_id,
    CategoryTheory.Bicategory.whiskerRight_id,
    Category.id_comp, Category.comp_id]

end HodgeAtoms.Stack
