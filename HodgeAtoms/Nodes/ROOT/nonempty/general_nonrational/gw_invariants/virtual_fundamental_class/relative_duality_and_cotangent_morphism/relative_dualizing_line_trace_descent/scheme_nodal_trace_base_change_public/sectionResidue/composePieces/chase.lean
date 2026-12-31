module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Iso
public import Mathlib.CategoryTheory.Functor.Basic
public import Mathlib.CategoryTheory.Whiskering

public section

open CategoryTheory

namespace HodgeAtoms

/-- The diagram chase behind the composition of two Koszul classes. -/
theorem koszulTraceComposite_chase {P X C Y : Type*} [Category* P] [Category* X] [Category* C]
    [Category* Y] (La : P ⥤ X) (Ri : C ⥤ P) (Ri' : Y ⥤ X) (Lk : C ⥤ Y) (bc : Ri ⋙ La ⟶ Lk ⋙ Ri')
    {z t : P} {x l : C} {q q₁ e e₁ tX : X} {o r₀ y₀ y : Y}
    (cmp : z ⟶ Ri.obj x) (ρ : x ⟶ l) (κ : Ri.obj l ⟶ t) (θ : La.obj t ⟶ tX) (v : Lk.obj l ⟶ y₀)
    (w : y₀ ⟶ y) (κ' : Ri'.obj y ⟶ tX) (mρ : Lk.obj x ⟶ r₀) (ρ' : r₀ ⟶ y₀) (m₀ : La.obj z ⟶ q)
    (c₀ : q ≅ Ri'.obj r₀) (δ : q ⟶ q₁) (hδ : IsIso δ) (m₁ : La.obj z ⟶ q₁) (hm₁ : IsIso m₁)
    (τ' : q₁ ⟶ tX) (η₁ : e₁ ⟶ q₁) (b : e₁ ⟶ e) (η : e ⟶ Ri'.obj o) (ηψ : o ⟶ r₀) (μ : o ⟶ y₀)
    (g : e ⟶ tX)
    (h1 : (bc.app l ≫ Ri'.map (v ≫ w)) ≫ κ' = La.map κ ≫ θ) (hρ : mρ ≫ ρ' = Lk.map ρ ≫ v)
    (h2 : m₀ ≫ c₀.hom = La.map cmp ≫ bc.app x ≫ Ri'.map mρ)
    (hm : m₀ ≫ δ = m₁) (hτ : m₁ ≫ τ' = La.map (cmp ≫ Ri.map ρ ≫ κ) ≫ θ)
    (h3 : η₁ = b ≫ η ≫ Ri'.map ηψ ≫ c₀.inv ≫ δ)
    (h4 : ηψ ≫ ρ' = μ) (h5 : η ≫ Ri'.map (μ ≫ w) ≫ κ' = g) :
    η₁ ≫ τ' = b ≫ g := by
  have n := bc.naturality ρ
  simp only [Functor.comp_map] at n
  have key : m₀ ≫ δ ≫ τ' = m₀ ≫ c₀.hom ≫ Ri'.map (ρ' ≫ w) ≫ κ' := by
    calc m₀ ≫ δ ≫ τ' = La.map (cmp ≫ Ri.map ρ ≫ κ) ≫ θ := by rw [← hτ, ← hm, Category.assoc]
      _ = La.map cmp ≫ La.map (Ri.map ρ) ≫ La.map κ ≫ θ := by simp
      _ = La.map cmp ≫ (La.map (Ri.map ρ) ≫ bc.app l) ≫ Ri'.map (v ≫ w) ≫ κ' := by
          rw [← h1]; simp only [Category.assoc]
      _ = La.map cmp ≫ bc.app x ≫ Ri'.map ((Lk.map ρ ≫ v) ≫ w) ≫ κ' := by
          rw [n]; simp only [Category.assoc, Functor.map_comp]
      _ = (La.map cmp ≫ bc.app x ≫ Ri'.map mρ) ≫ Ri'.map (ρ' ≫ w) ≫ κ' := by
          rw [← hρ]; simp only [Category.assoc, Functor.map_comp]
      _ = _ := by rw [← h2, Category.assoc]
  have hm₀ : IsIso m₀ := by
    have : m₀ = m₁ ≫ inv δ := by rw [← hm, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
    rw [this]; infer_instance
  rw [cancel_epi] at key
  rw [h3, ← h5, ← h4]
  simp only [Category.assoc]
  rw [key, Iso.inv_hom_id_assoc]
  simp only [Category.assoc, Functor.map_comp]

/-- `koszulTraceComposite_chase` for composition isomorphisms given as maps of functors. -/
theorem koszulTraceComposite_functor_chase {P X C Y Z Z₀ Z₁ : Type*} [Category* P] [Category* X]
    [Category* C] [Category* Y] [Category* Z] [Category* Z₀] [Category* Z₁]
    (La : P ⥤ X) (Ri : C ⥤ P) (Ri' : Y ⥤ X) (Lk : C ⥤ Y) (bc : Ri ⋙ La ⟶ Lk ⋙ Ri')
    (Rs : Z ⥤ C) (Rσ : Z ⥤ P) (cσ : Rσ ≅ Rs ⋙ Ri) (R₀ : Z₀ ⥤ Y) (R₀₁ : Z₀ ⥤ X)
    (c₀ : R₀₁ ≅ R₀ ⋙ Ri')
    (R₁ : Z₁ ⥤ X)
    {K : Z} {N : Z₀} {N₁ : Z₁} {t : P} {l : C} {e e₁ tX : X} {o y₀ y : Y}
    (mρ : Lk.obj (Rs.obj K) ⟶ R₀.obj N) (m₀ : La.obj (Rσ.obj K) ⟶ R₀₁.obj N)
    (m₁ : La.obj (Rσ.obj K) ⟶ R₁.obj N₁)
    (ρ : Rs.obj K ⟶ l) (κ : Ri.obj l ⟶ t) (θ : La.obj t ⟶ tX) (v : Lk.obj l ⟶ y₀)
    (w : y₀ ⟶ y) (κ' : Ri'.obj y ⟶ tX) (ρ' : R₀.obj N ⟶ y₀)
    (δ : R₀₁.obj N ⟶ R₁.obj N₁) (hδ : IsIso δ) (hm₁ : IsIso m₁)
    (τ' : R₁.obj N₁ ⟶ tX) (η₁ : e₁ ⟶ R₁.obj N₁) (b : e₁ ⟶ e) (η : e ⟶ Ri'.obj o)
    (ηψ : o ⟶ R₀.obj N) (μ : o ⟶ y₀) (g : e ⟶ tX)
    (h1 : (bc.app l ≫ Ri'.map (v ≫ w)) ≫ κ' = La.map κ ≫ θ)
    (hρ : mρ ≫ ρ' = Lk.map ρ ≫ v)
    (h2 : m₀ ≫ c₀.hom.app N =
      La.map (cσ.hom.app K) ≫ bc.app (Rs.obj K) ≫ Ri'.map mρ)
    (hm : m₀ ≫ δ = m₁)
    (hτ : m₁ ≫ τ' = La.map (cσ.hom.app K ≫ Ri.map ρ ≫ κ) ≫ θ)
    (h3 : η₁ = b ≫ η ≫ Ri'.map ηψ ≫ c₀.inv.app N ≫ δ)
    (h4 : ηψ ≫ ρ' = μ) (h5 : η ≫ Ri'.map (μ ≫ w) ≫ κ' = g) :
    η₁ ≫ τ' = b ≫ g :=
  koszulTraceComposite_chase La Ri Ri' Lk bc (cσ.hom.app K) ρ κ θ v w κ' mρ ρ'
    m₀ (c₀.app N) δ hδ m₁ hm₁ τ' η₁ b η ηψ μ g h1 hρ h2 hm
    hτ h3 h4 h5

/-- Two squares side by side. -/
theorem comp_eq_of_comp_eq {A : Type*} [Category* A] {M N K M' N' : A} {x : M ⟶ N} {y : N ⟶ K}
    {u : M ⟶ M'} {v : M' ⟶ K} {z : K ⟶ N'} {w : M' ⟶ N'} (h : x ≫ y = u ≫ v) (h' : v ≫ z = w) :
    x ≫ y ≫ z = u ≫ w := by
  rw [← h', ← Category.assoc, h, Category.assoc]

/-- An equation with the inverse of an isomorphism `m`, stated with a map `τ'` that `m` carries to the
given map. -/
theorem exists_isIso_inv_comp_iff {A : Type*} [Category* A] {M N S V : A} {J : Type*} {Q : J → Prop}
    {m m' : M ⟶ N} (hm : m = m') {η η' : S ⟶ N} (hη : η = η') (x : M ⟶ V) {w w' : J → (S ⟶ V)}
    (hw : ∀ j, w j = w' j) :
    (∃ (_ : IsIso m) (j : J), Q j ∧ η ≫ inv m ≫ x = w j) ↔
      ∃ (_ : IsIso m') (j : J) (τ' : N ⟶ V), Q j ∧ m' ≫ τ' = x ∧ η' ≫ τ' = w' j := by
  subst hm hη
  constructor
  · rintro ⟨h, j, hj, e⟩
    exact ⟨h, j, inv m ≫ x, hj, IsIso.hom_inv_id_assoc _ _, e.trans (hw j)⟩
  · rintro ⟨h, j, τ', hj, h1, h2⟩
    exact ⟨h, j, hj, by rw [← h1, IsIso.inv_hom_id_assoc, h2, hw]⟩

end HodgeAtoms
