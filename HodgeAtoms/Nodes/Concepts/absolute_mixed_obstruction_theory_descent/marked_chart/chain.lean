module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.EqToHom

public section

open CategoryTheory

namespace HodgeAtoms.Stack

/-- Composites of identifications of objects are identifications of objects. -/
theorem eqToHom_comp_of {C : Type*} [Category* C] {a b c : C} {f : a ⟶ b} {g : b ⟶ c}
    (hf : ∃ h, f = eqToHom h) (hg : ∃ h, g = eqToHom h) : ∃ h, f ≫ g = eqToHom h := by
  obtain ⟨h, rfl⟩ := hf
  obtain ⟨h', rfl⟩ := hg
  exact ⟨h.trans h', eqToHom_trans _ _⟩

/-- If a composite and its second arrow are identifications of objects, so is the first. -/
theorem eqToHom_of_comp {C : Type*} [Category* C] {a b c : C} {f : a ⟶ b} {g : b ⟶ c}
    (hg : ∃ h, g = eqToHom h) (hfg : ∃ h, f ≫ g = eqToHom h) : ∃ h, f = eqToHom h := by
  obtain ⟨h, rfl⟩ := hg
  obtain ⟨h', hf⟩ := hfg
  subst h
  exact ⟨h', by simpa using hf⟩

/-- If a composite and its first arrow are identifications of objects, so is the second. -/
theorem eqToHom_of_comp_left {C : Type*} [Category* C] {a b c : C} {f : a ⟶ b} {g : b ⟶ c}
    (hf : ∃ h, f = eqToHom h) (hfg : ∃ h, f ≫ g = eqToHom h) : ∃ h, g = eqToHom h := by
  obtain ⟨h, rfl⟩ := hf
  obtain ⟨h', hg⟩ := hfg
  subst h
  exact ⟨h', by simpa using hg⟩

/-- Two identifications of the same objects agree, also when followed by an arrow. -/
theorem comp_congr_of_eqToHom {C : Type*} [Category* C] {a b c : C} {f g : a ⟶ b}
    (hf : ∃ h, f = eqToHom h) (hg : ∃ h, g = eqToHom h) (u : b ⟶ c) : f ≫ u = g ≫ u := by
  obtain ⟨h, rfl⟩ := hf
  obtain ⟨h', rfl⟩ := hg
  rfl

/-- Isomorphic functors take an arrow to identifications of objects together, when the components
of the isomorphism are identifications. -/
theorem eqToHom_map_of_iso {C D : Type*} [Category* C] [Category* D] {F G : C ⥤ D} (i : F ≅ G)
    (hi : ∀ x, ∃ h, i.hom.app x = eqToHom h) {x y : C} (f : x ⟶ y)
    (hf : ∃ h, G.map f = eqToHom h) : ∃ h, F.map f = eqToHom h :=
  eqToHom_of_comp (hi y) (i.hom.naturality f ▸ eqToHom_comp_of (hi x) hf)

/-- A functor that takes two arrows to identifications of objects, and a third to an identification
followed by a given arrow, takes their composite to an identification followed by that arrow. -/
theorem map_comp_eqToHom_comp {C D : Type*} [Category* C] [Category* D] (p : C ⥤ D) {a b c d : C}
    {f : a ⟶ b} {g : b ⟶ c} {k : c ⟶ d} {r : a ⟶ d} (hr : r = f ≫ g ≫ k)
    (hf : ∃ h, p.map f = eqToHom h) (hg : ∃ h, p.map g = eqToHom h) {t : D} {u : t ⟶ p.obj d}
    (hk : ∃ h, p.map k = eqToHom h ≫ u) : ∃ h, p.map r = eqToHom h ≫ u := by
  obtain ⟨h₁, hf⟩ := hf
  obtain ⟨h₂, hg⟩ := hg
  obtain ⟨h₃, hk⟩ := hk
  refine ⟨h₁.trans (h₂.trans h₃), ?_⟩
  rw [hr, p.map_comp, p.map_comp, hf, hg, hk, eqToHom_trans_assoc, eqToHom_trans_assoc]

/-- The classifying arrow of a marked atlas, read off from the equation of its corner. -/
theorem markedCorner_chain {C : Type*} [Category* C]
    {l r₁ r₂ d₁ d₂ d₃ d₄ d₅ d₆ n₁ n₂ lU t : C}
    {m : l ⟶ r₂} {κ : r₁ ⟶ r₂} {κ' : r₂ ⟶ r₁} (hκ : κ' ≫ κ = 𝟙 _)
    {ρ : r₁ ⟶ t} {i₁ : r₁ ⟶ d₁} {i₂ : r₂ ⟶ d₂} {jq : d₁ ⟶ d₂} {jb : d₂ ⟶ d₃} {en : d₃ ⟶ n₁}
    {T : n₁ ⟶ n₂} {e' : n₂ ⟶ d₄} {e'' : d₄ ⟶ n₂} (he : e' ≫ e'' = 𝟙 _)
    {jh : d₄ ⟶ d₅} {b : d₅ ⟶ t} {ja : d₁ ⟶ d₆} {b' : d₆ ⟶ t} {g : l ⟶ n₁} {g₂ : n₂ ⟶ lU}
    {ε : lU ⟶ t} (hρ : ρ = i₁ ≫ ja ≫ b') (hn : κ ≫ i₂ = i₁ ≫ jq)
    (hc : jq ≫ jb ≫ en ≫ T ≫ e' ≫ jh ≫ b = ja ≫ b') (ht : jh ≫ b = e'' ≫ g₂ ≫ ε)
    (hm : m ≫ i₂ ≫ jb ≫ en = g) : (m ≫ κ') ≫ ρ = (g ≫ T ≫ g₂) ≫ ε := by
  have h₁ : κ' ≫ i₁ ≫ jq = i₂ := by rw [← hn, reassoc_of% hκ]
  rw [hρ, ← hc, ht, reassoc_of% he, ← hm]
  simp only [Category.assoc, reassoc_of% h₁]

end HodgeAtoms.Stack
