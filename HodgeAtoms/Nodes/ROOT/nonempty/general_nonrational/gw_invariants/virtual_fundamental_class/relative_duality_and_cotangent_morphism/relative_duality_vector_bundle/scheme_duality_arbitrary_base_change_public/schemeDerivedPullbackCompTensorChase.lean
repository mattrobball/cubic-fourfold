module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Monoidal.Functor

public section

open CategoryTheory MonoidalCategory

namespace HodgeAtoms

universe v₀ v₁ v₂ u₀ u₁ u₂

/-- In a composite of three maps that is an isomorphism, with outer maps isomorphisms, the
middle map is an isomorphism. -/
theorem isIso_middle_of_comp {C : Type u₀} [Category.{v₀} C] {W X Y Z : C}
    (a : W ⟶ X) (b : X ⟶ Y) (c : Y ⟶ Z) [IsIso a] [IsIso c] (h : IsIso (a ≫ b ≫ c)) :
    IsIso b := by
  haveI := h
  haveI : IsIso (b ≫ c) := IsIso.of_isIso_comp_left a _
  exact IsIso.of_isIso_comp_right b c

/-- A functor carries an equality of a threefold and a twofold composite to the same equality
of the images. -/
theorem map_three_eq_two {C : Type u₀} [Category.{v₀} C] {D : Type u₁} [Category.{v₁} D]
    (Q : C ⥤ D) {W X Y Z X' : C} {a : W ⟶ X} {b : X ⟶ Y} {c : Y ⟶ Z} {k : W ⟶ X'} {d : X' ⟶ Z}
    (h : a ≫ b ≫ c = k ≫ d) :
    Q.map a ≫ Q.map b ≫ Q.map c = Q.map k ≫ Q.map d := by
  rw [← Q.map_comp, ← Q.map_comp, h, Q.map_comp]

/-- A transformation from a composite of oplax monoidal functors to an oplax monoidal functor
is compatible with the tensor comparisons at a pair of objects as soon as the three
comparisons are described there by compatible maps to objects on which the last pair of
comparison maps is invertible. -/
theorem oplax_comp_tensor_of_counits
    {C₀ : Type u₀} [Category.{v₀} C₀] [MonoidalCategory C₀]
    {C₁ : Type u₁} [Category.{v₁} C₁] [MonoidalCategory C₁]
    {C₂ : Type u₂} [Category.{v₂} C₂] [MonoidalCategory C₂]
    (Fg : C₀ ⥤ C₁) [Fg.OplaxMonoidal] (Fh : C₁ ⥤ C₂) [Fh.OplaxMonoidal]
    (F : C₀ ⥤ C₂) [F.OplaxMonoidal] (p : Fg ⋙ Fh ⟶ F)
    {A B T₀ : C₀} {t : A ⊗ B ⟶ T₀}
    {A₁ B₁ T₁ X₀ : C₁} {aA : Fg.obj A ⟶ A₁} {aB : Fg.obj B ⟶ B₁} {t₁ : A₁ ⊗ B₁ ⟶ T₁}
    {aT : Fg.obj T₀ ⟶ X₀} {d₁ : X₀ ⟶ T₁}
    {A₂ B₂ T₂ X₁ X₂ : C₂} {bA : Fh.obj A₁ ⟶ A₂} {bB : Fh.obj B₁ ⟶ B₂} {t₂ : A₂ ⊗ B₂ ⟶ T₂}
    {bT : Fh.obj T₁ ⟶ X₁} {d₂ : X₁ ⟶ T₂} {bX : Fh.obj X₀ ⟶ X₂} {d₁' : X₂ ⟶ X₁}
    {A₃ B₃ T₃ X₃ : C₂} {cA : F.obj A ⟶ A₃} {cB : F.obj B ⟶ B₃} {t₃ : A₃ ⊗ B₃ ⟶ T₃}
    {cT : F.obj T₀ ⟶ X₃} {d₃ : X₃ ⟶ T₃}
    {kA : A₂ ⟶ A₃} {kB : B₂ ⟶ B₃} {kT : X₂ ⟶ X₃} {k : T₂ ⟶ T₃}
    (hcA : IsIso cA) (hcB : IsIso cB) (ht₃ : IsIso t₃)
    (h₁ : Functor.OplaxMonoidal.δ Fg A B ≫ (aA ⊗ₘ aB) ≫ t₁ = Fg.map t ≫ aT ≫ d₁)
    (h₂ : Functor.OplaxMonoidal.δ Fh A₁ B₁ ≫ (bA ⊗ₘ bB) ≫ t₂ = Fh.map t₁ ≫ bT ≫ d₂)
    (h₃ : Functor.OplaxMonoidal.δ F A B ≫ (cA ⊗ₘ cB) ≫ t₃ = F.map t ≫ cT ≫ d₃)
    (hA : p.app A ≫ cA = Fh.map aA ≫ bA ≫ kA)
    (hB : p.app B ≫ cB = Fh.map aB ≫ bB ≫ kB)
    (hT : p.app T₀ ≫ cT = Fh.map aT ≫ bX ≫ kT)
    (hk : (kA ⊗ₘ kB) ≫ t₃ = t₂ ≫ k)
    (hb : Fh.map d₁ ≫ bT = bX ≫ d₁')
    (hd : d₁' ≫ d₂ ≫ k = kT ≫ d₃) :
    Fh.map (Functor.OplaxMonoidal.δ Fg A B) ≫
        Functor.OplaxMonoidal.δ Fh (Fg.obj A) (Fg.obj B) ≫ (p.app A ⊗ₘ p.app B) =
      p.app (A ⊗ B) ≫ Functor.OplaxMonoidal.δ F A B := by
  have e₁ : (p.app A ⊗ₘ p.app B) ≫ (cA ⊗ₘ cB) =
      (Fh.map aA ⊗ₘ Fh.map aB) ≫ (bA ⊗ₘ bB) ≫ (kA ⊗ₘ kB) := by
    rw [tensorHom_comp_tensorHom, hA, hB, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom]
  have e₂ := Functor.OplaxMonoidal.δ_natural Fh aA aB
  have h₁' : Fh.map (Functor.OplaxMonoidal.δ Fg A B) ≫ Fh.map (aA ⊗ₘ aB) ≫ Fh.map t₁ =
      Fh.map (Fg.map t) ≫ Fh.map aT ≫ Fh.map d₁ := by
    simp only [← Functor.map_comp, h₁]
  have e₃ : Fh.map (Fg.map t) ≫ p.app T₀ = p.app (A ⊗ B) ≫ F.map t := p.naturality t
  rw [← cancel_mono ((cA ⊗ₘ cB) ≫ t₃)]
  simp only [Category.assoc]
  rw [h₃, reassoc_of% e₁, hk, reassoc_of% e₂, reassoc_of% h₂, reassoc_of% h₁', reassoc_of% hb,
    hd, ← reassoc_of% e₃, reassoc_of% hT]

end HodgeAtoms
