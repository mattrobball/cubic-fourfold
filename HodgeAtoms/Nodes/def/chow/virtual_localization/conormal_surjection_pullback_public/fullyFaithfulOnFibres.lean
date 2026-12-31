module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Bicategory.Functor.StrictPseudofunctor
public import Mathlib.CategoryTheory.Bicategory.Strict.Basic

public section

open CategoryTheory Bicategory

namespace HodgeAtoms.Stack

universe w₁ w₂ v₁ v₂ u₁ u₂ u₃ v₃

/-- A 1-morphism `w : a ⟶ c` in a bicategory is fully faithful on every fibre when for each
object `x` the map on 2-cells `η ↦ η ▷ w`, from `(x ⟶ a)` 2-cells to `(x ⟶ c)` 2-cells, is
bijective. -/
def IsFibrewiseFullyFaithful {B : Type u₁} [Bicategory.{w₁, v₁} B] {a c : B} (w : a ⟶ c) :
    Prop :=
  ∀ (x : B) (f g : x ⟶ a), Function.Bijective (fun (η : f ⟶ g) => η ▷ w)

section

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {a c : B} {w : a ⟶ c}

theorem ext_of_whiskerRight_eq (hw : IsFibrewiseFullyFaithful w) {x : B} {f g : x ⟶ a}
    {θ θ' : f ⟶ g} (h : θ ▷ w = θ' ▷ w) : θ = θ' :=
  (hw x f g).1 h

theorem exists_of_whiskerRight_eq (hw : IsFibrewiseFullyFaithful w) {x : B} {f g : x ⟶ a}
    (η : f ≫ w ⟶ g ≫ w) : ∃ θ : f ⟶ g, θ ▷ w = η :=
  (hw x f g).2 η

theorem existsUnique_of_whiskerRight_eq (hw : IsFibrewiseFullyFaithful w) {x : B} {f g : x ⟶ a}
    (η : f ≫ w ⟶ g ≫ w) : ∃! θ : f ⟶ g, θ ▷ w = η := by
  obtain ⟨θ, hθ⟩ := exists_of_whiskerRight_eq hw η
  exact ⟨θ, hθ, fun θ' hθ' => ext_of_whiskerRight_eq hw (hθ'.trans hθ.symm)⟩

theorem iso_of_whiskerRight_iso (hw : IsFibrewiseFullyFaithful w) {x : B} {f g : x ⟶ a}
    (η : f ≫ w ≅ g ≫ w) : ∃! e : f ≅ g, e.hom ▷ w = η.hom := by
  obtain ⟨θ, hθ⟩ := exists_of_whiskerRight_eq hw η.hom
  obtain ⟨θ', hθ'⟩ := exists_of_whiskerRight_eq hw η.inv
  have hcomp : (θ ≫ θ') ▷ w = 𝟙 f ▷ w := by
    rw [Bicategory.comp_whiskerRight]
    calc θ ▷ w ≫ θ' ▷ w = η.hom ≫ η.inv := by rw [hθ, hθ']
      _ = 𝟙 (f ≫ w) := η.hom_inv_id
      _ = 𝟙 f ▷ w := by rw [Bicategory.id_whiskerRight]
  have hcomp' : (θ' ≫ θ) ▷ w = 𝟙 g ▷ w := by
    rw [Bicategory.comp_whiskerRight]
    calc θ' ▷ w ≫ θ ▷ w = η.inv ≫ η.hom := by rw [hθ', hθ]
      _ = 𝟙 (g ≫ w) := η.inv_hom_id
      _ = 𝟙 g ▷ w := by rw [Bicategory.id_whiskerRight]
  have h1 : θ ≫ θ' = 𝟙 f := ext_of_whiskerRight_eq hw hcomp
  have h2 : θ' ≫ θ = 𝟙 g := ext_of_whiskerRight_eq hw hcomp'
  refine ⟨{ hom := θ
            inv := θ'
            hom_inv_id := h1
            inv_hom_id := h2 }, hθ, fun e he => ?_⟩
  exact Iso.ext (ext_of_whiskerRight_eq hw (he.trans hθ.symm))

theorem isIso_of_whiskerRight_isIso (hw : IsFibrewiseFullyFaithful w) {x : B} {f g : x ⟶ a}
    (θ : f ⟶ g) (hθ : IsIso (θ ▷ w)) : IsIso θ := by
  letI : IsIso (θ ▷ w) := hθ
  let η : f ≫ w ≅ g ≫ w := asIso (θ ▷ w)
  obtain ⟨e, he, -⟩ := iso_of_whiskerRight_iso hw η
  have heq : e.hom = θ := ext_of_whiskerRight_eq hw (he.trans (by simp [η]))
  rw [← heq]
  exact e.isIso_hom

end

end HodgeAtoms.Stack
