module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Iso
public import Mathlib.CategoryTheory.Opposites

public section

open CategoryTheory Opposite

namespace HodgeAtoms

universe v w

variable {C : Type v} [Category.{w} C] (D : Cᵒᵖ ⥤ C)

/-- A map `α' : A' ⟶ B'` is dual to `α : B ⟶ A` under the comparisons `dA : A' ⟶ D A` and
`dB : B' ⟶ D B`. -/
def DualRel {A B A' B' : C} (dA : A' ⟶ D.obj (op A)) (dB : B' ⟶ D.obj (op B))
    (α : B ⟶ A) (α' : A' ⟶ B') : Prop := α' ≫ dB = dA ≫ D.map α.op

/-- The equation that says that `α'` is dual to `α`. -/
theorem dualRel_iff {A B A' B' : C} (dA : A' ⟶ D.obj (op A)) (dB : B' ⟶ D.obj (op B))
    (α : B ⟶ A) (α' : A' ⟶ B') : DualRel D dA dB α α' ↔ α' ≫ dB = dA ≫ D.map α.op := by
  exact Iff.rfl

/-- Duals compose. -/
theorem DualRel.comp {D : Cᵒᵖ ⥤ C} {A B E A' B' E' : C} {dA : A' ⟶ D.obj (op A)}
    {dB : B' ⟶ D.obj (op B)} {dE : E' ⟶ D.obj (op E)} {α : B ⟶ A} {α' : A' ⟶ B'}
    {β : E ⟶ B} {β' : B' ⟶ E'} (h₁ : DualRel D dA dB α α') (h₂ : DualRel D dB dE β β') :
    DualRel D dA dE (β ≫ α) (α' ≫ β') := by
  unfold DualRel at *
  rw [Category.assoc, h₂, ← Category.assoc, h₁, Category.assoc, ← D.map_comp]
  rfl

/-- An identity is dual to an identity. -/
theorem DualRel.refl {A A' : C} (dA : A' ⟶ D.obj (op A)) : DualRel D dA dA (𝟙 A) (𝟙 A') := by
  unfold DualRel
  rw [Category.id_comp]
  exact ((congrArg (dA ≫ ·) (D.map_id (op A))).trans (Category.comp_id dA)).symm

/-- The inverse of a dual isomorphism is dual to the inverse. -/
theorem DualRel.symm {D : Cᵒᵖ ⥤ C} {A B A' B' : C} {dA : A' ⟶ D.obj (op A)}
    {dB : B' ⟶ D.obj (op B)} (α : A ≅ B) (α' : A' ≅ B') (h : DualRel D dA dB α.inv α'.hom) :
    DualRel D dB dA α.hom α'.inv := by
  unfold DualRel at *
  rw [Iso.inv_comp_eq, ← Category.assoc, h, Category.assoc, ← D.map_comp]
  have : α.inv.op ≫ α.hom.op = 𝟙 (op A) :=
    congrArg Quiver.Hom.op α.hom_inv_id
  rw [this, D.map_id, Category.comp_id]

/-- Two duals of one isomorphism are equal. -/
theorem DualRel.eq_of_eq {D : Cᵒᵖ ⥤ C} {A B A' B' : C} {dA : A' ⟶ D.obj (op A)}
    {dB : B' ⟶ D.obj (op B)} [Mono dB] {e₁ e₂ : A ≅ B} (h : e₁.hom = e₂.hom) {f₁ f₂ : A' ⟶ B'}
    (h₁ : DualRel D dA dB e₁.inv f₁) (h₂ : DualRel D dA dB e₂.inv f₂) : f₁ = f₂ := by
  obtain rfl : e₁ = e₂ := Iso.ext h
  exact (cancel_mono dB).mp (Eq.trans h₁ (Eq.symm h₂))

end HodgeAtoms
