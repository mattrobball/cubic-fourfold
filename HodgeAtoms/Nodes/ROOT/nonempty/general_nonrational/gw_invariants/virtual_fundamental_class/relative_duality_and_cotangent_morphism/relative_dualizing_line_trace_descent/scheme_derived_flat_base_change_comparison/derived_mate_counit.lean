module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Adjunction.Basic

public section

open CategoryTheory

namespace HodgeAtoms

universe v₁ v₂ v₃ v₄ v₅ v₆ v₇ v₈ u₁ u₂ u₃ u₄ u₅ u₆ u₇ u₈

variable {C₁ : Type u₁} [Category.{v₁} C₁] {C₂ : Type u₂} [Category.{v₂} C₂]
  {D₁ : Type u₃} [Category.{v₃} D₁] {D₂ : Type u₄} [Category.{v₄} D₂]
  {C₁' : Type u₅} [Category.{v₅} C₁'] {C₂' : Type u₆} [Category.{v₆} C₂']
  {D₁' : Type u₇} [Category.{v₇} D₁'] {D₂' : Type u₈} [Category.{v₈} D₂']

/-- The transpose of a comparison of derived direct images is computed, after the
comparison with the underived inverse image, by the transpose of the underived comparison. -/
theorem derivedTranspose_counit
    {F₀ : C₁ ⥤ C₂} {G₀ : C₂ ⥤ C₁} (adj₀ : F₀ ⊣ G₀)
    {F₀' : C₁' ⥤ C₂'} {G₀' : C₂' ⥤ C₁'} (adj₀' : F₀' ⊣ G₀')
    {L₁ : C₁ ⥤ D₁} {L₂ : C₂ ⥤ D₂} {L₁' : C₁' ⥤ D₁'} {L₂' : C₂' ⥤ D₂'}
    {LF : D₁ ⥤ D₂} {RG : D₂ ⥤ D₁} (adj : LF ⊣ RG)
    {LF' : D₁' ⥤ D₂'} {RG' : D₂' ⥤ D₁'} (adj' : LF' ⊣ RG')
    (α : ∀ X, LF.obj (L₁.obj X) ⟶ L₂.obj (F₀.obj X))
    (β : ∀ Y, L₁.obj (G₀.obj Y) ⟶ RG.obj (L₂.obj Y))
    (α' : L₁' ⋙ LF' ⟶ F₀' ⋙ L₂')
    (β' : ∀ Y, L₁'.obj (G₀'.obj Y) ⟶ RG'.obj (L₂'.obj Y))
    (hη : ∀ X, adj.unit.app (L₁.obj X) ≫ RG.map (α X) =
      L₁.map (adj₀.unit.app X) ≫ β (F₀.obj X))
    (hε : ∀ Y, LF'.map (β' Y) ≫ adj'.counit.app (L₂'.obj Y) =
      α'.app (G₀'.obj Y) ≫ L₂'.map (adj₀'.counit.app Y))
    {H₁ : C₁ ⥤ C₁'} {H₂ : C₂ ⥤ C₂'} {J₁ : D₁ ⥤ D₁'} {J₂ : D₂ ⥤ D₂'}
    (φ₁ : L₁ ⋙ J₁ ⟶ H₁ ⋙ L₁')
    (φ₂ : ∀ Y, L₂'.obj (H₂.obj Y) ⟶ J₂.obj (L₂.obj Y))
    (b₀ : ∀ Y, H₁.obj (G₀.obj Y) ⟶ G₀'.obj (H₂.obj Y))
    (b : RG ⋙ J₁ ⟶ J₂ ⋙ RG')
    (hb : ∀ Y, J₁.map (β Y) ≫ b.app (L₂.obj Y) =
      φ₁.app (G₀.obj Y) ≫ L₁'.map (b₀ Y) ≫ β' (H₂.obj Y) ≫ RG'.map (φ₂ Y))
    (t : ∀ X, LF'.obj (J₁.obj X) ⟶ J₂.obj (LF.obj X))
    (ht : ∀ X, t X = LF'.map (J₁.map (adj.unit.app X)) ≫ LF'.map (b.app (LF.obj X)) ≫
      adj'.counit.app (J₂.obj (LF.obj X)))
    (t₀ : ∀ X, F₀'.obj (H₁.obj X) ⟶ H₂.obj (F₀.obj X))
    (ht₀ : ∀ X, t₀ X = F₀'.map (H₁.map (adj₀.unit.app X)) ≫ F₀'.map (b₀ (F₀.obj X)) ≫
      adj₀'.counit.app (H₂.obj (F₀.obj X)))
    (X : C₁) :
    t (L₁.obj X) ≫ J₂.map (α X) =
      LF'.map (φ₁.app X) ≫ α'.app (H₁.obj X) ≫ L₂'.map (t₀ X) ≫ φ₂ (F₀.obj X) := by
  have n1 : LF'.map (RG'.map (J₂.map (α X))) ≫ adj'.counit.app (J₂.obj (L₂.obj (F₀.obj X))) =
      adj'.counit.app (J₂.obj (LF.obj (L₁.obj X))) ≫ J₂.map (α X) :=
    adj'.counit.naturality (J₂.map (α X))
  have n2 : J₁.map (RG.map (α X)) ≫ b.app (L₂.obj (F₀.obj X)) =
      b.app (LF.obj (L₁.obj X)) ≫ RG'.map (J₂.map (α X)) := b.naturality (α X)
  have n3 : J₁.map (L₁.map (adj₀.unit.app X)) ≫ φ₁.app (G₀.obj (F₀.obj X)) =
      φ₁.app X ≫ L₁'.map (H₁.map (adj₀.unit.app X)) := φ₁.naturality (adj₀.unit.app X)
  have n4 : LF'.map (RG'.map (φ₂ (F₀.obj X))) ≫ adj'.counit.app (J₂.obj (L₂.obj (F₀.obj X))) =
      adj'.counit.app (L₂'.obj (H₂.obj (F₀.obj X))) ≫ φ₂ (F₀.obj X) :=
    adj'.counit.naturality (φ₂ (F₀.obj X))
  have key : J₁.map (adj.unit.app (L₁.obj X)) ≫ b.app (LF.obj (L₁.obj X)) ≫
        RG'.map (J₂.map (α X)) =
      φ₁.app X ≫ L₁'.map (H₁.map (adj₀.unit.app X) ≫ b₀ (F₀.obj X)) ≫
        β' (H₂.obj (F₀.obj X)) ≫ RG'.map (φ₂ (F₀.obj X)) := by
    rw [← n2, ← J₁.map_comp_assoc, hη, J₁.map_comp_assoc, hb, reassoc_of% n3,
      L₁'.map_comp_assoc]
  have n5 : LF'.map (L₁'.map (H₁.map (adj₀.unit.app X) ≫ b₀ (F₀.obj X))) ≫
        α'.app (G₀'.obj (H₂.obj (F₀.obj X))) =
      α'.app (H₁.obj X) ≫ L₂'.map (F₀'.map (H₁.map (adj₀.unit.app X) ≫ b₀ (F₀.obj X))) :=
    α'.naturality (H₁.map (adj₀.unit.app X) ≫ b₀ (F₀.obj X))
  calc t (L₁.obj X) ≫ J₂.map (α X)
      = LF'.map (J₁.map (adj.unit.app (L₁.obj X)) ≫ b.app (LF.obj (L₁.obj X)) ≫
          RG'.map (J₂.map (α X))) ≫ adj'.counit.app (J₂.obj (L₂.obj (F₀.obj X))) := by
        rw [ht, Category.assoc, Category.assoc, ← n1]
        simp only [Functor.map_comp, Category.assoc]
    _ = LF'.map (φ₁.app X) ≫ LF'.map (L₁'.map (H₁.map (adj₀.unit.app X) ≫ b₀ (F₀.obj X))) ≫
          (LF'.map (β' (H₂.obj (F₀.obj X))) ≫
            adj'.counit.app (L₂'.obj (H₂.obj (F₀.obj X)))) ≫ φ₂ (F₀.obj X) := by
        rw [key]
        simp only [Functor.map_comp, Category.assoc, n4]
    _ = _ := by
        rw [hε, Category.assoc, reassoc_of% n5, ht₀, ← L₂'.map_comp_assoc, ← Category.assoc
          (F₀'.map _), ← F₀'.map_comp]

end HodgeAtoms
