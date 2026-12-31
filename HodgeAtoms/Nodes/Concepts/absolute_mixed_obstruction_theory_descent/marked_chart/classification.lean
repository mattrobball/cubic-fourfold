module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.square_cell

public section

open CategoryTheory Opposite AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open Pseudofunctor.CoGrothendieck (map)

universe u

namespace HodgeAtoms.Stack

/-- The cell of a square carries a cone over the image of one corner to a cone over the image of
the other corner, naturally on the total category of the apex. -/
theorem exists_classificationArrow {P Q R D : LocallyDiscrete Scheme.{u}ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    {l : P ⟶ Q} {q : Q ⟶ D} {r : P ⟶ R} {c : R ⟶ D} (α : l ≫ q ≅ r ≫ c)
    {E : Type*} [Category* E] (J : D.CoGrothendieck ⥤ E) (W : Q.CoGrothendieck ⥤ E)
    (eQ : map q ⋙ J ≅ W) {C₀ : E} (b : map c ⋙ J ⟶ (Functor.const _).obj C₀) :
    ∃ ρ : map l ⋙ W ⟶ (Functor.const _).obj C₀, ∀ y,
      ρ.app y = eQ.inv.app ((map l).obj y) ≫ J.map (coGrothendieckCellComponent α y) ≫
        b.app ((map r).obj y) := by
  refine ⟨⟨fun y => eQ.inv.app ((map l).obj y) ≫ J.map (coGrothendieckCellComponent α y) ≫
    b.app ((map r).obj y), fun y y' f => ?_⟩, fun y => rfl⟩
  have h₁ : W.map ((map l).map f) ≫ eQ.inv.app ((map l).obj y') =
      eQ.inv.app ((map l).obj y) ≫ J.map ((map q).map ((map l).map f)) :=
    eQ.inv.naturality ((map l).map f)
  have h₂ := congrArg J.map (coGrothendieckCellComponent_naturality α f)
  rw [J.map_comp, J.map_comp] at h₂
  have h₃ : J.map ((map c).map ((map r).map f)) ≫ b.app ((map r).obj y') =
      b.app ((map r).obj y) := (b.naturality ((map r).map f)).trans (Category.comp_id _)
  refine Eq.trans ?_ (Category.comp_id _).symm
  change W.map ((map l).map f) ≫ eQ.inv.app ((map l).obj y') ≫ _ = _
  rw [reassoc_of% h₁, reassoc_of% h₂, h₃]

end HodgeAtoms.Stack
