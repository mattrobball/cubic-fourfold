module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.square_cell
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.lift_with_cells
import StacksFrontier.AlgebraicGeometry.Spaces.Groupoids.QuotientStackSquares.FunctorialityComparisonFullness

public section

open CategoryTheory Opposite AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open Pseudofunctor.CoGrothendieck (map)

universe u

namespace HodgeAtoms.Stack

/-- A functor carries an equation between a composite of five arrows and an arrow to the equation
between the composites of the images, followed by any arrow. -/
private theorem map_comp_five {A E : Type*} [Category* A] [Category* E] (F : A ⥤ E)
    {a₀ a₁ a₂ a₃ a₄ a₅ : A} (f₁ : a₀ ⟶ a₁) (f₂ : a₁ ⟶ a₂) (f₃ : a₂ ⟶ a₃) (f₄ : a₃ ⟶ a₄)
    (f₅ : a₄ ⟶ a₅) (r : a₀ ⟶ a₅) (h : f₁ ≫ f₂ ≫ f₃ ≫ f₄ ≫ f₅ = r) {c : E} (g : F.obj a₅ ⟶ c) :
    F.map f₁ ≫ F.map f₂ ≫ F.map f₃ ≫ F.map f₄ ≫ F.map f₅ ≫ g = F.map r ≫ g := by
  simp only [← h, Functor.map_comp, Category.assoc]

/-- The component equation of the corner of two pullback squares, read in a category to which the
total category of the common target maps. A cone over the image of one corner absorbs the cell of
the first fibre product. -/
theorem coGrothendieckCellComponent_corner {P Z U B Q X S D : LocallyDiscrete Scheme.{u}ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    {v : P ⟶ Z} {w : P ⟶ U} {z : Z ⟶ B} {π : U ⟶ B} {s : U ⟶ S} {c : B ⟶ D} {t : S ⟶ D}
    {f : Z ⟶ Q} {q : Q ⟶ D} {i : X ⟶ Q} {l : X ⟶ S} {p : P ⟶ X}
    (η : s ≫ t ≅ π ≫ c) (β : i ≫ q ≅ l ≫ t) (δ : v ≫ z ≅ w ≫ π) (α : f ≫ q ≅ z ≫ c)
    (γ : v ≫ f ≅ p ≫ i) (e : p ≫ l ≅ w ≫ s)
    (h : ∀ V x, (q.app V).toFunctor.map (cellAt γ.hom V x) ≫
        cellAt β.hom V ((p.app V).toFunctor.obj x) ≫
        (t.app V).toFunctor.map (cellAt e.hom V x) ≫
        cellAt η.hom V ((w.app V).toFunctor.obj x) ≫
        (c.app V).toFunctor.map (cellAt δ.inv V x) =
      cellAt α.hom V ((v.app V).toFunctor.obj x))
    {E : Type*} [Category* E] (J : D.CoGrothendieck ⥤ E) {C₀ : E}
    (b : map c ⋙ J ⟶ (Functor.const _).obj C₀) (T : S.CoGrothendieck ⥤ E)
    (et : map t ⋙ J ≅ T) (x : P.CoGrothendieck) :
    J.map ((map q).map (coGrothendieckCellComponent γ x)) ≫
        J.map (coGrothendieckCellComponent β ((map p).obj x)) ≫ et.hom.app ((map l).obj ((map p).obj x)) ≫
        T.map (coGrothendieckCellComponent e x) ≫ et.inv.app ((map s).obj ((map w).obj x)) ≫
        J.map (coGrothendieckCellComponent η ((map w).obj x)) ≫ b.app ((map π).obj ((map w).obj x)) =
      J.map (coGrothendieckCellComponent α ((map v).obj x)) ≫ b.app ((map z).obj ((map v).obj x)) := by
  have hb := b.naturality ((Pseudofunctor.CoGrothendieck.ι B x.base).map
    (cellAt δ.inv ⟨op x.base⟩ x.fiber))
  have hb' : J.map ((map c).map ((Pseudofunctor.CoGrothendieck.ι B x.base).map
      (cellAt δ.inv ⟨op x.base⟩ x.fiber))) ≫ b.app ((map z).obj ((map v).obj x)) =
      b.app ((map π).obj ((map w).obj x)) := hb.trans (Category.comp_id _)
  have he : et.hom.app ((map l).obj ((map p).obj x)) ≫ T.map (coGrothendieckCellComponent e x) ≫
      et.inv.app ((map s).obj ((map w).obj x)) = J.map ((map t).map (coGrothendieckCellComponent e x)) :=
    NatIso.naturality_2 et (coGrothendieckCellComponent e x)
  rw [← hb', reassoc_of% he]
  let F := Pseudofunctor.CoGrothendieck.ι D x.base ⋙ J
  have hγ : J.map ((map q).map (coGrothendieckCellComponent γ x)) =
      F.map ((q.app ⟨op x.base⟩).toFunctor.map (cellAt γ.hom ⟨op x.base⟩ x.fiber)) :=
    (congrArg (fun m => J.map ((map q).map m)) (coGrothendieckCellComponent_eq γ x)).trans
      (congrArg J.map (Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.map_ι q x.base _))
  have ht : J.map ((map t).map (coGrothendieckCellComponent e x)) =
      F.map ((t.app ⟨op x.base⟩).toFunctor.map (cellAt e.hom ⟨op x.base⟩ x.fiber)) :=
    (congrArg (fun m => J.map ((map t).map m)) (coGrothendieckCellComponent_eq e x)).trans
      (congrArg J.map (Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.map_ι t x.base _))
  have hδ : J.map ((map c).map ((Pseudofunctor.CoGrothendieck.ι B x.base).map
      (cellAt δ.inv ⟨op x.base⟩ x.fiber))) =
      F.map ((c.app ⟨op x.base⟩).toFunctor.map (cellAt δ.inv ⟨op x.base⟩ x.fiber)) :=
    congrArg J.map (Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.map_ι c x.base _)
  have hs := map_comp_five F _ _ _ _ _ _
    (h ⟨op x.base⟩ x.fiber) (b.app ((map z).obj ((map v).obj x)))
  rw [hγ, ht, hδ, coGrothendieckCellComponent_eq β, coGrothendieckCellComponent_eq η, coGrothendieckCellComponent_eq α]
  exact hs

end HodgeAtoms.Stack
