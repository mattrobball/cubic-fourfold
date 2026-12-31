module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

public section
open CategoryTheory CategoryTheory.Bicategory
open scoped Bicategory
namespace HodgeAtoms

theorem nodalSquarePastingChange {B : Type*} [Bicategory B] {C T X S Y U : B}
    {q : C ⟶ T} {x : C ⟶ Y} {t : T ⟶ U} {f : X ⟶ S}
    {k k' : Y ⟶ X} {g g' : U ⟶ S} {p : Y ⟶ U}
    (a : k ≫ f ⟶ p ≫ g) (a' : k' ≫ f ⟶ p ≫ g') (b : x ≫ p ⟶ q ≫ t)
    (κ : k ⟶ k') (γ : g ⟶ g') (h : κ ▷ f ≫ a' = a ≫ p ◁ γ) :
    (x ◁ κ) ▷ f ≫ rightAdjointSquare.hcomp a' b =
      rightAdjointSquare.hcomp a b ≫ q ◁ t ◁ γ := by
  unfold rightAdjointSquare.hcomp
  rw [associator_naturality_middle_assoc, ← whiskerLeft_comp_assoc, h,
    whiskerLeft_comp, Category.assoc, associator_inv_naturality_right_assoc,
    whisker_exchange_assoc, associator_naturality_right]
  simp only [Category.assoc]

end HodgeAtoms
