module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Adjunction.Basic

public section

namespace HodgeAtoms.Stack

open CategoryTheory

/-- A commutative square over the left adjoint induces a commutative square
after taking mates and applying natural comparisons on both sides. -/
theorem transportedMateSquare
    {C D E : Type*} [Category* C] [Category* D] [Category* E]
    {F : C ⥤ D} {R : D ⥤ C} (adj : F ⊣ R)
    {P : C ⥤ E} (G : C ⥤ E) {Q : D ⥤ E}
    (δ : P ⟶ G) (η : R ⋙ G ⟶ Q)
    {A A' : C} {B B' : D} (a : A ⟶ A') (b : B ⟶ B')
    (m : F.obj A ⟶ B) (m' : F.obj A' ⟶ B') (h : F.map a ≫ m' = m ≫ b) :
    δ.app A ≫ G.map (adj.homEquiv _ _ m) ≫ η.app B ≫ Q.map b =
      (P.map a ≫ δ.app A') ≫ G.map (adj.homEquiv _ _ m') ≫ η.app B' := by
  have mate : a ≫ adj.homEquiv _ _ m' = adj.homEquiv _ _ m ≫ R.map b := by
    rw [← adj.homEquiv_naturality_left, ← adj.homEquiv_naturality_right, h]
  rw [δ.naturality, Category.assoc, ← η.naturality, Functor.comp_map,
    ← Functor.map_comp_assoc, ← Functor.map_comp_assoc, mate]

end HodgeAtoms.Stack
