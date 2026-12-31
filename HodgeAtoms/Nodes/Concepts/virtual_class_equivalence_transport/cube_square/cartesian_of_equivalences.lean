module
public import HodgeAtoms.Nodes.Concepts.virtual_class_equivalence_transport.cube_square.cartesian
public import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Categorical.Equivalence
public section

open CategoryTheory Limits
open Stacks.CategoryTheory.Limits.CategoricalPullback (squareComparison)

namespace HodgeAtoms.Stack

/-- A commuting square of categories whose two parallel sides are equivalences is
2-Cartesian. -/
theorem squareComparison_isEquivalence_of_equivalences {W X Z S : Type*} [Category* W]
    [Category* X] [Category* Z] [Category* S] (a : W ⥤ X) (u : W ⥤ Z) (r : X ⥤ S) (b : Z ⥤ S)
    (α : a ⋙ r ≅ u ⋙ b) [a.IsEquivalence] [b.IsEquivalence] :
    (squareComparison a u r b α).IsEquivalence := by
  have h₁ : (CategoricalPullback.π₁ r b).IsEquivalence := CategoricalPullback.isEquivalence_π₁ r b
  have he : squareComparison a u r b α ⋙ CategoricalPullback.π₁ r b = a := rfl
  have h₂ : (squareComparison a u r b α ⋙ CategoricalPullback.π₁ r b).IsEquivalence := by
    rw [he]; infer_instance
  exact Functor.isEquivalence_of_comp_right _ (CategoricalPullback.π₁ r b)

end HodgeAtoms.Stack
