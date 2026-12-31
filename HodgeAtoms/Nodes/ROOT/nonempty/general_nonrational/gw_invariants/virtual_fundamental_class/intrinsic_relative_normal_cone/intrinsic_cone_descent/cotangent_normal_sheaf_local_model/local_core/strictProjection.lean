module
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import StacksFrontier.Algebra.Homology.DerivedCategory.HomEqualDegree
import StacksFrontier.Homology.DerivedCategory.HomFromSingleNonzero
public section
namespace HodgeAtoms.Stack.CotangentLocal
open CategoryTheory

/-- A square of smooth projections commutes strictly if it commutes after
derived pullback and the comparison on its nonpositive source is epic. -/
theorem smoothProjection_siteChange {A B : Type*} [Category* A] [Category* B]
    [Abelian A] [Abelian B] [HasDerivedCategory A] [HasDerivedCategory B]
    (P : CochainComplex A ℤ ⥤ CochainComplex B ℤ)
    (L : DerivedCategory A ⥤ DerivedCategory B)
    (τ : DerivedCategory.Q ⋙ L ⟶ P ⋙ DerivedCategory.Q)
    {X G : CochainComplex A ℤ} {X' G' : CochainComplex B ℤ}
    [(P.obj X).IsStrictlyLE 0] [G'.IsStrictlyGE 0] [Epi (τ.app X)]
    (p : X ⟶ G) (p' : X' ⟶ G') (x : P.obj X ⟶ X') (z : P.obj G ⟶ G')
    (h : L.map (DerivedCategory.Q.map p) ≫ τ.app G ≫ DerivedCategory.Q.map z =
      τ.app X ≫ DerivedCategory.Q.map x ≫ DerivedCategory.Q.map p') :
    P.map p ≫ z = x ≫ p' := by
  apply sub_eq_zero.mp
  apply Stacks.DerivedCategory.eq_zero_of_isStrictlyLE_of_isStrictlyGE_of_homologyMap_eq_zero 0
  apply Stacks.DerivedCategory.homologyMap_eq_zero_of_Q_map_eq_zero
  rw [Functor.map_sub, sub_eq_zero, Functor.map_comp, Functor.map_comp]
  apply (cancel_epi (τ.app X)).mp
  have hn := τ.naturality p
  simp only [Functor.comp_map] at hn
  rw [← reassoc_of% hn]
  exact h

end HodgeAtoms.Stack.CotangentLocal
