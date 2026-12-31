module

public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.CategoryTheory.Preadditive.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

public section

open CategoryTheory CategoryTheory.Limits

namespace HodgeAtoms

/-- A finite set supporting a coproduct decomposition in a preadditive category
gives a finite resolution of the identity by the corresponding projectors. -/
theorem sum_projectors_eq_id {C : Type*} [Category* C] [Preadditive C]
    {ι : Type*} {X : ι → C} [HasCoproduct X] {Y : C}
    (incl : ∀ i, X i ⟶ Y) (proj : ∀ i, Y ⟶ X i)
    (hi : IsIso (Sigma.desc incl))
    (hsplit : ∀ i, incl i ≫ proj i = 𝟙 (X i))
    (horth : ∀ i j, i ≠ j → incl i ≫ proj j = 0)
    (s : Finset ι) (hs : ∀ i ∉ s, IsZero (X i)) :
    ∑ i ∈ s, proj i ≫ incl i = 𝟙 Y := by
  classical
  apply (cancel_epi (Sigma.desc incl)).mp
  apply Sigma.hom_ext
  intro b
  rw [Sigma.ι_comp_desc_assoc, Sigma.ι_comp_desc_assoc, Category.comp_id]
  by_cases hb : b ∈ s
  · rw [Preadditive.comp_sum, Finset.sum_eq_single_of_mem b hb]
    · rw [← Category.assoc, hsplit, Category.id_comp]
    · intro c _ hcb
      rw [← Category.assoc, horth b c (Ne.symm hcb), zero_comp]
  · exact (hs b hb).eq_of_src _ _

end HodgeAtoms
