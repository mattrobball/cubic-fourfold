module

public import Mathlib.CategoryTheory.Adjunction.Basic

public section

open CategoryTheory

namespace HodgeAtoms

/-- **A right adjoint carries a natural scalar to the matching scalar.** Let `L ⊣ R`, let `s`
give an endomorphism of every object of the source of `L` and `s'` a natural endomorphism of
every object of its target. If `L` sends `s` to `s'`, then `R` sends `s'` to `s`. -/
theorem bigJFixed_adjoint_scalar {C D : Type*} [Category* C] [Category* D]
    {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R)
    (s : ∀ K : C, K ⟶ K) (s' : ∀ A : D, A ⟶ A)
    (hs' : ∀ {A B : D} (f : A ⟶ B), s' A ≫ f = f ≫ s' B)
    (hL : ∀ K : C, L.map (s K) = s' (L.obj K)) (A : D) :
    R.map (s' A) = s (R.obj A) := by
  apply (adj.homEquiv _ _).symm.injective
  rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit, adj.counit_naturality, hL, hs']

end HodgeAtoms
