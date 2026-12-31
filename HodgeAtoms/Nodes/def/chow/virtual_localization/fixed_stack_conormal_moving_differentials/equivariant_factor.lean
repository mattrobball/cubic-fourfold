module

public import Mathlib.CategoryTheory.Functor.Basic

public section

open CategoryTheory

namespace HodgeAtoms

/-- Naturality for a composite and its first factor implies naturality for
the second factor when the first factor maps to an epimorphism. -/
theorem naturality_of_epi_factor {A B : Type*} [Category* A] [Category* B]
    (P Q : A ⥤ B) {C N M : A} (a : P.obj C ⟶ Q.obj C)
    (b : P.obj N ⟶ Q.obj N) (c : P.obj M ⟶ Q.obj M)
    (e : C ⟶ N) (j : N ⟶ M) (d : C ⟶ M) [Epi (P.map e)]
    (hfac : e ≫ j = d) (he : P.map e ≫ b = a ≫ Q.map e)
    (hd : P.map d ≫ c = a ≫ Q.map d) :
    P.map j ≫ c = b ≫ Q.map j := by
  rw [← cancel_epi (P.map e), ← Functor.map_comp_assoc, hfac,
    ← Category.assoc, he, Category.assoc, ← Functor.map_comp, hfac, hd]

end HodgeAtoms
