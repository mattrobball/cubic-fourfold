module

public import Mathlib.CategoryTheory.Iso

public section
open CategoryTheory
namespace HodgeAtoms.Stack

/-- Cancellation of the intermediate isomorphisms in three adjacent
pullback squares, with the associativity comparison on the middle edge. -/
theorem bigJFixed_restriction_pasting {V : Type*} [Category* V]
    {A B C D E A' B' C' C'' D' : V}
    (p : A ≅ A') (e : B ≅ B') (q : C ≅ C') (j : C' ≅ C'') (d : D ≅ D')
    (n : A ⟶ B) (a : B ⟶ C) (x : C ⟶ D) (η : D ⟶ E)
    (s : A' ⟶ B') (t : B' ⟶ C'') (u : C' ⟶ D')
    (hr : n ≫ e.hom = p.hom ≫ s) (ha : a ≫ q.hom ≫ j.hom = e.hom ≫ t)
    (hl : x ≫ d.hom = q.hom ≫ u) :
    p.inv ≫ n ≫ a ≫ x ≫ η = (s ≫ t) ≫ (j.inv ≫ u) ≫ d.inv ≫ η := by
  apply (cancel_epi p.hom).mp
  simp only [Category.assoc,Iso.hom_inv_id_assoc]
  rw [← reassoc_of% hr,← reassoc_of% ha,Iso.hom_inv_id_assoc,← reassoc_of% hl,
    Iso.hom_inv_id_assoc]

end HodgeAtoms.Stack
