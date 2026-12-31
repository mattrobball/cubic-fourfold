module

public import Mathlib.CategoryTheory.EqToHom

public section

open CategoryTheory

namespace HodgeAtoms.Stack.SmoothAmbientConeQuotient

/-- Transport a comparison back to the original objects and cancel its final isomorphism. -/
theorem iso_recover_of_transport {D : Type*} [Category* D] {A A' B B' C : D}
    (i : A ≅ B) (j : B ≅ C) (p : A = A') (q : B' = C) (k : A' ≅ B')
    (h : k.hom = eqToHom p.symm ≫ (i ≪≫ j).hom ≫ eqToHom q.symm) :
    eqToIso p ≪≫ k ≪≫ eqToIso q ≪≫ j.symm = i := by
  subst A' B'
  ext
  simp [h]

end HodgeAtoms.Stack.SmoothAmbientConeQuotient
