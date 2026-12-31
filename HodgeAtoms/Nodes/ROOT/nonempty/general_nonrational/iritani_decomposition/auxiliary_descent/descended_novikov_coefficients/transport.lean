module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.AlgCat.Basic

public section

open CategoryTheory

namespace HodgeAtoms

/-- An element and its transport to an equal algebra are heterogeneously equal. -/
theorem heq_eqToIso_toAlgEquiv {R : Type} [CommRing R] {A B : AlgCat R} (h : A = B) (a : A) :
    HEq a ((eqToIso h).toAlgEquiv a) := by
  subst h
  rfl

end HodgeAtoms
