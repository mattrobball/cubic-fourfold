module

public import Mathlib.CategoryTheory.NatIso

public section

open CategoryTheory

namespace HodgeAtoms.Stack

/-- The value of a composite functor, read at an equal object. -/
theorem comp_obj_eq {K E F : Type*} [Category* K] [Category* E] [Category* F] (u : K ⥤ E)
    (π : E ⥤ F) {x : K} {U : E} (h : U = u.obj x) : (u ⋙ π).obj x = π.obj U := by
  subst h
  rfl

/-- The inverse component of a natural isomorphism, read at equal endpoints. -/
theorem natIso_inv_heq {C F : Type*} [Category* C] [Category* F] {S T : C ⥤ F} (a : S ≅ T)
    (x : C) {A B : F} {i : A ≅ B} (hA : A = S.obj x) (hB : B = T.obj x) (h : HEq i (a.app x)) :
    HEq (a.inv.app x) i.inv := by
  subst hA hB
  obtain rfl := eq_of_heq h
  rfl

/-- The component of a natural isomorphism, read at equal endpoints. -/
theorem natIso_hom_heq {C F : Type*} [Category* C] [Category* F] {S T : C ⥤ F} (a : S ≅ T)
    (x : C) {A B : F} {i : A ≅ B} (hA : A = S.obj x) (hB : B = T.obj x) (h : HEq i (a.app x)) :
    HEq (a.hom.app x) i.hom := by
  subst hA hB
  obtain rfl := eq_of_heq h
  rfl

/-- Components of a natural transformation at equal objects agree. -/
theorem natTrans_app_heq {C F : Type*} [Category* C] [Category* F] {S T : C ⥤ F} (η : S ⟶ T)
    {x y : C} (h : x = y) : HEq (η.app x) (η.app y) := by
  subst h
  rfl

end HodgeAtoms.Stack
