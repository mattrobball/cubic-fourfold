module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Bicategory.Grothendieck
public import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete

public section

open CategoryTheory
open scoped Bicategory

namespace HodgeAtoms.Stack

/-- A 2-morphism in a locally discrete bicategory acts on a pseudofunctor by `eqToHom`. -/
theorem grothendieckPrecomp_mapTwo_app_eq_eqToHom {C : Type*} [Category* C]
    (F : LocallyDiscrete C ⥤ᵖ Cat) {a b : LocallyDiscrete C} {f g : a ⟶ b} (t : f ⟶ g)
    (x : F.obj a) :
    (F.map₂ t).toNatTrans.app x = eqToHom (by rw [LocallyDiscrete.eq_of_hom t]) := by
  obtain rfl := LocallyDiscrete.eq_of_hom t
  obtain rfl : t = 𝟙 _ := Subsingleton.elim _ _
  simp

end HodgeAtoms.Stack
