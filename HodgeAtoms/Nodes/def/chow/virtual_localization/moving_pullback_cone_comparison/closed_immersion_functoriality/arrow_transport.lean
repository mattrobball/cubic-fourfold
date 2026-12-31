module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.EqToHom

public section

open CategoryTheory

namespace HodgeAtoms

/-- An equation between arrows to an object `L R` that depends on a parameter `R` is unchanged when the
source is replaced by an isomorphic object and the parameter by an equal one. -/
theorem comp_inv_comp_of_parameter_eq {C : Type*} [Category C] {S : Type*} (L L' : S → C)
    (π : ∀ R, L R ⟶ L' R) {T A A' : C} (rhs : ∀ R, T ⟶ L' R) {R R' : S} (hp : R' = R)
    (θ : A' ≅ A) (m : A ⟶ L R) (m' : A' ⟶ L R') (j : T ⟶ A)
    (hm : m' = θ.hom ≫ m ≫ eqToHom (congrArg L hp.symm)) (h : j ≫ m ≫ π R = rhs R) :
    (j ≫ θ.inv) ≫ m' ≫ π R' = rhs R' := by
  subst hp
  simp [hm, h]

end HodgeAtoms
