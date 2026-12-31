module
public import Mathlib.CategoryTheory.EqToHom
public import Mathlib.CategoryTheory.NatIso

public section
open CategoryTheory

namespace HodgeAtoms.Stack.CotangentLocal

theorem chartForwardZeroComponent {C D : Type*} [Category* C] [Category* D]
    (R : C ⥤ D) {I : Type*} (x y : I → C) (a b : I → D) (d : ∀ i, a i ≅ b i)
    (h : ∀ i, R.obj (x i) = b i) (β : ∀ i, x i ≅ y i) :
    ∃ c : ∀ i, a i ≅ R.obj (y i), ∀ i, HEq (d i).hom ((c i).hom ≫ R.map (β i).inv) := by
  have step {x y : C} {a b : D} (d : a ≅ b) (h : R.obj x = b) (β : x ≅ y) :
      HEq d.hom ((d ≪≫ (eqToIso h).symm ≪≫ R.mapIso β).hom ≫ R.map β.inv) := by
    subst b
    simp
  exact ⟨fun i => d i ≪≫ (eqToIso (h i)).symm ≪≫ R.mapIso (β i),
    fun i => step (d i) (h i) (β i)⟩

end HodgeAtoms.Stack.CotangentLocal
