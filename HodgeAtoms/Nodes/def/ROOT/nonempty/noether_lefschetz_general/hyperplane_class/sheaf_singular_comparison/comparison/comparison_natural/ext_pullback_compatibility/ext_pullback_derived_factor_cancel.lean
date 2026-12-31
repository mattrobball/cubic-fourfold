module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Category.Basic
public section

open CategoryTheory

namespace HodgeAtoms.SheafSingular

/-- Cancel an intermediate factor after transporting the prefix and the core. -/
@[blueprint "ext_pullback_derived_factor_cancel"]
theorem ext_pullback_derived_factor_cancel
    {𝒞 : Type*} [Category 𝒞] {A B C₀ D E X : 𝒞}
    (P : A ⟶ B) (I : B ⟶ C₀) (f : C₀ ⟶ D) (fInv : D ⟶ C₀)
    (r : C₀ ⟶ E) (pre : A ⟶ X) (φ : X ⟶ D) (core : X ⟶ E)
    (hPrefix : P ≫ I ≫ f = pre ≫ φ)
    (hCancel : f ≫ fInv = 𝟙 C₀)
    (hCore : φ ≫ fInv ≫ r = core) :
    P ≫ I ≫ r = pre ≫ core := by
  have hCancel' : f ≫ fInv ≫ r = r := by
    calc
      f ≫ fInv ≫ r = (f ≫ fInv) ≫ r := by rw [Category.assoc]
      _ = (𝟙 C₀) ≫ r := by rw [hCancel]
      _ = r := Category.id_comp r
  calc
    P ≫ I ≫ r = P ≫ I ≫ (f ≫ fInv ≫ r) := by
      rw [hCancel']
    _ = (P ≫ I ≫ f) ≫ fInv ≫ r := by simp [Category.assoc]
    _ = (pre ≫ φ) ≫ fInv ≫ r := by rw [hPrefix]
    _ = pre ≫ core := by
      simpa only [Category.assoc] using congrArg (fun x => pre ≫ x) hCore

end HodgeAtoms.SheafSingular
