module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.Double

public section

open CategoryTheory Limits

namespace HodgeAtoms

/-- A two-term cochain complex concentrated in degrees `-1` and `0` has zero terms elsewhere
and its two nonzero terms are the domain and codomain of its differential. -/
theorem twoTermDouble_properties {C : Type*} [Category* C] [HasZeroMorphisms C]
    [HasZeroObject C] {X₀ X₁ : C} (d : X₀ ⟶ X₁) :
    let step : (ComplexShape.up ℤ).Rel (-1) 0 := by decide
    let D := HomologicalComplex.double d step
    (∀ j : ℤ, j ≠ -1 → j ≠ 0 → Limits.IsZero (D.X j)) ∧
      Nonempty (D.X (-1) ≅ X₀) ∧ Nonempty (D.X 0 ≅ X₁) := by
  intro step D
  refine ⟨?_, ⟨?_, ?_⟩⟩
  · intro j hj0 hj1
    exact HomologicalComplex.isZero_double_X d step j hj0 hj1
  · exact ⟨HomologicalComplex.doubleXIso₀ d step⟩
  · exact ⟨HomologicalComplex.doubleXIso₁ d step (by decide)⟩

end HodgeAtoms
