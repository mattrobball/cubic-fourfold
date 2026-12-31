module

public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.star_family
import all HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.star_family

public section

open scoped Classical

namespace HodgeAtoms

/-- The sign of a term of the star product `ζ ⋆_τ v`, written out. -/
theorem bulkStarFamilySign_def {L J N : Type*} [AddCommGroup L] [LinearOrder J] [LinearOrder N]
    (theta : J → ℤ) (t : ℤ) (deg : N → ℕ) (ψ φ : L × (J →₀ ℕ))
    (Λ₁ : List (L × (J →₀ ℕ))) (P₁ : N →₀ ℕ) :
    bulkStarFamilySign theta t deg ψ φ Λ₁ P₁ =
      let c (m : J →₀ ℕ) : ℤ := if Odd t ∧ Odd (m.sum fun j n => (n : ℤ) * theta j) then -1 else 1
      bulkStarSignIn theta ψ φ Λ₁ * (((c ψ.2 : ℤ) : ℂ) * ((Λ₁.map fun y => ((c y.2 : ℤ) : ℂ)).prod)) *
        (-1 : ℂ) ^ (if Odd t then
          bulkOddExp (fun k => if decide (deg k % 2 = 1) then (1 : ℤ) else 0) P₁ else 0) := by
  rfl

end HodgeAtoms
