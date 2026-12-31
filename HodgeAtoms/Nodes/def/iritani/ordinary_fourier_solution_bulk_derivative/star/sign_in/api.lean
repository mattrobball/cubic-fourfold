module

public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.star
import all HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.star

public section

open scoped Classical

namespace HodgeAtoms

/-- The sign of the inner blocks of the star product, written out: the sorting sign of the bulk
monomials of all blocks. -/
theorem bulkStarSignIn_def {L J : Type*} [AddCommGroup L] [LinearOrder J]
    (theta : J → ℤ) (ψ φ : L × (J →₀ ℕ)) (Λ₁ : List (L × (J →₀ ℕ))) :
    bulkStarSignIn theta ψ φ Λ₁ =
      ((bulkKoszulSign theta (((ψ :: φ :: Λ₁).flatMap fun x =>
        x.2.toMultiset.sort (· ≤ ·)).get) : ℤ) : ℂ) := by rfl

end HodgeAtoms
