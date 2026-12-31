module

public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.star
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.star_family
import all HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.star_family
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.product.api
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.star.api
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.star.sign_in.api

public section

namespace HodgeAtoms

/-- The sign of a term of the star product with the bulk derivative of `τ` is the sign for a family
of the parity of the bulk variable. -/
theorem bulkStarFamilySign_eq_bulkStarCoeff {L J : Type*} [AddCommGroup L] [LinearOrder J]
    (theta : J → ℤ) (a : J) {N : ℕ} (deg : Fin N → ℕ) (ψ φ : L × (J →₀ ℕ))
    (Λ₁ : List (L × (J →₀ ℕ))) (P₁ : Fin N →₀ ℕ) :
    bulkStarFamilySign theta (theta a) deg ψ φ Λ₁ P₁ = bulkStarCoeff theta a deg ψ φ Λ₁ P₁ := by
  rw [bulkStarCoeff_def]
  simp only [bulkStarFamilySign, bulkDerivSign_def]

/-- The sign of a term of the star product depends only on the bulk monomials of the blocks, not on
their Novikov exponents. -/
theorem bulkStarFamilySign_congr {L L' J N : Type} [AddCommGroup L] [AddCommGroup L'] [LinearOrder J]
    [LinearOrder N] (theta : J → ℤ) (t : ℤ) (deg : N → ℕ) {ψ φ : L × (J →₀ ℕ)}
    {ψ' φ' : L' × (J →₀ ℕ)} {Λ₁ : List (L × (J →₀ ℕ))} {Λ₁' : List (L' × (J →₀ ℕ))}
    (hψ : ψ'.2 = ψ.2) (hφ : φ'.2 = φ.2) (hΛ : Λ₁'.map Prod.snd = Λ₁.map Prod.snd) (P₁ : N →₀ ℕ) :
    bulkStarFamilySign theta t deg ψ' φ' Λ₁' P₁ = bulkStarFamilySign theta t deg ψ φ Λ₁ P₁ := by
  have hw : (ψ' :: φ' :: Λ₁').flatMap (fun x => x.2.toMultiset.sort (· ≤ ·)) =
      (ψ :: φ :: Λ₁).flatMap (fun x => x.2.toMultiset.sort (· ≤ ·)) := by
    have h1 : ∀ {M : Type} (Λ : List (M × (J →₀ ℕ))),
        Λ.flatMap (fun x => x.2.toMultiset.sort (· ≤ ·)) =
          (Λ.map Prod.snd).flatMap fun m => m.toMultiset.sort (· ≤ ·) := fun Λ => by
      rw [List.flatMap_map]
    rw [h1, h1, List.map_cons, List.map_cons, List.map_cons, List.map_cons, hψ, hφ, hΛ]
  have hc : ∀ f : (J →₀ ℕ) → ℂ, Λ₁'.map (fun y => f y.2) = Λ₁.map fun y => f y.2 := fun f => by
    have h1 : ∀ {M : Type} (Λ : List (M × (J →₀ ℕ))),
        Λ.map (fun y => f y.2) = (Λ.map Prod.snd).map f := fun Λ => by
      rw [List.map_map]
      rfl
    rw [h1, h1, hΛ]
  simp only [bulkStarFamilySign]
  rw [bulkStarSignIn_def, bulkStarSignIn_def, hw, hψ,
    hc fun m => ((if Odd t ∧ Odd (m.sum fun j n => (n : ℤ) * theta j) then -1 else 1 : ℤ) : ℂ)]

end HodgeAtoms
