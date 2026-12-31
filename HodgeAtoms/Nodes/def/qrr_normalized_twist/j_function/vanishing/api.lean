module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_normalized_twist.j_function
import all HodgeAtoms.Nodes.«def».qrr_normalized_twist.stage_correlator
import all HodgeAtoms.Nodes.«def».qrr_normalized_twist.j_function

public noncomputable section

open scoped TensorProduct DirectSum

namespace HodgeAtoms.QRR

variable {Γ J : Type} [AddCommMonoid Γ] [LinearOrder J] (degΓ : Γ →+ ℤ)
  (ω : Γ → ℝ) (degx : J → ℤ) (pos : J → ℕ) {I : Type} [Fintype I]

/-- A stage correlator is zero when, for every choice of basis vectors, the product of the
coordinates of the insertions with their signs is zero or the correlator is zero. -/
theorem stageCorrelator_eq_zero {H : Type} [AddCommGroup H] [Module ℂ H]
    (corr : ∀ m : ℕ, Γ → (Fin m → H) → (Fin m → ℕ) → Polynomial ℂ)
    (φ : Module.Basis I ℂ H) (deg : I → ℕ) (n : ℕ) {m : ℕ} (d : Γ)
    (t : Fin m → Stage ω degx pos n ⊗[ℂ] H) (k : Fin m → ℕ)
    (h : ∀ i : Fin m → I, (List.ofFn fun j : Fin m =>
        stageTwist degΓ ω degx pos (∑ l : Fin m, if l < j then (deg (i l) : ℤ) else 0) n
          ((φ.baseChange (Stage ω degx pos n)).repr (t j) (i j))).prod = 0 ∨
      corr m d (fun j => φ (i j)) k = 0) :
    stageCorrelator degΓ ω degx pos corr φ deg n d t k = 0 := by
  refine Finset.sum_eq_zero fun i _ => ?_
  rcases h i with h | h
  · rw [h, zero_mul]
  · rw [h, map_zero, mul_zero]

variable {H : Type} [Ring H] [Algebra ℂ H]

/-- A term of the twisted J-function is zero when the class of `Q^d` in the stage is zero or the
stage correlator is zero. -/
theorem jTerm_eq_zero (corr : ∀ m : ℕ, Γ → (Fin m → H) → (Fin m → ℕ) → Polynomial ℂ)
    (φ : Module.Basis I ℂ H) (deg : I → ℕ) (φdual : I → H) (N : ℕ) (c : ℕ → H)
    (n : ℕ) (t : LoopStage ω degx pos H n) (m : ℕ) (d : Γ) (k : Fin m → ℕ) (i : I) (k₀ : ℕ)
    (h : Ideal.Quotient.mk (filtration ω degx pos n) (polyMonomial Γ degx 0 d) = 0 ∨
      stageCorrelator degΓ ω degx pos corr φ deg n d
        (Fin.snoc (α := fun _ => Stage ω degx pos n ⊗[ℂ] H)
          (fun j => loopCoeff ω degx pos n (k j : ℤ) t) (1 ⊗ₜ[ℂ] φ i))
        (Fin.snoc (α := fun _ => ℕ) k k₀) = 0) :
    jTerm degΓ ω degx pos corr φ deg φdual N c n t ⟨m, d, k, i, k₀⟩ = 0 := by
  have hg : (((m.factorial : ℂ)⁻¹ * (-1) ^ (∑ j, k j)) •
      Ideal.Quotient.mk (filtration ω degx pos n) (polyMonomial Γ degx 0 d)) *
      stageCorrelator degΓ ω degx pos corr φ deg n d
        (Fin.snoc (α := fun _ => Stage ω degx pos n ⊗[ℂ] H)
          (fun j => loopCoeff ω degx pos n (k j : ℤ) t) (1 ⊗ₜ[ℂ] φ i))
        (Fin.snoc (α := fun _ => ℕ) k k₀) = 0 := by
    rcases h with h | h
    · rw [h, smul_zero, zero_mul]
    · rw [h, mul_zero]
  refine Finset.sum_eq_zero fun j _ => ?_
  refine (congrArg (fun g => (HahnSeries.single (-(k₀ : ℤ) - 1) (stageLambda ω degx pos n j *
    stageTwist degΓ ω degx pos (deg i : ℤ) n g) :
      LaurentSeries (Stage ω degx pos n)) ⊗ₜ[ℂ] (c j * φdual i)) hg).trans ?_
  rw [map_zero, mul_zero, map_zero, TensorProduct.zero_tmul]

end HodgeAtoms.QRR
