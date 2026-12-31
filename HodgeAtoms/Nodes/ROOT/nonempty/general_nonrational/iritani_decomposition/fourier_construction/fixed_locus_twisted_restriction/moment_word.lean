module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.stage_output
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.moment_span
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.euler_normalization.novikov_completion.api

public noncomputable section
open scoped TensorProduct BigOperators
namespace HodgeAtoms
open QRR

/-- A fixed list of input powers and a single numerical class. -/
theorem bigJFixed_moment_word {Γ J ν : Type} [AddCommMonoid Γ] [LinearOrder J] [Fintype ν]
    (degΓ : Γ →+ ℤ) (ω : Γ → ℝ) (degx : J → ℤ) (pos : J → ℕ)
    (deg : ν → ℕ) (n m : ℕ) (d : Γ) (k : Fin m → ℕ)
    (v : Fin (m+1) → EulerStage ω degx pos n ⊗[ℂ] (ν →₀ ℂ))
    (C : ∀ m : ℕ, Γ → (Fin m → ν) → (Fin m → ℕ) → LaurentPolynomial ℂ)
    (hc : ∀ i, (fun j : ℕ => C (m+1) d i (Fin.snoc (α := fun _ => ℕ) k j) *
      LaurentPolynomial.T (-(j : ℤ)-1)) ∈ bigJFixed_moment_span (LaurentPolynomial ℂ)) :
    (fun j : ℕ => eulerStageCorrelator ω degx pos degΓ
        (fun r e (a : Fin r → ν →₀ ℂ) l => ∑ i : Fin r → ν, (∏ u, a u (i u)) • C r e i l)
        Finsupp.basisSingleOne deg n d v (Fin.snoc (α := fun _ => ℕ) k j) *
      laurentToEulerStage ω degx pos n (LaurentPolynomial.T (-(j : ℤ)-1))) ∈
        bigJFixed_moment_span (EulerStage ω degx pos n) := by
  classical
  let E := EulerStage ω degx pos n
  let φ : Module.Basis ν ℂ (ν →₀ ℂ) := Finsupp.basisSingleOne
  let a := laurentToEulerStage ω degx pos n
  let b (i : Fin (m+1) → ν) : E := (List.ofFn fun j : Fin (m+1) =>
    eulerStageTwist ω degx pos degΓ (∑ l : Fin (m+1), if l < j then (deg (i l) : ℤ) else 0) n
      ((φ.baseChange E).repr (v j) (i j))).prod
  let c (i l : Fin (m+1) → ν) : ℂ := ∏ u, φ (i u) (l u)
  have h (i : Fin (m+1) → ν) (_ : i ∈ Finset.univ) :
      (fun j : ℕ => b i * a ((∑ l, c i l • C (m+1) d l (Fin.snoc (α := fun _ => ℕ) k j)) *
        LaurentPolynomial.T (-(j : ℤ)-1))) ∈ bigJFixed_moment_span E := by
    apply bigJFixed_moment_map (LinearMap.mulLeft ℂ (b i))
      (bigJFixed_moment_map a.toLinearMap ?_)
    have hl (l : Fin (m+1) → ν) (_ : l ∈ Finset.univ) :=
      bigJFixed_moment_map (c i l • (LinearMap.id : LaurentPolynomial ℂ →ₗ[ℂ] LaurentPolynomial ℂ)) (hc l)
    have hu := (bigJFixed_moment_span (LaurentPolynomial ℂ)).sum_mem hl
    convert hu using 1
    funext j
    simp only [Finset.sum_apply, Finset.sum_mul, smul_mul_assoc, LinearMap.smul_apply, LinearMap.id_apply]
  have hu := (bigJFixed_moment_span E).sum_mem h
  convert hu using 1
  funext j
  rw [eulerStageCorrelator_def, Finset.sum_mul, Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_assoc, map_mul]

end HodgeAtoms
