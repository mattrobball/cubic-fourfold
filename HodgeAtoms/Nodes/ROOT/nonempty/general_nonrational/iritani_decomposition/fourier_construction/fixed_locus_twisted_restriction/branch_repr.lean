module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.restrict_repr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.branch_value
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.branch_value.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.leg_eval
import HodgeAtoms.Nodes.«def».iritani.center_substitution.bridge.word_helpers.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.euler_normalization.novikov_completion.api

public section
namespace HodgeAtoms
open QRR
open scoped TensorProduct

/-- The coordinate of the negative branch value is the sum over ambient words
of their twisted coefficient products times the Laurent contribution of the leg. -/
theorem bigJFixed_branch_repr {Γ J ν M H I : Type} [AddCommMonoid Γ] [LinearOrder J] [Fintype ν]
    [AddCommGroup M] [Module (Polynomial ℂ) M] [Ring H] [Algebra ℂ H]
    (ω : Γ → ℝ) (degx : J → ℤ) (pos : J → ℕ) (degΓ : Γ →+ ℤ)
    (b : Module.Basis ν (Polynomial ℂ) M) (δ : ν → ℕ) (bd : ν → M)
    (n : ℕ) (z : EulerLoopStage ω degx pos (ν →₀ ℂ) n)
    (r : M → Polynomial H)
    (L : EulerStage ω degx pos n ⊗[ℂ] (ν →₀ ℂ) →ₗ[ℂ] EulerStage ω degx pos n ⊗[ℂ] H)
    (hr : ∀ s x, L (stageBasisCoordinates ω degx pos b n s x) =
        ∑ᶠ l : ℤ, (s * laurentToEulerStage ω degx pos n (LaurentPolynomial.T l)) ⊗ₜ[ℂ]
          (Polynomial.toLaurent (r x)).coeff l)
    (φ : Module.Basis I ℂ H) (j : I)
    (D : ∀ m : ℕ, Γ → (Fin (m+1) → ν) → (Fin m → ℕ) → ℤ → LaurentPolynomial ℂ)
    (m : ℕ) (d : Γ) (k : Fin m → ℕ) (t : ℕ) (hd : Even (degΓ d))
    (hD : ∀ idx, D m d idx k t ≠ 0 → Even (∑ i, δ (idx i))) :
    let x := fun (l : ℕ) (i : ν) =>
      ((Finsupp.basisSingleOne : Module.Basis ν ℂ (ν →₀ ℂ)).baseChange
        (EulerStage ω degx pos n)).repr (eulerLoopCoeff ω degx pos (ν →₀ ℂ) n l z) i
    let T := fun q => eulerStageTwist ω degx pos degΓ q n
    (∀ l i q, T q (x l i) = ((-1 : ℂ) ^ (q * (δ i : ℤ))) • x l i) →
    let dual := fun i => TensorProduct.rid ℂ (LaurentPolynomial ℂ)
      ((φ.coord j).lTensor (LaurentPolynomial ℂ) (TauCeti.toLaurentTensor ℂ H (r (bd i))))
    let factors := fun w : Fin m → ν =>
      (List.ofFn fun i => T (∑ a, if a < i then (δ (w a) : ℤ) else 0) (x (k i) (w i))).prod
    let Q := Ideal.Quotient.mk (novikovFiltration ω degx pos n) (eulerPolyMonomial Γ degx 0 d)
    (φ.baseChange (EulerStage ω degx pos n)).repr
      (-bigJFixed_branchValue degΓ ω degx pos b δ bd n z L D ⟨m,d,k⟩ t) j =
      ((-1 : ℂ)^(t + ∑ i, k i)) • (Q * ∑ w : Fin m → ν, factors w *
        laurentToEulerStage ω degx pos n (((-1 : LaurentPolynomial ℂ)^(t+1)) *
          ∑ i, (-1 : LaurentPolynomial ℂ)^(δ i) *
            D m d (Fin.snoc (α := fun _ => ν) w i) k t * dual i)) := by
  intro x T hx dual factors Q
  have hQ (q : ℤ) : T q Q = Q := by
    unfold Q T
    rw [eulerStageTwist_eulerPolyMonomial_zero, (hd.mul_left q).neg_one_zpow, one_smul]
  have parity (w : Fin m → ν) (i : ν)
      (h : D m d (Fin.snoc (α := fun _ => ν) w i) k t ≠ 0) :
      Even ((∑ l, δ (w l)) + δ i) := by
    have he := hD _ h
    simpa only [Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last] using he
  rw [bigJFixed_branchValue_def, map_neg, Finsupp.neg_apply, map_sum, Finsupp.finsetSum_apply]
  simp only [bigJFixed_restrict_repr ω degx pos b n r L hr φ]
  exact bigJFixed_leg_eval (laurentToEulerStage ω degx pos n) T
    (fun q => eulerStageTwist_laurentToEulerStage ω degx pos degΓ q n) Q hQ
    (fun w : Fin m → ν => ∑ i, δ (w i)) δ factors
    (fun w => bigJFixed_word_twist T (fun i => δ (w i)) (fun i => x (k i) (w i))
      (fun i => hx (k i) (w i)) (fun i => ∑ a, if a < i then (δ (w a) : ℤ) else 0))
    (fun w i => D m d (Fin.snoc (α := fun _ => ν) w i) k t) parity dual t (∑ i, k i)

end HodgeAtoms
