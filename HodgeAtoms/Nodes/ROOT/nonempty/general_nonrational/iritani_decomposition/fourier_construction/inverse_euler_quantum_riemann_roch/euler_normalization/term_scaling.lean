module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.euler_normalization.euler_twist
import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.euler_normalization.euler_twist.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.euler_normalization.novikov_completion.api

public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicTopology TauCeti.AlgebraicGeometry
open scoped TensorProduct BigOperators

namespace HodgeAtoms.QRR

/-- Abstract scaling of an `eulerJTerm`: if the correlator is multiplied by `c * w d` and the
dual class by the Laurent scalar `c'` (tensored with `1`), with `c * c' = 1`, then the term with
the scaled correlator, the scaled dual class and Novikov weight `1` equals the term with the
unscaled correlator, the unscaled dual class and Novikov weight `w`. The input `t` is the same
on both sides. -/
theorem eulerJTerm_scaling {Γ Γ' J : Type} [AddCommMonoid Γ] [AddCommMonoid Γ'] [LinearOrder J]
    (degΓ' : Γ' →+ ℤ) (ω' : Γ' → ℝ) (degx : J → ℤ) (pos : J → ℕ) (emb : Γ →+ Γ')
    {H : Type} [Ring H] [Algebra ℂ H] {I : Type} [Fintype I]
    (φ : Module.Basis I ℂ H) (deg : I → ℕ)
    (corr corr' : ∀ m : ℕ, Γ → (Fin m → H) → (Fin m → ℕ) → LaurentPolynomial ℂ)
    (dual dual' : I → LaurentPolynomial ℂ ⊗[ℂ] H)
    (w : Γ → LaurentPolynomial ℂ) (c c' : LaurentPolynomial ℂ) (hc : c * c' = 1)
    (hcorr : ∀ (m : ℕ) (d : Γ) (a : Fin m → H) (k : Fin m → ℕ),
      corr m d a k = c * w d * corr' m d a k)
    (hdual : ∀ i : I, dual i = (c' ⊗ₜ[ℂ] (1 : H)) * dual' i)
    (n : ℕ) (t : EulerLoopStage ω' degx pos H n)
    (a : Σ m : ℕ, Γ × (Fin m → ℕ) × I × ℕ) :
    eulerJTerm degΓ' ω' degx pos emb corr φ deg dual (fun _ => 1) n t a =
      eulerJTerm degΓ' ω' degx pos emb corr' φ deg dual' w n t a := by
  obtain ⟨m, d, k, i, k₀⟩ := a
  simp only [eulerJTerm_def]
  set tins : Fin (m + 1) → EulerStage ω' degx pos n ⊗[ℂ] H :=
    Fin.snoc (fun j => eulerLoopCoeff ω' degx pos H n (k j : ℤ) t) (1 ⊗ₜ[ℂ] φ i) with htins
  set kins : Fin (m + 1) → ℕ := Fin.snoc k k₀ with hkins
  set mono := Ideal.Quotient.mk (novikovFiltration ω' degx pos n)
    (eulerPolyMonomial Γ' degx 0 (emb d)) with hmono
  set CorrL := eulerStageCorrelator ω' degx pos degΓ' corr φ deg n d tins kins with hCorrL
  set CorrR := eulerStageCorrelator ω' degx pos degΓ' corr' φ deg n d tins kins with hCorrR
  have hStageCorr : CorrL = laurentToEulerStage ω' degx pos n (c * w d) * CorrR := by
    rw [hCorrL, hCorrR]
    simp only [eulerStageCorrelator_def]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun idx _ => ?_
    have hcomm : ∀ x : EulerStage ω' degx pos n,
        Commute (laurentToEulerStage ω' degx pos n c *
          laurentToEulerStage ω' degx pos n (w d)) x := fun x => by
      rw [← map_mul]
      exact commute_laurentToEulerStage ω' degx pos n (c * w d) x
    rw [hcorr]
    simp only [map_mul]
    rw [← mul_assoc, ← (hcomm _).eq, mul_assoc]
  have htwistL : eulerStageTwist ω' degx pos degΓ' (deg i : ℤ) n
        ((((m.factorial : ℂ)⁻¹ * (-1) ^ (∑ j, k j)) •
          (mono * laurentToEulerStage ω' degx pos n 1)) * CorrL) =
      (((m.factorial : ℂ)⁻¹ * (-1) ^ (∑ j, k j)) •
        eulerStageTwist ω' degx pos degΓ' (deg i : ℤ) n mono) *
        (laurentToEulerStage ω' degx pos n (c * w d) *
          eulerStageTwist ω' degx pos degΓ' (deg i : ℤ) n CorrR) := by
    rw [hStageCorr]
    simp only [map_mul, map_smul, map_one, mul_one, eulerStageTwist_laurentToEulerStage]
  have htwistR : eulerStageTwist ω' degx pos degΓ' (deg i : ℤ) n
        ((((m.factorial : ℂ)⁻¹ * (-1) ^ (∑ j, k j)) •
          (mono * laurentToEulerStage ω' degx pos n (w d))) * CorrR) =
      (((m.factorial : ℂ)⁻¹ * (-1) ^ (∑ j, k j)) •
        (eulerStageTwist ω' degx pos degΓ' (deg i : ℤ) n mono *
          laurentToEulerStage ω' degx pos n (w d))) *
        eulerStageTwist ω' degx pos degΓ' (deg i : ℤ) n CorrR := by
    simp only [map_mul, map_smul, eulerStageTwist_laurentToEulerStage]
  rw [htwistL, htwistR, hdual i]
  generalize hD : dual' i = D
  clear hD
  induction D using TensorProduct.inductionOn with
  | tmul u h =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
      simp only [insertLaurentClass_tmul]
      refine congrArg (fun y => HahnSeries.single (-(k₀ : ℤ) - 1) y ⊗ₜ[ℂ] h) ?_
      have hcc : laurentToEulerStage ω' degx pos n c' * laurentToEulerStage ω' degx pos n c = 1 := by
        rw [← map_mul, mul_comm c' c, hc, map_one]
      simp only [map_mul]
      rw [← smul_mul_assoc]
      simp only [mul_assoc]
      rw [(commute_laurentToEulerStage ω' degx pos n c'
          (laurentToEulerStage ω' degx pos n u)).left_comm,
        (commute_laurentToEulerStage ω' degx pos n c'
          (((m.factorial : ℂ)⁻¹ * (-1) ^ (∑ j, k j)) •
            eulerStageTwist ω' degx pos degΓ' (deg i : ℤ) n mono)).left_comm,
        ← mul_assoc (laurentToEulerStage ω' degx pos n c')
          (laurentToEulerStage ω' degx pos n c) _, hcc, one_mul]
  | add x y hx hy =>
      simp only [mul_add, map_add, hx, hy]

end HodgeAtoms.QRR
