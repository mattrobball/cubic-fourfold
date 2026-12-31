module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.stage_output
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.stage_output
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.moment_word
import TauCeti.Algebra.BigOperators.Finprod
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.stage_support
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.masterJ_isBigJPoint.stage_api.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.euler_normalization.novikov_completion.api

public import Mathlib.Order.Filter.Finite
public noncomputable section
open scoped TensorProduct BigOperators
namespace HodgeAtoms
open QRR Filter

/-- A common bound for the last cotangent power exists at each stage
as soon as every stable arity and class has such a bound. -/
theorem bigJFixed_stage_tail {Γ J ν M H : Type} [AddCommMonoid Γ] [LinearOrder J] [Fintype ν]
    [AddCommGroup M] [Module (Polynomial ℂ) M] [AddCommGroup H] [Module ℂ H]
    (degΓ : Γ →+ ℤ) (ω : Γ → ℝ) (degx : J → ℤ) (pos : J → ℕ)
    (b : Module.Basis ν (Polynomial ℂ) M) (deg : ν → ℕ) (bd : ν → M)
    (hadd : ∀ d e, ω (d + e) = ω d + ω e)
    (t : ∀ n, EulerLoopStage ω degx pos (ν →₀ ℂ) n)
    (ht : ∀ n, eulerLoopTransition ω degx pos (ν →₀ ℂ) n (t (n + 1)) = t n)
    (h0 : t 0 = 0) (n : ℕ) (hfin : {d | ω d < ((n + 1 : ℕ) : ℝ)}.Finite)
    (hp : t n ∈ Submodule.span ℂ
      {u | ∃ (k : ℕ) (s : EulerStage ω degx pos n) (v : ν →₀ ℂ),
        u = (HahnSeries.single (k : ℤ) s : LaurentSeries (EulerStage ω degx pos n)) ⊗ₜ[ℂ] v})
    (restrict : EulerStage ω degx pos n ⊗[ℂ] (ν →₀ ℂ) →ₗ[ℂ] EulerStage ω degx pos n ⊗[ℂ] H)
    (C : ∀ m : ℕ, Γ → (Fin m → ν) → (Fin m → ℕ) → LaurentPolynomial ℂ)
    (hc : ∀ (m : ℕ) d, (d ≠ 0 ∨ 3 ≤ m+1) → ∀ᶠ j : ℕ in atTop,
      ∀ i (k : Fin m → ℕ), C (m+1) d i (Fin.snoc (α := fun _ => ℕ) k j) = 0) :
    ∀ᶠ j : ℕ in atTop, bigJFixed_stageOutput degΓ ω degx pos b deg bd n (t n) restrict C j = 0 := by
  classical
  obtain ⟨S,hS,hzero⟩ := bigJFixed_stage_support degΓ ω degx pos deg hadd t ht h0 n hfin hp
  let stable := {a : Σ m : ℕ, Γ × (Fin m → ℕ) |
    ¬ (a.1 = 0 ∧ a.2.1 = 0) ∧ ¬ (a.1 = 1 ∧ a.2.1 = 0)}
  let extC := fun (m : ℕ) (d : Γ) (u : Fin m → ν →₀ ℂ) (k : Fin m → ℕ) =>
    ∑ j : Fin m → ν, (∏ l, u l (j l)) • C m d j k
  let term := fun (i : ν) (k₀ : ℕ)
      (a : Σ m : ℕ, Γ × (Fin m → ℕ)) =>
    (((a.1.factorial : ℂ)⁻¹ * (-1) ^ (∑ j, a.2.2 j)) •
      Ideal.Quotient.mk (novikovFiltration ω degx pos n) (eulerPolyMonomial Γ degx 0 a.2.1)) *
      eulerStageCorrelator ω degx pos degΓ extC Finsupp.basisSingleOne deg n a.2.1
        (Fin.snoc (α := fun _ => EulerStage ω degx pos n ⊗[ℂ] (ν →₀ ℂ))
          (fun j => eulerLoopCoeff ω degx pos (ν →₀ ℂ) n (a.2.2 j : ℤ) (t n))
          (1 ⊗ₜ[ℂ] Finsupp.single i 1))
        (Fin.snoc (α := fun _ => ℕ) a.2.2 k₀)
  let W := hS.toFinset.filter (fun x => x ∈ stable)
  have he (i : ν) (k : ℕ) : (∑ᶠ x ∈ stable, term i k x) = ∑ x ∈ W, term i k x := by
    refine TauCeti.finsum_mem_eq_sum_filter_of_support_subset _ _ ?_
    intro x hx
    exact Finset.mem_coe.mpr (hS.mem_toFinset.mpr (Classical.byContradiction fun hn =>
      hx (hzero x hn extC i k)))
  have vanish : ∀ᶠ j : ℕ in atTop, ∀ x ∈ W, ∀ i, term i j x = 0 := by
    apply W.eventually_all.mpr
    intro x hx
    obtain ⟨m,d,k⟩ := x
    obtain ⟨h₁,h₂⟩ := (Finset.mem_filter.mp hx).2
    have hs : d ≠ 0 ∨ 3 ≤ m+1 := by
      by_cases hd : d = 0
      · right
        have hm : m ≠ 0 := fun h => h₁ ⟨h,hd⟩
        have hn : m ≠ 1 := fun h => h₂ ⟨h,hd⟩
        omega
      exact Or.inl hd
    refine (hc m d hs).mono fun j hj i => ?_
    simp only [term, eulerStageCorrelator_def, extC, hj, smul_zero, Finset.sum_const_zero,
      map_zero, mul_zero]
  refine vanish.mono fun j hj => ?_
  unfold bigJFixed_stageOutput
  refine Finset.sum_eq_zero fun i _ => ?_
  have hz : (∑ᶠ x ∈ stable, term i j x) = 0 :=
    (he i j).trans (Finset.sum_eq_zero fun x hx => hj x hx i)
  change restrict (stageBasisCoordinates ω degx pos b n
    (eulerStageTwist ω degx pos degΓ (deg i) n (∑ᶠ x ∈ stable, term i j x)) (bd i)) = 0
  rw [hz, map_zero]
  simp [stageBasisCoordinates_def]

end HodgeAtoms
