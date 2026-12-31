module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.stage_output
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.stage_output
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.stage_support
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.masterJ_isBigJPoint.stage_api.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.euler_normalization.novikov_completion.api

public noncomputable section
open scoped TensorProduct BigOperators
namespace HodgeAtoms
open QRR

/-- A partition of the geometric scalar on stable tuples gives a partition
of the restricted big J coefficient, with the same signs and dual basis. -/
theorem bigJFixed_stage_add {Γ J ν M H : Type} [AddCommMonoid Γ] [LinearOrder J] [Fintype ν]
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
    (corr : ∀ m : ℕ, Γ → (Fin m → ν) → (Fin m → ℕ) → Polynomial ℂ)
    (C : Bool → ∀ m : ℕ, Γ → (Fin m → ν) → (Fin m → ℕ) → LaurentPolynomial ℂ)
    (hc : ∀ (m : ℕ) d, (d ≠ 0 ∨ 3 ≤ m+1) → ∀ i k,
      Polynomial.toLaurent (corr (m+1) d i k) = C false (m+1) d i k + C true (m+1) d i k)
    (k₀ : ℕ) :
    (∑ i, restrict (stageBasisCoordinates ω degx pos b n
      (equivariantBigJStageCoefficient degΓ ω degx pos deg corr n (t n) k₀ i) (bd i))) =
      bigJFixed_stageOutput degΓ ω degx pos b deg bd n (t n) restrict (C false) k₀ +
      bigJFixed_stageOutput degΓ ω degx pos b deg bd n (t n) restrict (C true) k₀ := by
  classical
  obtain ⟨S,hS,hzero⟩ := bigJFixed_stage_support degΓ ω degx pos deg hadd t ht h0 n hfin hp
  let stable := {a : Σ m : ℕ, Γ × (Fin m → ℕ) |
    ¬ (a.1 = 0 ∧ a.2.1 = 0) ∧ ¬ (a.1 = 1 ∧ a.2.1 = 0)}
  unfold bigJFixed_stageOutput
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  let term := fun (c : ∀ m : ℕ, Γ → (Fin m → ν →₀ ℂ) → (Fin m → ℕ) → LaurentPolynomial ℂ)
      (a : Σ m : ℕ, Γ × (Fin m → ℕ)) =>
    (((a.1.factorial : ℂ)⁻¹ * (-1) ^ (∑ j, a.2.2 j)) •
      Ideal.Quotient.mk (novikovFiltration ω degx pos n) (eulerPolyMonomial Γ degx 0 a.2.1)) *
      eulerStageCorrelator ω degx pos degΓ c Finsupp.basisSingleOne deg n a.2.1
        (Fin.snoc (α := fun _ => EulerStage ω degx pos n ⊗[ℂ] (ν →₀ ℂ))
          (fun j => eulerLoopCoeff ω degx pos (ν →₀ ℂ) n (a.2.2 j : ℤ) (t n))
          (1 ⊗ₜ[ℂ] Finsupp.single i 1))
        (Fin.snoc (α := fun _ => ℕ) a.2.2 k₀)
  let extC := fun (r : Bool) (m : ℕ) (d : Γ) (a : Fin m → ν →₀ ℂ) (k : Fin m → ℕ) =>
    ∑ j : Fin m → ν, (∏ l, a l (j l)) • C r m d j k
  have hfinite (r : Bool) : (stable ∩ Function.support (term (extC r))).Finite := by
    refine hS.subset fun a ha => Classical.byContradiction fun h => ha.2 (hzero a h _ i k₀)
  have hsum : (∑ᶠ a ∈ stable, term (basisCorrelatorExtension corr) a) =
      (∑ᶠ a ∈ stable, term (extC false) a) + ∑ᶠ a ∈ stable, term (extC true) a := by
    rw [← finsum_mem_add_distrib' (hfinite false) (hfinite true)]
    refine finsum_mem_congr rfl ?_
    rintro ⟨m,d,k⟩ ⟨h₁,h₂⟩
    have hs : d ≠ 0 ∨ 3 ≤ m+1 := by
      by_cases hd : d = 0
      · right
        have hm : m ≠ 0 := fun h => h₁ ⟨h,hd⟩
        have hn : m ≠ 1 := fun h => h₂ ⟨h,hd⟩
        omega
      exact Or.inl hd
    simp only [term, eulerStageCorrelator_def, basisCorrelatorExtension_def,
      hc m d hs, smul_add, Finset.sum_add_distrib, map_add, mul_add, extC]
  rw [equivariantBigJStageCoefficient_def, hsum, map_add]
  simp only [stageBasisCoordinates_def, add_mul, TensorProduct.add_tmul, Finset.sum_add_distrib,
    map_add]
  rfl

end HodgeAtoms
