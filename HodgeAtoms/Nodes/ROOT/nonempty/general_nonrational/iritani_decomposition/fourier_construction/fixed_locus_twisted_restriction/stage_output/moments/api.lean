module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.stage_output
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.stage_output
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.moment_word
import TauCeti.Algebra.BigOperators.Finprod
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.stage_support
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.masterJ_isBigJPoint.stage_api.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.euler_normalization.novikov_completion.api

public noncomputable section
open scoped TensorProduct BigOperators
namespace HodgeAtoms
open QRR

/-- The stage sum preserves the shifted moments of the stable scalar tables. -/
theorem bigJFixed_stage_moments {Γ J ν M H : Type} [AddCommMonoid Γ] [LinearOrder J] [Fintype ν]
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
    (hr : ∀ s x k, (LinearMap.mulRight ℂ (laurentToEulerStage ω degx pos n
        (LaurentPolynomial.T k))).rTensor H (restrict (stageBasisCoordinates ω degx pos b n s x)) =
        restrict (stageBasisCoordinates ω degx pos b n
          (s * laurentToEulerStage ω degx pos n (LaurentPolynomial.T k)) x))
    (C : ∀ m : ℕ, Γ → (Fin m → ν) → (Fin m → ℕ) → LaurentPolynomial ℂ)
    (hc : ∀ (m : ℕ) d, (d ≠ 0 ∨ 3 ≤ m+1) → ∀ i k,
      (fun j : ℕ => C (m+1) d i (Fin.snoc (α := fun _ => ℕ) k j) *
        LaurentPolynomial.T (-(j : ℤ)-1)) ∈ bigJFixed_moment_span (LaurentPolynomial ℂ)) :
    (fun j : ℕ => (LinearMap.mulRight ℂ (laurentToEulerStage ω degx pos n
        (LaurentPolynomial.T (-(j : ℤ)-1)))).rTensor H
      (bigJFixed_stageOutput degΓ ω degx pos b deg bd n (t n) restrict C j)) ∈
        bigJFixed_moment_span (EulerStage ω degx pos n ⊗[ℂ] H) := by
  classical
  obtain ⟨S,hS,hzero⟩ := bigJFixed_stage_support degΓ ω degx pos deg hadd t ht h0 n hfin hp
  let stable := {a : Σ m : ℕ, Γ × (Fin m → ℕ) |
    ¬ (a.1 = 0 ∧ a.2.1 = 0) ∧ ¬ (a.1 = 1 ∧ a.2.1 = 0)}
  let E := EulerStage ω degx pos n
  let B := E ⊗[ℂ] H
  let a := laurentToEulerStage ω degx pos n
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
  have hmem (i : ν) : (fun j : ℕ => (∑ᶠ x ∈ stable, term i j x) *
      a (LaurentPolynomial.T (-(j : ℤ)-1))) ∈ bigJFixed_moment_span E := by
    have hword (x : Σ m : ℕ, Γ × (Fin m → ℕ)) (hx : x ∈ W) :
        (fun j : ℕ => term i j x * a (LaurentPolynomial.T (-(j : ℤ)-1))) ∈
          bigJFixed_moment_span E := by
      obtain ⟨m,d,k⟩ := x
      obtain ⟨h₁,h₂⟩ := (Finset.mem_filter.mp hx).2
      have hs : d ≠ 0 ∨ 3 ≤ m+1 := by
        by_cases hd : d = 0
        · right
          have hm : m ≠ 0 := fun h => h₁ ⟨h,hd⟩
          have hn : m ≠ 1 := fun h => h₂ ⟨h,hd⟩
          omega
        exact Or.inl hd
      let v := Fin.snoc (α := fun _ => E ⊗[ℂ] (ν →₀ ℂ))
        (fun j => eulerLoopCoeff ω degx pos (ν →₀ ℂ) n (k j : ℤ) (t n))
        (1 ⊗ₜ[ℂ] Finsupp.single i 1)
      let w : E := ((m.factorial : ℂ)⁻¹ * (-1) ^ (∑ j, k j)) •
        Ideal.Quotient.mk (novikovFiltration ω degx pos n) (eulerPolyMonomial Γ degx 0 d)
      simp only [term, mul_assoc]
      exact bigJFixed_moment_map (LinearMap.mulLeft ℂ w)
        (bigJFixed_moment_word degΓ ω degx pos deg n m d k v C (fun idx => hc m d hs idx k))
    have hu := (bigJFixed_moment_span E).sum_mem hword
    convert hu using 1
    funext j
    rw [he, Finset.sum_mul, Finset.sum_apply]
  let L (i : ν) : E →ₗ[ℂ] B :=
    { toFun := fun s => restrict (stageBasisCoordinates ω degx pos b n
        (eulerStageTwist ω degx pos degΓ (deg i) n s) (bd i))
      map_add' := by
        intros
        simp only [map_add, stageBasisCoordinates_def, add_mul, TensorProduct.add_tmul,
          Finset.sum_add_distrib]
      map_smul' := by
        intros
        simp only [map_smul, stageBasisCoordinates_def, smul_mul_assoc, ← TensorProduct.smul_tmul',
          ← Finset.smul_sum, RingHom.id_apply] }
  have hu := (bigJFixed_moment_span B).sum_mem
    (t := Finset.univ) (fun i _ => bigJFixed_moment_map (L i) (hmem i))
  convert hu using 1
  funext j
  rw [Finset.sum_apply]
  unfold bigJFixed_stageOutput
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [hr, L, LinearMap.coe_mk, AddHom.coe_mk, map_mul, a,
    eulerStageTwist_laurentToEulerStage]
  rfl

end HodgeAtoms
