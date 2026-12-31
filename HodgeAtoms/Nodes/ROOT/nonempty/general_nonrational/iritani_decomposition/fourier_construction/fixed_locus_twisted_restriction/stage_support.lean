module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.equivariant_big_j_stage
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.euler_normalization.arity_cutoff
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.euler_normalization.novikov_completion.api

public noncomputable section
open scoped TensorProduct BigOperators
namespace HodgeAtoms
open QRR

/-- The same finite set of input words works for every last descendant and
every Laurent table, including the two fixed-locus subseries separately. -/
theorem bigJFixed_stage_support {Γ J ν : Type} [AddCommMonoid Γ] [LinearOrder J] [Fintype ν]
    (degΓ : Γ →+ ℤ) (ω : Γ → ℝ) (degx : J → ℤ) (pos : J → ℕ) (deg : ν → ℕ)
    (hadd : ∀ d e, ω (d + e) = ω d + ω e)
    (t : ∀ n, EulerLoopStage ω degx pos (ν →₀ ℂ) n)
    (ht : ∀ n, eulerLoopTransition ω degx pos (ν →₀ ℂ) n (t (n + 1)) = t n)
    (h0 : t 0 = 0) (n : ℕ) (hfin : {d | ω d < ((n + 1 : ℕ) : ℝ)}.Finite)
    (hp : t n ∈ Submodule.span ℂ
      {u | ∃ (k : ℕ) (s : EulerStage ω degx pos n) (v : ν →₀ ℂ),
        u = (HahnSeries.single (k : ℤ) s : LaurentSeries (EulerStage ω degx pos n)) ⊗ₜ[ℂ] v}) :
    ∃ S : Set (Σ m : ℕ, Γ × (Fin m → ℕ)), S.Finite ∧
      ∀ (a : Σ m : ℕ, Γ × (Fin m → ℕ)), a ∉ S →
      ∀ (corr : ∀ m : ℕ, Γ → (Fin m → ν →₀ ℂ) → (Fin m → ℕ) → LaurentPolynomial ℂ)
        (i : ν) (k₀ : ℕ),
        (((a.1.factorial : ℂ)⁻¹ * (-1) ^ (∑ j, a.2.2 j)) •
          Ideal.Quotient.mk (novikovFiltration ω degx pos n) (eulerPolyMonomial Γ degx 0 a.2.1)) *
          eulerStageCorrelator ω degx pos degΓ corr Finsupp.basisSingleOne deg n a.2.1
            (Fin.snoc (α := fun _ => EulerStage ω degx pos n ⊗[ℂ] (ν →₀ ℂ))
              (fun j => eulerLoopCoeff ω degx pos (ν →₀ ℂ) n (a.2.2 j : ℤ) (t n))
              (1 ⊗ₜ[ℂ] Finsupp.single i 1))
            (Fin.snoc (α := fun _ => ℕ) a.2.2 k₀) = 0 := by
  classical
  have hb : ∃ B : ℕ, ∀ l : ℕ, B < l →
      eulerLoopCoeff ω degx pos (ν →₀ ℂ) n (l : ℤ) (t n) = 0 := by
    generalize t n = u at hp ⊢
    induction hp using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨k,s,v,rfl⟩ := hu
      refine ⟨k, fun l hl => ?_⟩
      have h : (k : ℤ) ≠ (l : ℤ) := by omega
      simp [eulerLoopCoeff_def, LinearMap.rTensor_tmul, Ne.symm h]
    | zero => exact ⟨0, fun l _ => map_zero _⟩
    | add x y _ _ hx hy =>
      obtain ⟨b,hb⟩ := hx
      obtain ⟨c,hc⟩ := hy
      refine ⟨max b c, fun l hl => ?_⟩
      rw [map_add, hb l (by omega), hc l (by omega), add_zero]
    | smul a x _ hx =>
      obtain ⟨b,hb⟩ := hx
      exact ⟨b, fun l hl => by rw [map_smul, hb l hl, smul_zero]⟩
  obtain ⟨B,hB⟩ := hb
  refine ⟨⋃ m ∈ (Finset.range (2*n+1) : Set ℕ), ⋃ d ∈ {d | ω d < ((n + 1 : ℕ) : ℝ)},
      Set.range (fun k : Fin m → Fin (B+1) =>
        (⟨m,d,fun j => (k j).val⟩ : Σ m : ℕ, Γ × (Fin m → ℕ))),
    Set.Finite.biUnion (Finset.finite_toSet _) (fun m _ =>
      Set.Finite.biUnion hfin fun d _ => Set.finite_range _), ?_⟩
  rintro ⟨m,d,k⟩ ha corr i k₀
  dsimp only
  by_cases hm : 2*n+1 ≤ m
  · have hz := eulerStageCorrelator_eq_zero_of_arity_ge degΓ ω degx pos corr
      Finsupp.basisSingleOne deg t ht h0 hadd n m d k i k₀ hm
    exact mul_eq_zero_of_right _ hz
  by_cases hd : ((n + 1 : ℕ) : ℝ) ≤ ω d
  · have hg : eulerPolyMonomial Γ degx 0 d ∈ novikovFiltrationGenerators ω degx pos (n+1) := by
      rw [novikovFiltrationGenerators_def]
      exact Or.inl ⟨d,hd,rfl⟩
    have hz : eulerPolyMonomial Γ degx 0 d ∈ novikovFiltration ω degx pos n := by
      rw [novikovFiltration_def]
      exact TwoSidedIdeal.mem_asIdeal.mpr (TwoSidedIdeal.subset_span hg)
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hz, smul_zero, zero_mul]
  have hk : ∃ j, B < k j := by
    by_contra! h
    exact ha (Set.mem_biUnion (Finset.mem_coe.mpr (Finset.mem_range.mpr (lt_of_not_ge hm)))
      (Set.mem_biUnion (show d ∈ {d | ω d < ((n + 1 : ℕ) : ℝ)} from lt_of_not_ge hd)
        ⟨fun j => ⟨k j,Nat.lt_succ_of_le (h j)⟩,rfl⟩))
  obtain ⟨j,hj⟩ := hk
  apply mul_eq_zero_of_right
  rw [eulerStageCorrelator_def]
  refine Finset.sum_eq_zero fun idx _ => mul_eq_zero_of_left ?_ _
  apply List.prod_eq_zero
  apply List.mem_ofFn.mpr
  refine ⟨j.castSucc, ?_⟩
  simp only [Fin.snoc_castSucc, hB _ hj, map_zero, Finsupp.zero_apply]

end HodgeAtoms
