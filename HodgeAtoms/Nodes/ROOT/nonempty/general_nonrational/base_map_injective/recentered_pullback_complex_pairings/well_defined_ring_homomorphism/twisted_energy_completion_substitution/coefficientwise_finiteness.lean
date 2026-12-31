module
public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.RingTheory.NovikovSeries.Multiplication
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.MvPowerSeries.Basic
public section
namespace HodgeAtoms.ESeries
open scoped BigOperators

/-- Coefficientwise finiteness of `Σ_β Q^β p_β(x⁰ + η_x) G(β)` in `B[[η_x, η_d]]`,
`B = K[[M]]`: for each class `γ` and each `η`-monomial `n`, only finitely many `β` give a
nonzero `(γ, n)`-coefficient. The energy-finite polynomial coefficient family is the Novikov series
`TauCeti.NovikovSeries (MvPolynomial ι ℂ) M energy` with the same coefficients. Here `Q β`
is the series with coefficient `1` at `β`, `P β` is `p_β` evaluated at `x⁰ + η_x` (sum over
the monomials of `p_β`), and `D β` is `G β ∈ B[[η_d]]` viewed in `B[[η_x, η_d]]`
(coefficients at monomials free of `η_x`). -/
@[blueprint "ROOT.nonempty.general_nonrational.base_map_injective.recentered_pullback_complex_pairings.well_defined_ring_homomorphism.twisted_energy_completion_substitution.coefficientwise_finiteness"]
theorem coefficientwise_finiteness
    {M K : Type*} [AddCommMonoid M] [Field K] [Algebra ℂ K]
    (energy : M →+ ℝ) (positive : ∀ β : M, β ≠ 0 → 0 < energy β)
    (sublevel_finite : ∀ E : ℝ, Set.Finite {β : M | energy β ≤ E})
    {ι τ : Type*} [Fintype ι] [Fintype τ]
    (p : M → MvPolynomial ι ℂ)
    (energy_finite : ∀ E : ℝ, Set.Finite {β : M | energy β ≤ E ∧ p β ≠ 0})
    (x₀ : ι → TauCeti.NovikovSeries K M energy)
    (G : M → MvPowerSeries τ (TauCeti.NovikovSeries K M energy)) :
    let Q : M → TauCeti.NovikovSeries K M energy := fun β =>
      TauCeti.NovikovSeries.single β 1
    let pSeries : TauCeti.NovikovSeries (MvPolynomial ι ℂ) M energy :=
      ⟨p, fun C => (energy_finite C).subset fun _ h => ⟨h.2.le, h.1⟩⟩
    let c : ℂ → TauCeti.NovikovSeries K M energy :=
      algebraMap ℂ (TauCeti.NovikovSeries K M energy)
    let P : M → MvPowerSeries (ι ⊕ τ) (TauCeti.NovikovSeries K M energy) := fun β =>
      ∑ m ∈ (pSeries.coeff β).support, MvPowerSeries.C (c ((pSeries.coeff β).coeff m)) *
        ∏ i, (MvPowerSeries.C (x₀ i) + MvPowerSeries.X (Sum.inl i)) ^ m i
    let D : M → MvPowerSeries (ι ⊕ τ) (TauCeti.NovikovSeries K M energy) := fun β n =>
      if ∀ i, n (Sum.inl i) = 0 then
        MvPowerSeries.coeff (Finsupp.sumFinsuppEquivProdFinsupp n).2 (G β) else 0
    ∀ (γ : M) (n : ι ⊕ τ →₀ ℕ),
      Set.Finite {β : M |
        TauCeti.NovikovSeries.coeff (MvPowerSeries.coeff n (MvPowerSeries.C (Q β) * (P β * D β))) γ ≠ 0} := by
  classical
  intro Q pSeries c P D γ n
  refine (sublevel_finite (energy γ)).subset ?_
  intro β hβ
  simp only [Set.mem_ofPred_eq, MvPowerSeries.coeff_C_mul] at hβ
  obtain ⟨α, δ, hadd, hα, hδ⟩ :=
    TauCeti.NovikovSeries.exists_add_eq_of_coeff_mul_ne_zero hβ
  have hαβ : α = β := by
    by_contra h
    exact hα (TauCeti.NovikovSeries.coeff_single_of_ne h 1)
  subst α
  have hδnonneg : 0 ≤ energy δ := by
    by_cases hδ0 : δ = 0
    · simp [hδ0]
    · exact (positive δ hδ0).le
  change energy β ≤ energy γ
  rw [← hadd, map_add]
  exact le_add_of_nonneg_right hδnonneg

end HodgeAtoms.ESeries
