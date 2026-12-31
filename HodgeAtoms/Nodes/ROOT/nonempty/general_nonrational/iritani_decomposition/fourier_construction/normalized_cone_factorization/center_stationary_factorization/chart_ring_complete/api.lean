module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.normalized_cone_factorization.center_stationary_factorization.chart_ring_grading
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.normalized_cone_factorization.center_stationary_factorization.chart_ring_grading
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.normalized_cone_factorization.center_stationary_factorization.chart_ring_bulk
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.normalized_cone_factorization.center_stationary_factorization.chart_ring_bulk

public noncomputable section

open scoped BigOperators DirectSum TensorProduct
open HodgeAtoms.BlowupCoefficientRings

namespace HodgeAtoms

local notation "Pos" => {a : ℕ // 0 < a}
local notation "EvenIdx[" d "]" => {a : Pos // Even (d a)}
local notation "OddIdx[" d "]" => {a : Pos // Odd (d a)}
local notation "CBulk[" d "]" => ((EvenIdx[d] →₀ ℕ) × (OddIdx[d] →₀ ℕ))
local notation "CIdx[" M "," d "]" => ((ℕ × ℤ) × M) × CBulk[d]

/-- The chart index degree is the pair of its integer Laurent/curve/bulk degree and its bulk
odd-factor parity. -/
theorem chartIndexDegree_apply
    {Λ : Type} [AddCommGroup Λ] {QW : AddSubmonoid Λ} (degC : ↥QW →+ ℤ)
    {dseq : Pos → ℕ} (c : CIdx[↥QW, dseq]) :
    chartIndexDegree degC c =
      (2 * (c.1.1.1 : ℤ) - 2 * c.1.1.2 + degC c.1.2 +
        (CountableSuperPolynomialAlgebra.monomialBidegree dseq (c.2.1, c.2.2.support)).1,
       ((c.2.2.support.card : ℕ) : ZMod 2)) := by
  rfl

/-- Membership in the chart subalgebra: the nonzero chart coefficients are supported on allowed
chart indices. -/
theorem chartSubalgebra_mem_iff_complete
    {Λ : Type} [AddCommGroup Λ] {QW : AddSubmonoid Λ} {degC : ↥QW →+ ℤ}
    {wt : ↥QW →+ ℝ} {N : ℕ} {dseq : Pos → ℕ} [Finset.HasAntidiagonal ↥QW]
    (tgt : @ConeBulkCompletionData ℂ inferInstance chartLaur.1 chartLaur.2.1 chartLaur.2.2.1
      chartLaur.2.2.2.1 ↥QW inferInstance degC wt dseq)
    (e : Lex (Fin N × ℕ) ≃ Pos)
    (bound : Λ → (Lex (Fin N × ℕ) →₀ ℕ) → ℕ)
    (hb0 : bound 0 0 = 0)
    (hsup : ∀ l ∈ QW, ∀ l' ∈ QW, ∀ m m',
      bound l m + bound l' m' ≤ bound (l + l') (m + m'))
    (x : ↥tgt.algebra) :
    x ∈ chartSubalgebra (tgt := tgt) (degC := degC) e bound hb0 hsup ↔
      ∀ i, chartCoeffHom tgt i x ≠ 0 →
        i ∈ chartAllowed (dseq := dseq) (degC := degC) e bound hb0 hsup := by
  rw [← Subalgebra.mem_carrier]
  rfl

/-- The ordered total bulk exponent of a bulk index is obtained from its even exponent function
and the indicator of its odd support. -/
theorem chartBulkOfIndexToM_apply
    {N : ℕ} {d : Pos → ℕ} (e : Lex (Fin N × ℕ) ≃ Pos)
    (ν : (EvenIdx[d] →₀ ℕ) × Finset OddIdx[d]) :
    chartBulkOfIndexToM e ν = chartBulkToM e (ν.1, chartBulkIndicator ν.2) := by
  rfl

end HodgeAtoms
