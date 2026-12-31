module

public import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.family_value
public import Mathlib.Algebra.Group.Equiv.Defs
import Mathlib.Algebra.Polynomial.Coeff

public section

open scoped Classical
open Polynomial

namespace HodgeAtoms

variable {G M : Type*} [AddCommMonoid G] [AddCommMonoid M]
    {T : TwistData G} {U : TwistData M}
    {H : Type*} [Ring H] [Module ℂ H] {Hc : ℤ → Submodule ℂ H}
    {wt : G →+ ℤ} {wt' : M →+ ℤ}
    (e : M ≃+ G × ℤ)
    (hK : ∀ p, p ∈ U.K ↔ (e p).1 ∈ T.K ∧ 0 ≤ (e p).2)
    (hwt : ∀ p, wt' p = wt (e p).1)

include hK hwt

/-- Adding a degree-two primary insertion at mark one and extending all
unmarked inputs by zero gives a factor pair for the marked weight. -/
theorem FactorPair.marked
    (hg : ∀ p, U.good p ↔ T.good (e p).1)
    {c : ℂ} {τ : G → H} {v : G → H[X]} (hp : FactorPair T Hc wt c τ v)
    (a : H) (ha : a ∈ Hc 2)
    (τ' : M → H) (v' : M → H[X])
    (ht : ∀ p, τ' p = (if (e p).2 = 0 then τ (e p).1 else 0) +
      (if (e p).1 = 0 ∧ (e p).2 = 1 then a else 0))
    (hv : ∀ p, v' p = if (e p).2 = 0 then v (e p).1 else 0) :
    FactorPair U Hc wt' c τ' v' := by
  have hb (p : M) (hn : ¬ (p ∈ U.K ∧ U.good p)) (hz : (e p).2 = 0) :
      ¬ ((e p).1 ∈ T.K ∧ T.good (e p).1) :=
    fun h => hn ⟨(hK p).mpr ⟨h.1, hz.ge⟩, (hg p).mpr h.2⟩
  constructor
  · intro p
    rw [ht, hwt]
    apply Submodule.add_mem
    · split
      · exact hp.tau_mem _
      · exact Submodule.zero_mem _
    · split
      · next h => rwa [h.1, map_zero, sub_zero]
      · exact Submodule.zero_mem _
  · intro p k
    rw [hv, hwt]
    split
    · exact hp.v_mem _ _
    · rw [Polynomial.coeff_zero]
      exact Submodule.zero_mem _
  · intro p hn
    have hna : ¬ ((e p).1 = 0 ∧ (e p).2 = 1) := by
      rintro ⟨hp0, hp1⟩
      apply hn
      rw [hK, hg, hp0, hp1]
      exact ⟨⟨T.K.zero_mem, zero_le_one⟩, T.good_zero⟩
    rw [ht, ite_eq_right hna, add_zero]
    split
    · next hz => exact hp.tau_supp _ (hb p hn hz)
    · rfl
  · intro p hn
    rw [hv]
    split
    · next hz => exact hp.v_supp _ (hb p hn hz)
    · rfl
  · simp [ht, hp.tau_zero]
  · simp [hv, hp.v_zero]

/-- Extend Novikov monomials by zero and add the mark to the rank.
This preserves the solution data and leaves the cohomological weight unchanged. -/
theorem SolutionData.marked
    {D I : Type*} [AddCommMonoid D] [LinearOrder I] [Fintype I]
    {rk : G →+ ℤ} {rk' : M →+ ℤ} {E : D → TwistSeries T} {E' : D → TwistSeries U}
    {S : I → D × (I →₀ ℕ) → ℕ → H} {b : Module.Basis I ℂ H} {deg : I → ℤ} {wD : D → ℤ}
    (h : SolutionData T Hc wt rk E S b deg wD)
    (hr : ∀ p, rk' p = rk (e p).1 + (e p).2)
    (hE : ∀ d p, (E' d).coeff p = if (e p).2 = 0 then (E d).coeff (e p).1 else 0) :
    SolutionData U Hc wt' rk' E' S b deg wD := by
  have h0 (p : M) (hp : p ≠ 0) (hz : (e p).2 = 0) : (e p).1 ≠ 0 := by
    intro he
    apply hp
    apply e.injective
    rw [map_zero]
    exact Prod.ext he hz
  have hne (d : D) (p : M) (hn : (E' d).coeff p ≠ 0) :
      (e p).2 = 0 ∧ (E d).coeff (e p).1 ≠ 0 := by
    rw [hE] at hn
    split at hn
    · next hz => exact ⟨hz, hn⟩
    · exact (hn rfl).elim
  refine ⟨?_, ?_, ?_, ?_, ?_, h.S_zero, h.S_unit, h.S_mem, h.b_mem, h.repr_deg⟩
  · intro p hp hn
    obtain ⟨hk, hl⟩ := (hK p).mp hp
    rw [hr]
    by_cases hz : (e p).2 = 0
    · rw [hz, add_zero]
      exact h.rk_pos _ hk (h0 p hn hz)
    · exact add_pos_of_nonneg_of_pos (h.rk_nonneg _ hk) (lt_of_le_of_ne hl (Ne.symm hz))
  · refine TwistSeries.ext_of_mem fun p _ _ => ?_
    rw [hE, h.E_zero, TwistSeries.coeff_one, TwistSeries.coeff_one]
    by_cases hp : p = 0
    · simp [hp]
    rw [ite_eq_right hp]
    split
    · next hz => exact ite_eq_right (h0 p hp hz)
    · rfl
  · intro d hd p hn
    rw [hr, (hne d p hn).1, add_zero]
    exact h.E_pos d hd _ (hne d p hn).2
  · intro p
    exact (h.E_finite (e p).1).subset fun d hn => (hne d p hn).2
  · intro d p hn
    rw [hwt]
    exact h.E_weight _ _ (hne d p hn).2

end HodgeAtoms
