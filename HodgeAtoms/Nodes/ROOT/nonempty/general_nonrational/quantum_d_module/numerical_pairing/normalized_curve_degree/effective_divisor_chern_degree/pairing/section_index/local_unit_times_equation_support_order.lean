module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Finsupp.Basic

public section

open Filter Topology

namespace HodgeAtoms

/-- If, at every point `p`, a germ `f p` agrees near its centre `a p` with a unit
factor `u p` (analytic and nonzero at the centre) times an equation germ `g p` of
finite analytic order, and `D p` is the cast of the natural analytic order of
`g p`, then `f p` has the same finite order, its value at the centre vanishes
exactly where `D p ≠ 0`, and the vanishing locus is the finite support of `D`. -/
@[blueprint "local_unit_times_equation_support_order"]
theorem localUnitTimesEquation_support_order
    {α : Type*} (D : α →₀ ℤ)
    (a : α → ℂ) (f g u : α → ℂ → ℂ)
    (hg : ∀ p, AnalyticAt ℂ (g p) (a p))
    (hu : ∀ p, AnalyticAt ℂ (u p) (a p))
    (hu0 : ∀ p, u p (a p) ≠ 0)
    (hfg : ∀ p, f p =ᶠ[𝓝 (a p)] u p * g p)
    (htop : ∀ p, analyticOrderAt (g p) (a p) ≠ ⊤)
    (hD : ∀ p, D p = (analyticOrderNatAt (g p) (a p) : ℤ)) :
    (∀ p, analyticOrderAt (f p) (a p) ≠ ⊤) ∧
    (∀ p, (analyticOrderNatAt (f p) (a p) : ℤ) = D p) ∧
    (∀ p, f p (a p) = 0 ↔ D p ≠ 0) ∧
    {p | f p (a p) = 0}.Finite ∧
    {p | f p (a p) = 0} = ↑D.support := by
  have hord : ∀ p, analyticOrderAt (f p) (a p) = analyticOrderAt (g p) (a p) := by
    intro p
    rw [analyticOrderAt_congr (hfg p), analyticOrderAt_mul (hu p) (hg p),
      (hu p).analyticOrderAt_eq_zero.mpr (hu0 p), zero_add]
  have hnat : ∀ p, analyticOrderNatAt (f p) (a p) = analyticOrderNatAt (g p) (a p) := by
    intro p
    have hf_top : analyticOrderAt (f p) (a p) ≠ ⊤ := by
      rw [hord p]; exact htop p
    have h1 := Nat.cast_analyticOrderNatAt hf_top
    have h2 := Nat.cast_analyticOrderNatAt (htop p)
    have hEN := h1.trans ((hord p).trans h2.symm)
    exact_mod_cast hEN
  have hzero : ∀ p, f p (a p) = 0 ↔ g p (a p) = 0 := by
    intro p
    have hval : f p (a p) = u p (a p) * g p (a p) := (hfg p).eq_of_nhds
    rw [hval]
    simp [mul_eq_zero, hu0 p]
  have hnatne : ∀ p, analyticOrderNatAt (g p) (a p) ≠ 0 ↔
      analyticOrderAt (g p) (a p) ≠ 0 := by
    intro p
    have heq := Nat.cast_analyticOrderNatAt (htop p)
    constructor
    · intro hn hz
      have hn' : (analyticOrderNatAt (g p) (a p) : ℕ∞) = 0 := heq.trans hz
      exact hn (by exact_mod_cast hn')
    · intro hn hz
      apply hn
      rw [← heq, hz]
      rfl
  have hiff : ∀ p, f p (a p) = 0 ↔ D p ≠ 0 := by
    intro p
    rw [hzero p, ← (hg p).analyticOrderAt_ne_zero, ← hnatne p, hD p]
    simp
  have hcast : ∀ p, (analyticOrderNatAt (f p) (a p) : ℤ) = D p := by
    intro p
    rw [hnat p, hD p]
  have hset : {p | f p (a p) = 0} = ↑D.support := by
    ext p
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finsupp.mem_support_iff]
    exact hiff p
  have hfin : {p | f p (a p) = 0}.Finite := by
    rw [hset]
    exact D.support.finite_toSet
  exact ⟨fun p => by rw [hord p]; exact htop p, hcast, hiff, hfin, hset⟩

end HodgeAtoms
