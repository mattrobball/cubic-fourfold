module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.RingTheory.NovikovSeries.Multiplication
public import Mathlib.RingTheory.MvPowerSeries.Basic

public section

open scoped Classical
universe uM uV uK
/-- In the Novikov series ring `TauCeti.NovikovSeries (MvPowerSeries V K) M e`, the series all of
whose coefficients are polynomials form a subring. -/
@[blueprint "ROOT.nonempty.general_nonrational.coefficient_ring_domains.completed_algebra_and_subrings.polynomial_coefficient_subring"]
theorem polynomial_coefficient_subring
    (M : Type uM) [AddCommMonoid M] (V : Type uV) (K : Type uK) [CommRing K]
    (e : M →+ ℝ) :
    let B := TauCeti.NovikovSeries (MvPowerSeries V K) M e
    let iota : MvPolynomial V K →+* MvPowerSeries V K :=
      MvPolynomial.coeToMvPowerSeries.ringHom
    ∃ S : Subring B, ∀ a : B, (a ∈ S ↔ ∀ β : M, a.coeff β ∈ iota.range) := by
  -- The range of iota as a subring
  let R : Subring (MvPowerSeries V K) :=
    MvPolynomial.coeToMvPowerSeries.ringHom.range
  intro B iota
  refine ⟨{
    carrier := {a : B | ∀ β : M, a.coeff β ∈ R}
    zero_mem' := by
      intro β
      exact R.zero_mem
    one_mem' := by
      intro β
      change (1 : B).coeff β ∈ R
      rw [TauCeti.NovikovSeries.coeff_one]
      split <;> simp_all only [R.one_mem, R.zero_mem]
    add_mem' := by
      intro a b ha hb β
      exact R.add_mem (ha β) (hb β)
    neg_mem' := by
      intro a ha β
      show -(a.coeff β) ∈ R
      exact R.neg_mem (ha β)
    mul_mem' := by
      intro a b ha hb β
      change (a * b).coeff β ∈ R
      rw [TauCeti.NovikovSeries.coeff_mul]
      exact R.sum_mem fun p _ => R.mul_mem (ha p.1) (hb p.2)
  }, by intro a; rfl⟩
