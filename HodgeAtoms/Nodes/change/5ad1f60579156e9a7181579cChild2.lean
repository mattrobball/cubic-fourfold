module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.PowerSeries.Substitution
public import HodgeAtoms.Nodes.Concepts.BernoulliStirlingStationaryExpansion
import HodgeAtoms.Nodes.Concepts.BernoulliStirlingStationaryExpansion.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_divisor_formal_matching.bernoulli_correction_series.api
import HodgeAtoms.Nodes.change.«5ad1f60579156e9a7181579cChild1»
import TauCeti.RingTheory.PowerSeries.Exp.Subst
import Mathlib.Tactic.Ring

public section

/-- The finite-difference relation for the unit-shifted formal Bernoulli density:
the formal stationary expansion `exp(-Bcal(X))` composed with the unit shift
`X ↦ X/(1-X)` equals the unshifted expansion times the exponential of the
negated coefficientwise difference series for `Bcal` under the same shift.
Together with the Gamma factor, whose
corresponding identity is `G_z(r-z) = r G_z(r)`, this is the finite-difference
relation of the formal density under a unit shift (H. Iritani, Proposition
conti_vs_discrete, equation pfd; formal route:
`10_formal_matching/extraction.md`, §2, equations (2.2)–(2.3)). -/
@[blueprint "change.5ad1f60579156e9a7181579c.child2"]
theorem bernoulliDensityUnitShiftRelation :
    PowerSeries.subst
        (PowerSeries.mk fun n => if n = 0 then 0 else (1 : ℚ))
        bernoulliStirlingStationaryExpansion
      = bernoulliStirlingStationaryExpansion *
          PowerSeries.subst (-(PowerSeries.mk fun n =>
              if n = 0 then 0 else ((n - 1 : ℚ) / (2 * n * (n + 1)))))
            (PowerSeries.exp ℚ) := by
  classical
  set g : PowerSeries ℚ := PowerSeries.mk fun n => if n = 0 then 0 else (1 : ℚ) with hgdef
  set D : PowerSeries ℚ := PowerSeries.mk fun n =>
      if n = 0 then 0 else ((n - 1 : ℚ) / (2 * n * (n + 1))) with hDdef
  have hg0 : PowerSeries.constantCoeff g = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hgdef, PowerSeries.coeff_mk]
    simp
  have hB0 : PowerSeries.constantCoeff bernoulliCorrectionSeries = 0 :=
    bernoulliCorrectionSeries_constantCoeff
  have hBneg0 : PowerSeries.constantCoeff (-bernoulliCorrectionSeries) = 0 := by
    rw [map_neg, hB0, neg_zero]
  have hD0 : PowerSeries.constantCoeff D = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hDdef, PowerSeries.coeff_mk]
    simp
  have hDneg0 : PowerSeries.constantCoeff (-D) = 0 := by
    rw [map_neg, hD0, neg_zero]
  have hD_eq : PowerSeries.mk (fun n => if n < 2 then 0 else
      ((n - 1 : ℚ) / (2 * n * (n + 1)))) = D := by
    ext n
    rw [hDdef]
    simp only [PowerSeries.coeff_mk]
    rcases n with _ | _ | n
    · simp
    · simp
    · simp
  have hBg : PowerSeries.subst g bernoulliCorrectionSeries =
      bernoulliCorrectionSeries + D := by
    have h := bernoulliCorrectionSeriesUnitShiftDifference
    rw [hD_eq] at h
    linear_combination h
  have hcomp : PowerSeries.subst g bernoulliStirlingStationaryExpansion =
      PowerSeries.subst (-bernoulliCorrectionSeries + -D) (PowerSeries.exp ℚ) := by
    rw [bernoulliStirlingStationaryExpansion_eq]
    rw [PowerSeries.subst_comp_subst_apply
      (PowerSeries.HasSubst.of_constantCoeff_zero hBneg0)
      (PowerSeries.HasSubst.of_constantCoeff_zero hg0) (PowerSeries.exp ℚ)]
    congr 1
    have hsubneg : PowerSeries.subst g (-bernoulliCorrectionSeries) =
        -PowerSeries.subst g bernoulliCorrectionSeries := by
      have hneg := PowerSeries.subst_smul (a := g) (A := ℚ) (R := ℚ) (S := ℚ)
        (PowerSeries.HasSubst.of_constantCoeff_zero hg0) (-1) bernoulliCorrectionSeries
      simpa using hneg
    rw [hsubneg, hBg]
    ring
  have hexp : PowerSeries.subst (-bernoulliCorrectionSeries + -D) (PowerSeries.exp ℚ) =
      PowerSeries.subst (-bernoulliCorrectionSeries) (PowerSeries.exp ℚ) *
        PowerSeries.subst (-D) (PowerSeries.exp ℚ) := by
    have h := PowerSeries.subst_exp_add (A := ℚ) (a := -bernoulliCorrectionSeries) (b := -D)
      (PowerSeries.HasSubst.of_constantCoeff_zero hBneg0)
      (PowerSeries.HasSubst.of_constantCoeff_zero hDneg0)
    simpa using h
  rw [hcomp, hexp]
  have hBexp : PowerSeries.subst (-bernoulliCorrectionSeries) (PowerSeries.exp ℚ) =
      bernoulliStirlingStationaryExpansion := by
    rw [bernoulliStirlingStationaryExpansion_eq]
  have hDtarget : PowerSeries.subst (-D) (PowerSeries.exp ℚ) =
      PowerSeries.subst (-(PowerSeries.mk fun n =>
          if n = 0 then 0 else ((n - 1 : ℚ) / (2 * n * (n + 1)))))
        (PowerSeries.exp ℚ) := by
    rw [hDdef]
  rw [hBexp, hDtarget]

end
