module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.actual_ample_energy_on_effective_numerical_classes
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring.ample_curve_energy_public.AmpleRealDivisorClass
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.actual_ample_energy_on_effective_numerical_classes.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.reference_novikov_commutation.blowup_exponent_effective

public noncomputable section

open AlgebraicGeometry CategoryTheory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open TauCeti.AlgebraicGeometry (InvertibleSheaf)
open TauCeti.AlgebraicGeometry.Chow (mem_pointsOfDimension)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring

namespace HodgeAtoms

set_option quotPrecheck false

/-- If an additive map on numerical curve classes sends effective classes to effective
classes of a smooth projective complex variety `X`, and the difference of the degrees
against two invertible sheaves is nonnegative on every height-one curve class mapping
to zero, then it is nonnegative on every effective class mapping to zero: the effective
cone of `X` is pointed, so in a sum mapping to zero each summand already maps to zero. -/
theorem degreeOn_sub_nonneg_of_pushforward_eq_zero
    (X : SmoothProjectiveComplexVariety) (ω : AmpleRealDivisorClass X.scheme)
    {V : Scheme} (f : V ⟶ Spec (CommRingCat.of ℂ)) [IsProper f] [CompactSpace V]
    (L₁ L₂ : InvertibleSheaf V)
    (Φ : (oneCycleGroup V ⧸ (⨅ L : InvertibleSheaf V, (oneCyclePairing f L).ker)) →+
      (oneCycleGroup X.scheme ⧸
        (⨅ L : InvertibleSheaf X.scheme, (oneCyclePairing X.structureMap L).ker)))
    (hΦ : ∀ x ∈ effectiveNumericalCurveClasses f,
      Φ x ∈ effectiveNumericalCurveClasses X.structureMap)
    (hper : ∀ y : {x : V // Order.height x = 1},
      Φ (QuotientAddGroup.mk' _
        ((curveEquivalence V).symm (Finsupp.single y 1))) = 0 →
      0 ≤ oneCyclePairing f L₁ ((curveEquivalence V).symm (Finsupp.single y 1)) -
        oneCyclePairing f L₂ ((curveEquivalence V).symm (Finsupp.single y 1)))
    {x : oneCycleGroup V ⧸ (⨅ L : InvertibleSheaf V, (oneCyclePairing f L).ker)}
    (hx : x ∈ effectiveNumericalCurveClasses f) (hΦx : Φ x = 0) :
    0 ≤ degreeOnNumericalQuotient f L₁ x - degreeOnNumericalQuotient f L₂ x := by
  have key : ∀ z ∈ effectiveNumericalCurveClasses f, Φ z = 0 →
      0 ≤ degreeOnNumericalQuotient f L₁ z - degreeOnNumericalQuotient f L₂ z := by
    intro z hz
    rw [effectiveNumericalCurveClasses_eq, effectiveNumericalCurveClassesOverField_def] at hz
    induction hz using AddSubmonoid.closure_induction with
    | mem z hz =>
      obtain ⟨y, hy_eq⟩ := hz
      have hy : Order.height y.1 = 1 := by
        obtain ⟨n, hheight, hn⟩ := mem_pointsOfDimension.mp y.2
        have hn' : n = 1 := Int.ofNat.inj hn
        simpa [hn'] using hheight
      intro hΦz
      rw [← hy_eq] at hΦz ⊢
      simp only [degreeOnNumericalQuotient]
      exact hper ⟨y.1, hy⟩ hΦz
    | zero =>
      intro _
      simp
    | add a b ha hb iha ihb =>
      intro hΦab
      have hsum : Φ a + Φ b = 0 := by
        rw [← map_add]
        exact hΦab
      have ha0 := (effectiveNumericalCurveClasses_pair_eq_zero X ω
        (hΦ a (by
          rw [effectiveNumericalCurveClasses_eq, effectiveNumericalCurveClassesOverField_def]
          exact ha))
        (hΦ b (by
          rw [effectiveNumericalCurveClasses_eq, effectiveNumericalCurveClassesOverField_def]
          exact hb)) hsum).1
      have hb0 := (effectiveNumericalCurveClasses_pair_eq_zero X ω
        (hΦ a (by
          rw [effectiveNumericalCurveClasses_eq, effectiveNumericalCurveClassesOverField_def]
          exact ha))
        (hΦ b (by
          rw [effectiveNumericalCurveClasses_eq, effectiveNumericalCurveClassesOverField_def]
          exact hb)) hsum).2
      have h1 := iha ha0
      have h2 := ihb hb0
      rw [map_add, map_add]
      linarith
  exact key x hx hΦx

end HodgeAtoms
