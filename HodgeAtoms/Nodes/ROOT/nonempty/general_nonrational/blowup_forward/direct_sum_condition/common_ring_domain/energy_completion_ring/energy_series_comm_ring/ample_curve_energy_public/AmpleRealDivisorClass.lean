module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.actual_ample_energy_on_effective_numerical_classes
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Algebra.Quotient
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Basic
public import HodgeAtoms.Nodes.«def».geometry.ample_invertible_sheaf
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.CategoryTheory.Sites.Preadditive

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group



namespace HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring

/-- Finite nonempty positive real combinations of native ample invertible sheaves. -/
@[blueprint "ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring.ample_curve_energy.child1"]
structure AmpleRealDivisorClass (Y : Scheme.{u}) where
  count : ℕ
  count_pos : 0 < count
  lineBundle : Fin count → TauCeti.AlgebraicGeometry.InvertibleSheaf Y
  lineBundle_ample : ∀ i,
    HodgeAtoms.IsAmple Y (lineBundle i)
  coefficient : Fin count → ℝ
  coefficient_pos : ∀ i, 0 < coefficient i

/-- The ample curve energy is the real weighted sum of the existing line-bundle degree maps on
the existing numerical curve quotient. Its effective-class energy is its restriction to the
existing effective numerical curve monoid. -/
@[blueprint "ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring.ample_curve_energy"]
noncomputable def ampleCurveEnergy
    {k : Type u} [Field k] {Y : Scheme.{u}}
    (f : Y ⟶ Spec (.of k)) [IsProper f] (ω : AmpleRealDivisorClass Y) :
    (oneCycleGroup Y ⧸
      (⨅ L : TauCeti.AlgebraicGeometry.InvertibleSheaf Y,
        (oneCyclePairing f L).ker)) →+ ℝ := by
  classical
  exact {
    toFun := fun β => ∑ i : Fin ω.count,
      ω.coefficient i *
        ((degreeOnNumericalQuotient f (ω.lineBundle i) β : ℤ) : ℝ)
    map_zero' := by simp
    map_add' := by
      intro β γ
      simp only [
        degreeOnNumericalQuotient,
        map_add, Int.cast_add, mul_add, Finset.sum_add_distrib]
  }

/- The finite weighted sum of the native line-bundle degree pairings is additive on one-cycles
and vanishes on the common kernel defining numerical equivalence. -/

/- The weighted degree pairing therefore has a unique additive descent to the native numerical
curve quotient, with the prescribed value on every cycle class. -/

end HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
