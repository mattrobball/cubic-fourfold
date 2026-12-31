module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.actual_genus_zero_givental_cone.complex_descendant_correlator
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.actual_genus_zero_givental_cone.complex_descendant_correlator.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_correlators.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid_public.effectiveNumericalCurveClasses

open AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

public section

namespace HodgeAtoms

/-- With fewer than three markings and numerical class zero, the complex descendant
correlator vanishes for every choice of cotangent powers. -/
@[blueprint "HodgeAtoms.complexDescendantCorrelator_two_unstable"]
theorem complexDescendantCorrelator_two_unstable
    (Y : SmoothProjectiveComplexVariety) (n : ℕ) (hn : n < 3) (b : Fin n → ℕ) :
    complexDescendantCorrelator Y n b 0 = 0 := by
  classical
  have hrat : ∀ x : Fin n → OrdinaryCohomologyRing (ComplexPoint Y.over) ℚ,
      ((descendantCorrelators Y n b).2 0 x : ℚ) = 0 := by
    intro x
    simp [descendantCorrelators_two_unstable Y n hn b]
  have hG : ∀ x : Fin n → OrdinaryCohomologyRing (ComplexPoint Y.over) ℚ,
      complexDescendantCorrelator Y n b 0
          (DirectSum.map (rationalToComplexCohomology (TopCat.of (ComplexPoint Y.over))) ∘ x) =
        ((descendantCorrelators Y n b).2 0 x : ℚ) :=
    fun x => complexDescendantCorrelator_rational Y n b 0 x
  have h0 : ∀ x : Fin n → OrdinaryCohomologyRing (ComplexPoint Y.over) ℚ,
      (0 : _root_.MultilinearMap (RingHom.id ℂ)
          (fun _ : Fin n => OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) ℂ)
        (DirectSum.map (rationalToComplexCohomology (TopCat.of (ComplexPoint Y.over))) ∘ x) =
        ((descendantCorrelators Y n b).2 0 x : ℚ) := by
    intro x
    simp [hrat x]
  exact ((existsUnique_complexDescendantCorrelator Y n b 0).unique h0 hG).symm

end HodgeAtoms
