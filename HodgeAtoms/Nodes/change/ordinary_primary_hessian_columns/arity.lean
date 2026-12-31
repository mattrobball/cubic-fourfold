module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_correlators

public section

open AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

namespace HodgeAtoms

/-- Transport a rational numerical descendant evaluation along an equality of arities. -/
theorem descendantCorrelators_snd_cast
    {Y : SmoothProjectiveComplexVariety}
    (d : effectiveNumericalCurveClasses Y.structureMap) {n m : ℕ} (h : n = m)
    (b : Fin n → ℕ) (b' : Fin m → ℕ) (hb : ∀ i, b i = b' ⟨i.val, by omega⟩)
    (α : Fin n → OrdinaryCohomologyRing (ComplexPoint Y.over) ℚ)
    (α' : Fin m → OrdinaryCohomologyRing (ComplexPoint Y.over) ℚ)
    (hα : ∀ i, α i = α' ⟨i.val, by omega⟩) :
    (descendantCorrelators Y n b).2 d α = (descendantCorrelators Y m b').2 d α' := by
  subst m
  rw [show b = b' from funext hb, show α = α' from funext hα]

end HodgeAtoms
