module

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator_public.evaluationProductMorphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.stable_map_relative_pot_on_slice

public section

open AlgebraicGeometry AlgebraicTopology

namespace HodgeAtoms

/-- A first unit insertion gives zero when forgetting that marking is in the stable range. -/
theorem primaryCorrelator_first_unit
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (hStable : β ≠ 0 ∨ 3 ≤ n)
    (γ : Fin n → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) :
    primaryCorrelator Y (n + 1) β (Fin.cases 1 γ) = 0 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hzero⟩ :=
    Stack.unitForgetting Y n β hStable
  exact hzero γ

end HodgeAtoms
