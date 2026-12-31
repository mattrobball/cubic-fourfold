module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.descendant_string.step
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.descendant_string.step

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open scoped DirectSum

namespace HodgeAtoms

/-- The value of a psi-power fold step in degree `m`. -/
theorem stableMapPsiPowerStep_apply
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (i : Fin n)
    (x : ∀ m : ℤ, Stack.rationalChowGroup (Stack.stableMapDMRealization Y n β).X m)
    (m : ℤ) :
    stableMapPsiPowerStep Y n β i x m =
      cast (congrArg
        (fun l : ℤ => Stack.rationalChowGroup (Stack.stableMapDMRealization Y n β).X l)
        (show m + 1 - ((1 : ℕ) : ℤ) = m by omega))
        (Stack.stableMapPsiPower Y n β i 1 (m + 1) (x (m + 1))) := by
  dsimp only [stableMapPsiPowerStep]
  rfl

end HodgeAtoms
