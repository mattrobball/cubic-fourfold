module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.stable_map_psi_power
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open scoped DirectSum

namespace HodgeAtoms

/-- The step of the psi-power fold: multiplying by a marked cotangent class in degree `m + 1`
and casting the result back to degree `m`. -/
noncomputable def stableMapPsiPowerStep
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (i : Fin n) :
    (∀ m : ℤ, Stack.rationalChowGroup (Stack.stableMapDMRealization Y n β).X m) →+
      (∀ m : ℤ, Stack.rationalChowGroup (Stack.stableMapDMRealization Y n β).X m) :=
  { toFun := fun x m =>
      cast (congrArg
        (fun l : ℤ => Stack.rationalChowGroup (Stack.stableMapDMRealization Y n β).X l)
        (show m + 1 - ((1 : ℕ) : ℤ) = m by omega))
        (Stack.stableMapPsiPower Y n β i 1 (m + 1) (x (m + 1)))
    map_zero' := by
      funext m
      have hcast0 : ∀ {a b : ℤ} (h : a = b),
          cast (congrArg
            (fun l : ℤ => Stack.rationalChowGroup (Stack.stableMapDMRealization Y n β).X l) h)
            (0 : Stack.rationalChowGroup (Stack.stableMapDMRealization Y n β).X a) =
          (0 : Stack.rationalChowGroup (Stack.stableMapDMRealization Y n β).X b) := by
        intro a b h
        cases h
        rfl
      change cast (congrArg
          (fun l : ℤ => Stack.rationalChowGroup (Stack.stableMapDMRealization Y n β).X l)
          (show m + 1 - ((1 : ℕ) : ℤ) = m by omega))
          (Stack.stableMapPsiPower Y n β i 1 (m + 1)
            ((0 : ∀ m : ℤ,
              Stack.rationalChowGroup (Stack.stableMapDMRealization Y n β).X m) (m + 1))) = 0
      rw [show (0 : ∀ m : ℤ,
            Stack.rationalChowGroup (Stack.stableMapDMRealization Y n β).X m) (m + 1) = 0 from rfl]
      rw [map_zero]
      exact hcast0 (show m + 1 - ((1 : ℕ) : ℤ) = m by omega)
    map_add' := by
      intro x y
      funext m
      have hcast : ∀ {a b : ℤ} (h : a = b)
          (u v : Stack.rationalChowGroup (Stack.stableMapDMRealization Y n β).X a),
          cast (congrArg
            (fun l : ℤ => Stack.rationalChowGroup (Stack.stableMapDMRealization Y n β).X l) h)
            (u + v) =
          cast (congrArg
            (fun l : ℤ => Stack.rationalChowGroup (Stack.stableMapDMRealization Y n β).X l) h) u +
          cast (congrArg
            (fun l : ℤ => Stack.rationalChowGroup (Stack.stableMapDMRealization Y n β).X l) h) v := by
        intro a b h u v
        cases h
        rfl
      change cast (congrArg
          (fun l : ℤ => Stack.rationalChowGroup (Stack.stableMapDMRealization Y n β).X l)
          (show m + 1 - ((1 : ℕ) : ℤ) = m by omega))
          (Stack.stableMapPsiPower Y n β i 1 (m + 1)
            (x (m + 1) + y (m + 1))) =
        cast (congrArg
            (fun l : ℤ => Stack.rationalChowGroup (Stack.stableMapDMRealization Y n β).X l)
            (show m + 1 - ((1 : ℕ) : ℤ) = m by omega))
            (Stack.stableMapPsiPower Y n β i 1 (m + 1) (x (m + 1))) +
          cast (congrArg
            (fun l : ℤ => Stack.rationalChowGroup (Stack.stableMapDMRealization Y n β).X l)
            (show m + 1 - ((1 : ℕ) : ℤ) = m by omega))
            (Stack.stableMapPsiPower Y n β i 1 (m + 1) (y (m + 1)))
      rw [map_add]
      exact hcast (show m + 1 - ((1 : ℕ) : ℤ) = m by omega) _ _ }

end HodgeAtoms
