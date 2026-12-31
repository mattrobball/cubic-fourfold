module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square_with
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square_with.api

public section

open AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

/-- Continuation-style extraction of the optional `extra` predicate from
`stableMapUniversalSquareWith`. -/
@[blueprint "degree_zero_three_point_class_vanishing.expected_support.square_extra"]
theorem stableMapUniversalSquareWith_extra_elim
    {Y : SmoothProjectiveComplexVariety} {n : ℕ}
    {β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)}
    {R : Prop}
    (opt : Option (∀ {B C : StackInGroupoids.{0}},
      StackInGroupoids.Hom (stableMapDMRealization Y n β).X B →
      StackInGroupoids.Hom C B → Prop))
    (h : stableMapUniversalSquareWith Y n β opt)
    (k : match opt with
      | none => R
      | some extra =>
        ∀ {B C : StackInGroupoids.{0}}
          (p : StackInGroupoids.Hom (stableMapDMRealization Y n β).X B)
          (q : StackInGroupoids.Hom C B),
          extra (B := B) (C := C) p q → R) : R := by
  cases opt with
  | none => exact k
  | some extra =>
    rw [stableMapUniversalSquareWith_eq] at h
    exact h.elim fun _ h => h.elim fun _ h => h.elim fun _ h => h.elim fun _ h =>
      h.elim fun _ h => h.elim fun _ h => h.elim fun _ h => h.elim fun _ h =>
      h.elim fun _ h => h.elim fun _ h => h.elim fun _ h => h.elim fun _ h =>
      h.elim fun _ h => h.elim fun _ h => h.elim fun _ h =>
        k _ _ h.2.2.2.2.2.2.2.2.2.2.2

end HodgeAtoms.Stack
