module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.groupoid.AffineSchemeGroupoid

public section

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits

namespace HodgeAtoms.Stack

universe u

/-- For schemes V and R with a groupoid object G in schemes, let P be the scheme of composable pairs.
The groupoid shear τ : P ⟶ P sends a pair (g, h) to (g⁻¹, g composed with h), using the
composition convention of `AffineSchemeGroupoid`. It preserves the target map read from the second factor. -/
@[blueprint "HodgeAtoms.Stack.finite_groupoid_shear_tau_target_fix"]
theorem finite_groupoid_shear_tau_target_fix
    {V R : Scheme.{u}}
    (G : AffineSchemeGroupoid V R) :
    let P := pullback G.target G.source
    let τ : P ⟶ P :=
      pullback.lift
        (pullback.fst G.target G.source ≫ G.inverse)
        G.composition
        (by simp [Category.assoc, G.inverse_target, G.composition_source])
    τ ≫ pullback.snd G.target G.source ≫ G.target =
      pullback.snd G.target G.source ≫ G.target := by
  dsimp
  simp [G.composition_target]

end HodgeAtoms.Stack
