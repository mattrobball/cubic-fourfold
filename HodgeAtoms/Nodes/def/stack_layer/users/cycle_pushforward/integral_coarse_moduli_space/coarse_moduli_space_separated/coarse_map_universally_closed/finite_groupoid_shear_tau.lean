module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.groupoid.AffineSchemeGroupoid
import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.finite_groupoid_shear_tau_inverse
import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.finite_groupoid_shear_tau_composition

public section

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open scoped TensorProduct

namespace HodgeAtoms.Stack

universe u

/-- The groupoid shear on composable pairs, `(g, h) ↦ (g⁻¹, g ∘ h)`, is an automorphism of the
composable-pair scheme and fixes the target map read from the second factor. -/
@[blueprint "finite_groupoid_shear_tau"]
theorem finite_groupoid_shear_tau
    {V R : Scheme.{u}} [IsAffine V] [IsAffine R]
    (G : AffineSchemeGroupoid V R) :
    let P := pullback G.target G.source
    let τ : P ⟶ P :=
      pullback.lift
        (pullback.fst G.target G.source ≫ G.inverse)
        G.composition
        (by simp [Category.assoc, G.inverse_target, G.composition_source])
    IsIso τ ∧
      τ ≫ pullback.snd G.target G.source ≫ G.target =
        pullback.snd G.target G.source ≫ G.target := by
  let P := pullback G.target G.source
  let τ : P ⟶ P :=
    pullback.lift
      (pullback.fst G.target G.source ≫ G.inverse)
      G.composition
      (by simp [Category.assoc, G.inverse_target, G.composition_source])
  constructor
  · have hsq : τ ≫ τ = 𝟙 P := by
      apply pullback.hom_ext
      · simpa [τ, pullback.lift_fst, Category.assoc] using
          finite_groupoid_shear_tau_inverse G
      · simpa [τ, pullback.lift_snd, Category.assoc] using
          finite_groupoid_shear_tau_composition G
    exact ⟨τ, hsq, hsq⟩
  · simp [G.composition_target]

end HodgeAtoms.Stack
