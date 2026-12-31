module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.groupoid.AffineSchemeGroupoid

public section

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits

namespace HodgeAtoms.Stack

universe u

/-- For a groupoid object in schemes, composing the shear pair recovers the original second
projection. -/
@[blueprint "finite_groupoid_shear_tau_composition"]
theorem finite_groupoid_shear_tau_composition
    {V R : Scheme.{u}}
    (G : AffineSchemeGroupoid V R) :
    let P := pullback G.target G.source
    let τ : P ⟶ P :=
      pullback.lift
        (pullback.fst G.target G.source ≫ G.inverse)
        G.composition
        (by simp [Category.assoc, G.inverse_target, G.composition_source])
    τ ≫ G.composition = pullback.snd G.target G.source := by
  intro P τ
  let f := pullback.fst G.target G.source
  let s := pullback.snd G.target G.source
  have hfg : f ≫ G.inverse ≫ G.target = f ≫ G.source := by
    simp [G.inverse_target]
  have hgh : f ≫ G.target = s ≫ G.source := pullback.condition
  have hassoc := G.associativity (f ≫ G.inverse) f s hfg hgh
  have hid : pullback.lift f s hgh ≫ G.composition = G.composition := by
    rw [pullback.lift_fst_snd, Category.id_comp]
  simp only [hid] at hassoc
  have hX : pullback.lift (f ≫ G.inverse) f hfg ≫ G.composition =
      f ≫ G.target ≫ G.unit := G.right_inverse f
  simp only [hX] at hassoc
  have hunit : f ≫ G.target ≫ G.unit = s ≫ G.source ≫ G.unit := by
    simpa only [Category.assoc] using congrArg (fun g => g ≫ G.unit) hgh
  have hfin : pullback.lift (f ≫ G.target ≫ G.unit) s
      (by simp [Category.assoc, G.unit_target, hgh]) ≫ G.composition = s := by
    simpa only [hunit] using G.left_unit s
  rw [← hassoc, hfin]

end HodgeAtoms.Stack
