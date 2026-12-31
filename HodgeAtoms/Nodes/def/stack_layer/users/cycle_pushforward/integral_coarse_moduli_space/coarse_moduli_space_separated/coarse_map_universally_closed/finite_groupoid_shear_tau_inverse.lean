module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.groupoid.AffineSchemeGroupoid

public section

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits

namespace HodgeAtoms.Stack

universe u

/-- The first projection of the shear square is the identity: inversion twice reverses a groupoid
arrow, and therefore reverses the first projection of the pullback of composable pairs twice. -/
@[blueprint "finite_groupoid_shear_tau_inverse"]
theorem finite_groupoid_shear_tau_inverse
    {V R : Scheme.{u}} [IsAffine V] [IsAffine R]
    (G : AffineSchemeGroupoid V R) :
    pullback.fst G.target G.source ≫ G.inverse ≫ G.inverse =
      pullback.fst G.target G.source := by
  let f := pullback.fst G.target G.source
  let k := (f ≫ G.inverse) ≫ G.inverse
  have hfg : f ≫ G.target = (f ≫ G.inverse) ≫ G.source := by
    simp [Category.assoc, G.inverse_source]
  have hgh : (f ≫ G.inverse) ≫ G.target =
      k ≫ G.source := by
    dsimp only [k]
    simp [Category.assoc, G.inverse_source, G.inverse_target]
  have hassoc :=
    G.associativity f (f ≫ G.inverse) k hfg hgh
  have hleft_inner :
      pullback.lift f (f ≫ G.inverse) hfg ≫ G.composition =
        f ≫ G.source ≫ G.unit :=
    G.left_inverse f
  have hright_inner_raw :
      pullback.lift (f ≫ G.inverse) k hgh ≫ G.composition =
        (f ≫ G.inverse) ≫ G.source ≫ G.unit :=
    G.left_inverse (f ≫ G.inverse)
  have hsource : (f ≫ G.inverse) ≫ G.source = f ≫ G.target := by
    rw [Category.assoc, G.inverse_source]
  have hsource_unit :
      ((f ≫ G.inverse) ≫ G.source) ≫ G.unit =
        (f ≫ G.target) ≫ G.unit :=
    congrArg (fun g => g ≫ G.unit) hsource
  have hright_inner :
      pullback.lift (f ≫ G.inverse) k hgh ≫ G.composition =
        f ≫ G.target ≫ G.unit := by
    calc
      pullback.lift (f ≫ G.inverse) k hgh ≫ G.composition =
          (f ≫ G.inverse) ≫ G.source ≫ G.unit := hright_inner_raw
      _ = f ≫ G.target ≫ G.unit := hsource_unit
  have hdouble_source : k ≫ G.source = f ≫ G.source := by
    dsimp only [k]
    calc
      ((f ≫ G.inverse) ≫ G.inverse) ≫ G.source =
          (f ≫ G.inverse) ≫ (G.inverse ≫ G.source) := by rw [Category.assoc]
      _ = (f ≫ G.inverse) ≫ G.target := by rw [G.inverse_source]
      _ = f ≫ (G.inverse ≫ G.target) := by rw [Category.assoc]
      _ = f ≫ G.source := by rw [G.inverse_target]
  have hdouble_unit : k ≫ G.source ≫ G.unit = f ≫ G.source ≫ G.unit := by
    simpa only [Category.assoc] using
      congrArg (fun g => g ≫ G.unit) hdouble_source
  have hleft_outer :
      pullback.lift (f ≫ G.source ≫ G.unit) k
          (by simp [Category.assoc, G.unit_target, hdouble_source]) ≫
          G.composition = k := by
    simpa only [hdouble_unit] using G.left_unit k
  have hright_outer :
      pullback.lift f (f ≫ G.target ≫ G.unit)
          (by simp [Category.assoc, G.unit_source]) ≫ G.composition = f :=
    G.right_unit f
  simp only [hleft_inner, hright_inner, hleft_outer, hright_outer] at hassoc
  simpa [f, k] using hassoc

end HodgeAtoms.Stack
