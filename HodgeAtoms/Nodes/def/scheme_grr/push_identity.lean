module

public meta import HodgeAtoms.Blueprint.Attr
public import StacksFrontier.AlgebraicGeometry.Chow.RationalIntersection.GysinChernCharacter
import StacksFrontier.AlgebraicGeometry.Chow.ChernClassHigher.Transport

public section

open AlgebraicGeometry CategoryTheory Stacks Stacks.Chow
open scoped TensorProduct

universe u

namespace HodgeAtoms.SchemeGRR

/-- Pushforward along the identity is the identity on rational Chow groups. -/
@[blueprint "scheme_grr.push_identity"]
theorem rationalProperChowPushforward_id (C : ChowSituation.{u}) {X : Scheme.{u}} (sX : X ⟶ C.S)
    [LocallyOfFiniteType sX] (h : 𝟙 X ≫ sX = sX) :
    rationalProperChowPushforward C sX sX (f := 𝟙 X) h = LinearMap.id := by
  refine DirectSum.linearMap_ext ℚ fun k => LinearMap.ext fun t => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.id_apply]
  induction t using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero]
  | tmul q α =>
    rw [DirectSum.lof_eq_of, rationalProperChowPushforward_of_tmul, properChowPushforward_id]
    rfl
  | add x y hx hy => rw [map_add, map_add, hx, hy]

end HodgeAtoms.SchemeGRR
