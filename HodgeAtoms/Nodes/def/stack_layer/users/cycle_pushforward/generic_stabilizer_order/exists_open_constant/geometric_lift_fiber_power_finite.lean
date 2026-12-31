module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.generic_stabilizer_order.exists_open_constant.geometric_lift_fiber_power
import Mathlib.CategoryTheory.Limits.Constructions.Over.Products

public section

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.Stack.IntegralSubstack

universe u

/-- Every finite map induces a finite map from each iterated fiber power over its target. -/
@[blueprint "geometric_lift_fiber_power_finite"]
theorem geometricLiftFiberPower_finite {I T : Scheme.{u}} (p : I ⟶ T)
    [IsFinite p] (n : ℕ) : IsFinite (geometricLiftFiberPower p n).hom := by
  classical
  haveI : Limits.HasBinaryProducts (Over T) :=
    CategoryTheory.Over.ConstructProducts.over_binaryProduct_of_pullback
  induction n with
  | zero =>
      change IsFinite (geometricLiftFiberPower p 0).hom
      rw [geometricLiftFiberPower_zero]
      change IsFinite (𝟙 T)
      infer_instance
  | succ n ih =>
      let X := geometricLiftFiberPower p n
      let Y := Over.mk p
      letI : IsFinite X.hom := ih
      haveI hBP : Limits.HasBinaryProduct X Y :=
        (CategoryTheory.Over.ConstructProducts.over_binaryProduct_of_pullback
          (B := T)).has_limit (Limits.pair X Y)
      let e := @CategoryTheory.Over.prodLeftIsoPullback Scheme _ T X Y inferInstance hBP
      haveI : MorphismProperty.IsStableUnderBaseChange (@AlgebraicGeometry.IsFinite) := by
        infer_instance
      haveI : MorphismProperty.IsStableUnderBaseChangeAlong
          (P := @AlgebraicGeometry.IsFinite) X.hom :=
        ⟨fun pb h => MorphismProperty.IsStableUnderBaseChange.of_isPullback pb h⟩
      have hfst : IsFinite (Limits.pullback.fst X.hom Y.hom) :=
        MorphismProperty.pullback_fst (P := @AlgebraicGeometry.IsFinite) X.hom Y.hom
          (by change IsFinite p; infer_instance)
      letI : IsFinite (Limits.pullback.fst X.hom Y.hom) := hfst
      have hpull : IsFinite (Limits.pullback.fst X.hom Y.hom ≫ X.hom) :=
        AlgebraicGeometry.IsFinite.instCompScheme _ _
      have hpre : IsFinite (e.hom ≫ (Limits.pullback.fst X.hom Y.hom ≫ X.hom)) := by
        infer_instance
      have hprod : IsFinite ((@Limits.prod.fst (Over T) _ X Y hBP).left ≫ X.hom) := by
        simpa [e, Category.assoc] using hpre
      change IsFinite (geometricLiftFiberPower p (n + 1)).hom
      rw [geometricLiftFiberPower_succ]
      simpa [X, Y] using hprod

end HodgeAtoms.Stack.IntegralSubstack

end
