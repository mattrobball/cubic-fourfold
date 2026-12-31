module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.tautological_curve

/-!
# Evaluation lemmas for `markedCurveStackLiftToFamilies`

Component, codomain and naturality formulas for the universe-transport strong transformation
`markedCurveStackLiftToFamilies`, used to instantiate the generic existence-and-uniqueness lemma.
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry Opposite
open HodgeAtoms.Stack
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

/-- The component functor of `markedCurveStackLiftToFamilies` factors as `ULiftHom.down` followed
by `ShrinkHoms.inverse`. -/
theorem markedCurveStackLiftToFamilies_app_eq (n : ℕ) (S : Scheme.{0})
    (T : LocallyDiscrete (Over S)ᵒᵖ) :
    ((markedCurveStackLiftToFamilies n S).app T).toFunctor =
      (ULiftHom.down : ULiftHom.{1} ((prestableCurveStack n S).obj T) ⥤
          (prestableCurveStack n S).obj T) ⋙
        (ShrinkHoms.inverse ((markedCurveFamilies.{0} n).obj ⟨(Over.forget S).op.obj T.as⟩) :
          (prestableCurveStack n S).obj T ⥤
            ((Over.forget S).op.toPseudofunctor.comp (markedCurveFamilies.{0} n)).obj T) :=
  rfl

/-- Applying pullback in `markedCurveFamilies` after `markedCurveStackLiftToFamilies.app` agrees on
objects with applying `ShrinkHoms.inverse` after pullback in `prestableCurveStack`. -/
theorem markedCurveStackLiftToFamilies_codomain_eq (n : ℕ) (S : Scheme.{0})
    {T₁ T₂ : LocallyDiscrete (Over S)ᵒᵖ} (g : T₁ ⟶ T₂)
    (z : (prestableCurveStack n S).obj T₁) :
    let R : (prestableCurveStack n S).obj T₂ ⥤
        ((Over.forget S).op.toPseudofunctor.comp (markedCurveFamilies.{0} n)).obj T₂ :=
      ShrinkHoms.inverse ((markedCurveFamilies.{0} n).obj ⟨(Over.forget S).op.obj T₂.as⟩)
    (((Over.forget S).op.toPseudofunctor.comp (markedCurveFamilies.{0} n)).map g).toFunctor.obj
        (((markedCurveStackLiftToFamilies n S).app T₁).toFunctor.obj (ULiftHom.objUp.{1, 1} z)) =
      R.obj (((prestableCurveStack n S).map g).toFunctor.obj z) :=
  rfl

/-- The forward naturality component of `markedCurveStackLiftToFamilies` is the identity. -/
theorem markedCurveStackLiftToFamilies_naturality_app_heq (n : ℕ) (S : Scheme.{0})
    {T₁ T₂ : LocallyDiscrete (Over S)ᵒᵖ} (g : T₁ ⟶ T₂)
    (z : (prestableCurveStack n S).obj T₁) :
    let R : (prestableCurveStack n S).obj T₂ ⥤
        ((Over.forget S).op.toPseudofunctor.comp (markedCurveFamilies.{0} n)).obj T₂ :=
      ShrinkHoms.inverse ((markedCurveFamilies.{0} n).obj ⟨(Over.forget S).op.obj T₂.as⟩)
    ((markedCurveStackLiftToFamilies n S).naturality g).hom.toNatTrans.app
        (ULiftHom.objUp.{1, 1} z) ≍
      𝟙 (R.obj (((prestableCurveStack n S).map g).toFunctor.obj z)) :=
  HEq.rfl

end HodgeAtoms
