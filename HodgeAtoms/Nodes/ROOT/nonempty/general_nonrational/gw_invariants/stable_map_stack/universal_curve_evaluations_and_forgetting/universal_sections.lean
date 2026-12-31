module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.tautological_curve
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.universal_curve_public.projectionOver
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.universal_curve_public.universalPrestableCurve_2
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism_public.forgetfulMorphism
public import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift_strong_trans

@[expose] public noncomputable section

open CategoryTheory Bicategory Opposite AlgebraicGeometry Limits
open scoped Pseudofunctor.StrongTrans
open CategoricalPullback

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- Fibrewise graph of the `i`-th marking, pulled back along the general forgetful morphism.
On an object `ξ` the comma triple is `(ξ, (q ξ, xᵢ), 𝟙)`. -/
def universalSectionFunctor {S Y : Scheme.{0}} (sY : Y ⟶ S) (n : ℕ)
    (i : Fin n) (T : LocallyDiscrete (Over S)ᵒᵖ) :
    let M := (stableMapSlicePseudofunctor sY n).comp (catULift.{1})
    let q := forgetfulMorphism sY n
    let piUniv :=
      Pseudofunctor.StrongTrans.vcomp
        (liftStrongTrans.{1} ((universalPrestableCurve.{0} n).projectionOver S))
        (markedCurveStackLiftToFamilies n S)
    M.obj T ⥤ CategoricalPullback (q.app T).toFunctor (piUniv.app T).toFunctor := by
  let q := forgetfulMorphism sY n
  let piUniv :=
    Pseudofunctor.StrongTrans.vcomp
      (liftStrongTrans.{1} ((universalPrestableCurve.{0} n).projectionOver S))
      (markedCurveStackLiftToFamilies n S)
  let qT := (q.app T).toFunctor
  let shr := ShrinkHoms.functor.{0} ((markedCurveFamilies.{0} n).obj ⟨op T.as.unop.left⟩)
  let mark := MarkedCurveSections.markingFunctor n i T.as.unop.left
  exact (CatCommSqOver.toFunctorToCategoricalPullback qT (piUniv.app T).toFunctor _).obj
    { fst := 𝟭 _
      snd := qT ⋙ shr ⋙ mark ⋙ ULiftHom.up
      iso := NatIso.ofComponents (fun _ => Iso.refl _) (by
        intro X Y f
        change qT.map f ≫ 𝟙 _ = 𝟙 _ ≫ (ShrinkHoms.inverse _).map (shr.map (qT.map f))
        erw [shrinkHoms_inverse_map_functor_map]
        simp only [Category.comp_id, Category.id_comp]) }




end HodgeAtoms.Stack
