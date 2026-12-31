module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».trivial_action_euler
public import HodgeAtoms.Nodes.change.localized_trivial_action_betti_generation.base.api
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_pushforward
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.nodal_virtual_class_finite_locally_free_push_pull
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_pushforward_public.equivariantChowPushforward.api
import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex.api
import HodgeAtoms.Nodes.«def».chow.trivial_action_mixed_stage_projection.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.flat_pullback_equiv

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
set_option backward.isDefEq.respectTransparency false in
/-- If the pullback of a cycle to a finite locally free cover is the
mixed evaluation of a proper pushforward of a trivial lift, its degree
multiple is the double proper pushforward of the ordinary flat lift. -/
theorem bigJFixed_finite_descent
    (F : FppfSliceStack S) (hF : IsSeparatedDMFiniteType (StackOver.ofSlice F.val F.property.1 F.property.2))
    {desc : _} (hdesc : IsTorsorQuotientCoconeEvaluation (𝟙 T) F F
      (trivialCoherentAction (yonedaGrp.obj T) F.val) (𝟙 _) desc)
    (X : AffineEquivariantDMStack ℂ 1) (i : (trivialEquivariantDMStack F hF 1).action.action ⟶ X.action.action)
    (hi : IsProperMorphismDMStacks hF X.isDM
      (coherentActionUnderlyingMap T F (trivialEquivariantDMStack F hF 1).action X.stack X.action i))
    (hZ : Nonempty (GeometricPoint (StackOver.ofSlice F.val F.property.1 F.property.2).X)) (hX : Nonempty (GeometricPoint X.toStackOver.X))
    (j : ℤ) (x : rationalChowGroup (StackOver.ofSlice F.val F.property.1 F.property.2).X j)
    (a : EdidinGrahamStablePair (K := ℂ) 1 j X.toStackOver.chowDimension)
    (hs : (StackOver.ofSlice F.val F.property.1 F.property.2).chowDimension - j < (a.codim : ℤ)) (hr : 1 ≤ a.pair.dimension) :
    let b : EdidinGrahamStablePair (K := ℂ) 1 j (StackOver.ofSlice F.val F.property.1 F.property.2).chowDimension :=
      ⟨a.codim, hs, a.pair, a.classifying, a.classifies⟩
    let H := equivariantChow_mixedFunctoriality a.pair a.classifying a.classifies
      F X.stack (trivialEquivariantDMStack F hF 1).action X.action hF X.isDM i
    let M := a.mixed (stackActionQuotientForget T X.stack X.action)
    let f := stackActionMixedQuotientMapAlong T F (trivialEquivariantDMStack F hF 1).action a.classifying X.stack X.action i
    let k := j + (a.pair.dimension : ℤ) - 1
    ∀ (W : StackOver S) (hW : IsSeparatedDMFiniteType W)
      (q : StackOver.Hom M W) (hq : IsProperMorphismDMStacks H.2.1 hW q)
      (hf : IsFlatMorphismDMStacks q.left) (hd : IsPureRelativeDimensionDMStacks q.left 0)
      (d : ℕ),
    (∀ (U : Scheme.{0}) (t : StackInGroupoids.Hom (schemeStack U) W.X),
      ∃ (V : Scheme.{0}) (g : V ⟶ U) (qV : StackInGroupoids.Hom (schemeStack V) M.X),
        Stacks.Morphisms.IsFiniteLocallyFreeOfRank g d ∧
        IsTwoCartesian qV (schemeStackMap g) q.left t) →
    ∀ z : rationalChowGroup W.X k,
    rationalChowReindex (Int.add_zero k) (rationalChowFlatPullback H.2.1 hW q hf 0 hd k z) =
      equivariantChowEval X j hX a (equivariantChowPushforward (trivialEquivariantDMStack F hF 1) X i hi j
        (trivialEquivariantChowLift 1 F hF hdesc j x)) →
    (d : ℚ) • z = chowProperPushforward ℂ k H.2.1 hW q hq
      (chowProperPushforward ℂ k H.1 H.2.1 f (H.2.2.2.1 H.1 H.2.1 hi)
        (rationalChowReindex (by dsimp only [k, b]; omega)
          (rationalChowFlatPullback H.1 hF (trivialActionMixedProjection 1 F hdesc b)
            (trivialActionMixedStageProjection 1 F hF hdesc b).2.1 (b.pair.dimension-1)
            (trivialActionMixedStageProjection 1 F hF hdesc b).2.2.1 j x))) := by
  intro b H M f k W hW q hq hf hd d hfin z he
  rw [← chowProperPushforward_flatPullback_of_finiteLocallyFree H.2.1 hW q hq hf hd d hfin k z]
  refine (chowProperPushforward_reindex H.2.1 hW q hq (Int.add_zero k)
    (rationalChowFlatPullback H.2.1 hW q hf 0 hd k z)).symm.trans ?_
  rw [he]
  apply congrArg (chowProperPushforward ℂ k H.2.1 hW q hq)
  rw [equivariantChowPushforward_atAnyStablePair (trivialEquivariantDMStack F hF 1) X i hi j hZ hX b a.stableRange]
  refine (equivariantChowPushforwardAtStablePair_eval (trivialEquivariantDMStack F hF 1) X i hi j hZ hX b a.stableRange
    H.1 H.2.1 (H.2.2.2.1 H.1 H.2.1 hi) _).trans ?_
  exact congrArg (chowProperPushforward ℂ k H.1 H.2.1 f (H.2.2.2.1 H.1 H.2.1 hi))
    (trivialEquivariantChowLift_eval_flat 1 F hF hdesc j hZ b hr x)

end HodgeAtoms
