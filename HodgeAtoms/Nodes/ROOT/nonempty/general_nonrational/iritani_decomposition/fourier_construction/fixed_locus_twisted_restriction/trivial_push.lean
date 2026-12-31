module
import HodgeAtoms.Nodes.«def».chow.trivial_action_mixed_stage_projection.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.trivial_square
public import HodgeAtoms.Nodes.«def».chow.localized_equivariant_chow_pushforward.api
public import HodgeAtoms.Nodes.Concepts.localized_homogeneous_chow_class.api
import HodgeAtoms.Nodes.Concepts.cb7e60ecb3a37d9e66566772.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_pushforward_public.equivariantChowPushforward.api
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.flat_proper_base_change_square
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.flat_pullback_equiv
import HodgeAtoms.Nodes.«def».chow.stack_points_empty_of_no_geometric_point
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.standard_pair_dimension.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.rational_stack_chow_empty
public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory MonObj Pseudofunctor.StrongTrans
namespace HodgeAtoms
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
local notation "SpecC" => Spec (CommRingCat.of ℂ)
variable {r : ℕ}
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r))
local notation "Base(" F ")" => StackOver.ofSlice (F).val (F).property.1 (F).property.2

/-- The localized homogeneous lift for a trivial torus action commutes with proper pushforward along maps compatible with the two quotient projections. -/
theorem bigJFixed_trivial_push
    (F : FppfSliceStack SpecC) (hF : IsSeparatedDMFiniteType (Base(F)))
    (G : FppfSliceStack SpecC) (hg : IsSeparatedDMFiniteType (Base(G)))
    {d : _} (hd : IsTorsorQuotientCoconeEvaluation (𝟙 T) G G
      (trivialCoherentAction (yonedaGrp.obj T) G.val) (𝟙 _) d)
    {dF : _} (hdF : IsTorsorQuotientCoconeEvaluation (𝟙 T) F F
      (trivialCoherentAction (yonedaGrp.obj T) F.val) (𝟙 _) dF) :
    let X := trivialEquivariantDMStack G hg r
    let Z := trivialEquivariantDMStack F hF r
    let q := (trivialActionQuotientProjection T G d hd).left
    let π := (trivialActionQuotientProjection T F dF hdF).left
    ∀ (f : X.action.action ⟶ Z.action.action) (g : StackOver.Hom (Base(G)) (Base(F))),
    @Iso _ Pseudofunctor.StrongTrans.homCategory (q.vcomp g.left)
      ((equivariantQuotientMap X Z f).vcomp π) →
    ∀ (hf : IsProperMorphismDMStacks X.isDM Z.isDM
        (coherentActionUnderlyingMap T X.stack X.action Z.stack Z.action f))
      (proper : IsProperMorphismDMStacks hg hF g) (n : ℤ) (x : rationalChowGroup (Base(G)).X n),
      localizedEquivariantChowPushforward X Z f hf
        (localizedHomogeneousChowClass X n (trivialEquivariantChowLift r G hg hd n x)) =
      localizedHomogeneousChowClass Z n (trivialEquivariantChowLift r F hF hdF n
        (chowProperPushforward ℂ n hg hF g proper x)) := by
  intro X Z q π f g e hf proper n x
  rw [localizedHomogeneousChowClass_eq, localizedHomogeneousChowClass_eq,
    localizedEquivariantChowPushforward_tmul, equivariantChowTotalMap_lof]
  apply congrArg (fun y => LocalizedEquivariantChow.tmul Z 1
    (DirectSum.lof ℚ ℤ (fun i => EquivariantChowGroup Z i) n y))
  by_cases hX : Nonempty (GeometricPoint X.toStackOver.X)
  case neg =>
    have := stackPoints_isEmpty_of_not_nonempty_geometricPoint (Base(G)).X hX
    have := rationalChowGroup_subsingleton_of_isEmpty (Base(G)).X n
    rw [Subsingleton.elim x 0, map_zero, map_zero, map_zero, map_zero]
  have hZ : Nonempty (GeometricPoint Z.toStackOver.X) :=
    ⟨⟨hX.some.K, hX.some.point.vcomp g.left⟩⟩
  let v := max X.toStackOver.chowDimension Z.toStackOver.chowDimension
  let a := mkStandardStablePair (k := ℂ) (r := r) n v (v - n + 1).toNat (by omega)
  have hr : r ≤ a.pair.dimension := by
    unfold a
    rw [mkStandardStablePair_dimension]
    exact Nat.le_mul_of_pos_right r (by omega)
  have ha := a.stableRange
  unfold v at ha
  have hx : X.toStackOver.chowDimension - n < (a.codim : ℤ) := by omega
  have hz : Z.toStackOver.chowDimension - n < (a.codim : ℤ) := by omega
  let b : EdidinGrahamStablePair (K := ℂ) r n X.toStackOver.chowDimension :=
    ⟨a.codim, hx, a.pair, a.classifying, a.classifies⟩
  let c : EdidinGrahamStablePair (K := ℂ) r n Z.toStackOver.chowDimension :=
    ⟨a.codim, hz, a.pair, a.classifying, a.classifies⟩
  let H := equivariantChow_mixedFunctoriality a.pair a.classifying a.classifies
    X.stack Z.stack X.action Z.action X.isDM Z.isDM f
  let m := stackActionMixedQuotientMapAlong T X.stack X.action a.classifying Z.stack Z.action f
  have hm := H.2.2.2.1 H.1 H.2.1 hf
  apply (equivariantChowEval Z n hZ c).injective
  rw [equivariantChowPushforward_atAnyStablePair X Z f hf n hX hZ b hz]
  refine (equivariantChowPushforwardAtStablePair_eval X Z f hf n hX hZ b hz
    H.1 H.2.1 hm _).trans ?_
  refine (congrArg (chowProperPushforward ℂ _ H.1 H.2.1 m hm)
    (trivialEquivariantChowLift_eval_flat r G hg hd n hX b hr x)).trans ?_
  refine Eq.trans ?_ (trivialEquivariantChowLift_eval_flat r F hF hdF n hZ c hr _).symm
  let p := trivialActionMixedProjection r G hd b
  let p' := trivialActionMixedProjection r F hdF c
  have l := trivialActionMixedStageProjection r G hg hd b
  have l' := trivialActionMixedStageProjection r F hF hdF c
  have sq : IsTwoCartesian p.left m.left g.left p'.left := by
    have hs := bigJFixed_trivial_square F hF G hg hd hdF f g e a
    unfold p p'
    rw [trivialActionMixedProjection_left, trivialActionMixedProjection_left] at hs ⊢
    exact hs
  have hbc := chowProperPushforward_flatPullback_of_isTwoCartesian hg hF H.2.1 H.1 g proper
    p' l'.2.1 (a.pair.dimension - r) l'.2.2.1 p l.2.1 l.2.2.1 m hm sq n
  have hdeg : n + ((a.pair.dimension - r : ℕ) : ℤ) = n + a.pair.dimension - r := by omega
  exact (chowProperPushforward_reindex H.1 H.2.1 m hm hdeg _).trans
    (congrArg (rationalChowReindex hdeg) (DFunLike.congr_fun hbc x).symm)
end HodgeAtoms
