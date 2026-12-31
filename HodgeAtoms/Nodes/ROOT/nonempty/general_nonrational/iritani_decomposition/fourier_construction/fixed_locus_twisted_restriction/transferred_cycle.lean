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

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.finite_descent
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_eval.restriction_flat
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_restrict_action
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.mkStandardStablePair
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.standard_pair_charts
import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.concreteCoconeEval
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.finite_base
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.isogeny_bt.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cover_square

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
set_option quotPrecheck false in
local notation "qMap" W:max => stackActionQuotientForget T (W).stack (W).action

set_option backward.isDefEq.respectTransparency false in
/-- The mixed cycle of a class whose restriction is the pushforward of an
ordinary lift is computed on a finite cover of the prescribed stage. -/
theorem bigJFixed_transferred_cycle
    (ρ : T ⟶ T) (hρ : TauCeti.GroupScheme.IsIsogeny ρ)
    (X₀ : AffineEquivariantDMStack ℂ 1) (hX₀ : Nonempty (GeometricPoint X₀.toStackOver.X))
    (F : FppfSliceStack S) (hF : IsSeparatedDMFiniteType (StackOver.ofSlice F.val F.property.1 F.property.2))
    {desc : _} (hdesc : IsTorsorQuotientCoconeEvaluation (𝟙 T) F F
      (trivialCoherentAction (yonedaGrp.obj T) F.val) (𝟙 _) desc)
    (X : AffineEquivariantDMStack ℂ 1) (i : (trivialEquivariantDMStack F hF 1).action.action ⟶ X.action.action)
    (hi : IsProperMorphismDMStacks hF X.isDM
      (coherentActionUnderlyingMap T F (trivialEquivariantDMStack F hF 1).action X.stack X.action i))
    (hZ : Nonempty (GeometricPoint (StackOver.ofSlice F.val F.property.1 F.property.2).X)) (hX : Nonempty (GeometricPoint X.toStackOver.X))
    (j : ℤ) (x : rationalChowGroup (StackOver.ofSlice F.val F.property.1 F.property.2).X j)
    (hres : X₀.restrictGroup ρ = X) (w : EquivariantChowGroup X₀ j)
    (hw : HEq (equivariantChowHomologicalRestriction ρ X₀ j w)
      (equivariantChowPushforward (trivialEquivariantDMStack F hF 1) X i hi j
        (trivialEquivariantChowLift 1 F hF hdesc j x)))
    (s : ℕ) (hc : X₀.toStackOver.chowDimension - j < ((s+1 : ℕ) : ℤ))
    (hc' : X.toStackOver.chowDimension - j < ((s+1 : ℕ) : ℤ))
    (hcF : (StackOver.ofSlice F.val F.property.1 F.property.2).chowDimension - j < ((s+1 : ℕ) : ℤ)) :
    let a₀ := mkStandardStablePair (k := ℂ) (r := 1) j X₀.toStackOver.chowDimension (s+1) hc
    let W := a₀.mixed (qMap X₀)
    let hW := (X₀.comparisons j).mixedDM a₀
    ∃ (a : EdidinGrahamStablePair (K := ℂ) 1 j X.toStackOver.chowDimension)
      (hs : (StackOver.ofSlice F.val F.property.1 F.property.2).chowDimension - j < (a.codim : ℤ))
      (hr : 1 ≤ a.pair.dimension),
    let b : EdidinGrahamStablePair (K := ℂ) 1 j (StackOver.ofSlice F.val F.property.1 F.property.2).chowDimension :=
      ⟨a.codim, hs, a.pair, a.classifying, a.classifies⟩
    let H := equivariantChow_mixedFunctoriality a.pair a.classifying a.classifies
      F X.stack (trivialEquivariantDMStack F hF 1).action X.action hF X.isDM i
    let M := a.mixed (stackActionQuotientForget T X.stack X.action)
    let f := stackActionMixedQuotientMapAlong T F (trivialEquivariantDMStack F hF 1).action a.classifying X.stack X.action i
    let k := j + (a.pair.dimension : ℤ) - 1
    ∃ (g : a.pair.quotient ⟶ a₀.pair.quotient) (d : ℕ) (q : StackOver.Hom M W)
      (hq : IsProperMorphismDMStacks H.2.1 hW q)
      (z : rationalChowGroup W.X k),
      a.pair.dimension = s+1 ∧ Nonempty (a.pair.quotient ≅ a₀.pair.quotient) ∧
      IsFinite g.left ∧ Flat g.left ∧ 0 < d ∧ Stacks.Morphisms.IsFiniteLocallyFreeOfRank g.left d ∧
      IsTwoCartesian (StackOver.twoFibreProductSnd (qMap X) a.classifying).left q.left
        (schemeStackMap g.left) (StackOver.twoFibreProductSnd (qMap X₀) a₀.classifying).left ∧
      (∃ (c : X₀.action.action ⟶ (trivialCoherentAction (yonedaGrp.obj T)
          (stackActionQuotientSliceStack T X₀.stack X₀.action).val).action)
        (D : StackOver.Hom (stackActionQuotient T X.stack X.action)
          (stackActionQuotient T X₀.stack X₀.action)),
        IsTorsorQuotientCoconeEvaluationId T X₀.stack
          (stackActionQuotientSliceStack T X₀.stack X₀.action) X₀.action c (𝟙 _) ∧
        HEq (stackActionQuotientChangeGroupMap T ρ X₀.stack X₀.action c) D ∧
        Nonempty ((q.left ≫ (a₀.toQuotient (qMap X₀)).left :
          M.X.toSchPseudofunctor ⟶ (stackActionQuotient T X₀.stack X₀.action).X.toSchPseudofunctor) ≅
          (a.toQuotient (qMap X)).left ≫ D.left)) ∧
      HEq (equivariantChowEval X₀ j hX₀ a₀ w) z ∧
    (d : ℚ) • z = chowProperPushforward ℂ k H.2.1 hW q hq
      (chowProperPushforward ℂ k H.1 H.2.1 f (H.2.2.2.1 H.1 H.2.1 hi)
        (rationalChowReindex (by dsimp only [k, b]; omega)
          (rationalChowFlatPullback H.1 hF (trivialActionMixedProjection 1 F hdesc b)
            (trivialActionMixedStageProjection 1 F hF hdesc b).2.1 (b.pair.dimension-1)
            (trivialActionMixedStageProjection 1 F hF hdesc b).2.2.1 j x))) := by
  subst X
  intro a₀ W hW
  let Y := X₀.restrictGroup ρ
  obtain ⟨m, hm⟩ := changeGroupMap_classifying_cartesian ρ
  obtain ⟨c, hcc⟩ := exists_identityEvaluationCocone_concrete T X₀.stack X₀.action
  obtain ⟨a, g, hcod, hdim, hbase, ⟨e⟩, hgf, hgl, d, hd, hg⟩ :=
    bigJFixed_finite_base ρ hρ m hm s j _ j _ hc hc'
  let D := stackActionQuotientChangeGroupMap T ρ X₀.stack X₀.action c
  obtain ⟨q, hsq, cell, hq, hf, hq0, hfin⟩ :=
    bigJFixed_cover_square Y X₀ D m (hm X₀ c hcc) j a a₀ g d hg e
  have hdim' : a.pair.dimension = s+1 :=
    hdim.trans (mkStandardStablePair_rankOne_dimension _ _ _ _)
  have hs : (StackOver.ofSlice F.val F.property.1 F.property.2).chowDimension - j <
      (a.codim : ℤ) := by rw [hcod]; exact hcF
  have hr : 1 ≤ a.pair.dimension := by omega
  refine ⟨a, hs, hr, ?_⟩
  intro b H M f k
  have hflat := equivariantChowRestriction_eval_flat ρ X₀ c hcc j hX₀ hX a a₀ q hf 0 hq0
    (by simpa using hdim.symm) cell w
  rw [eq_of_heq hw] at hflat
  have hshift : j + (a₀.pair.dimension : ℤ) - ((1 : ℕ) : ℤ) = k := by
    dsimp only [k]
    rw [hdim]
    rfl
  have transfer (l : ℤ) (u : rationalChowGroup W.X l) (hl : l = k)
      (v : rationalChowGroup M.X k)
      (he : HEq v (rationalChowFlatPullback H.2.1 hW q hf 0 hq0 l u)) :
      ∃ z : rationalChowGroup W.X k, HEq u z ∧
        rationalChowReindex (Int.add_zero k) (rationalChowFlatPullback H.2.1 hW q hf 0 hq0 k z) = v := by
    subst l
    refine ⟨u, HEq.rfl, ?_⟩
    have hrx (m : ℤ) (h : m = k) (x : rationalChowGroup M.X m) :
        HEq (rationalChowReindex h x) x := by
      subst m
      rw [rationalChowReindex_rfl]
    exact eq_of_heq ((hrx _ _ _).trans he.symm)
  obtain ⟨z, hz, hval⟩ := transfer _ (equivariantChowEval X₀ j hX₀ a₀ w) hshift _ hflat
  exact ⟨g, d, q, hq, z, hdim', hbase, hgf, hgl, hd, hg, hsq, ⟨c, D, hcc, HEq.rfl, cell⟩, hz,
    bigJFixed_finite_descent F hF hdesc Y i hi hZ hX j x a hs hr W hW q hq hf hq0 d hfin z hval⟩

end HodgeAtoms
