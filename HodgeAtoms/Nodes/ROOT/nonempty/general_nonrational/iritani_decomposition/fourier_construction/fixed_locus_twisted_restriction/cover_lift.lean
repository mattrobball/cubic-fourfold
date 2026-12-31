module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback
public import HodgeAtoms.Nodes.«def».chow.stack_rational_pushforward
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import StacksFrontier.AlgebraicGeometry.Morphisms.FiniteLocallyFreeOfRank
import HodgeAtoms.Nodes.Concepts.scheme_pullback_is_two_cartesian
import HodgeAtoms.Nodes.Concepts.dm_flat_pullback_iso_invariance
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback_comp
import HodgeAtoms.Nodes.«def».chow.trivial_action_mixed_stage_projection
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.base_change_transfer
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.is_representable_with_fst
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_restriction_bijective.rank_one.cartesian_finite
import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_chern_class.independence
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.flat_pullback_equiv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.boundary_virtual_compatibility.finite_representable_proper
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.nodal_virtual_class_finite_locally_free_push_pull
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_common_refinement
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.scheme_stack_map_preimage
import StacksFrontier.AlgebraicGeometry.FiniteLocallyFreeRank.BaseChange

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

local notation "S" => Spec (CommRingCat.of ℂ)

/-- A 2-Cartesian square over a finite locally free map of rank `d` of schemes
lifts flat pullbacks: pushing forward along the base-changed map after pulling
back along a flat map `ρ` that factors through the square equals `d` times the
pullback along the other projection. -/
theorem bigJFixed_cover_lift {M P G : StackOver S}
    (hM : IsSeparatedDMFiniteType M) (hP : IsSeparatedDMFiniteType P) (hG : IsSeparatedDMFiniteType G)
    {B C : Scheme.{0}} (g : B ⟶ C) [IsFinite g] [Flat g]
    (d : ℕ) (hg : Stacks.Morphisms.IsFiniteLocallyFreeOfRank g d)
    (b : StackInGroupoids.Hom M.X (schemeStack B))
    (p : StackInGroupoids.Hom P.X (schemeStack C))
    (f : StackOver.Hom M P) (hs : IsTwoCartesian b f.left (schemeStackMap g) p)
    (ρ : StackOver.Hom M G) (q : StackOver.Hom P G)
    (he : Nonempty ((show M.X.toSchPseudofunctor ⟶ G.X.toSchPseudofunctor from ρ.left) ≅ f.left.vcomp q.left))
    (n : ℕ) (hρ : IsFlatMorphismDMStacks ρ.left) (dρ : IsPureRelativeDimensionDMStacks ρ.left n)
    (hq : IsFlatMorphismDMStacks q.left) (dq : IsPureRelativeDimensionDMStacks q.left n) :
    ∃ hf : IsProperMorphismDMStacks hM hP f, ∀ (k : ℤ) (x : rationalChowGroup G.X k),
      chowProperPushforward ℂ (k + n) hM hP f hf (rationalChowFlatPullback hM hG ρ hρ n dρ k x) =
        (d : ℚ) • rationalChowFlatPullback hP hG q hq n dq k x := by
  obtain ⟨hfFlat, hfDim⟩ := isFlat_and_pure_of_isTwoCartesian_left hs
    (schemeStackMap_isFlatMorphismDMStacks (φ := g))
    (schemeStackMap_isPureRelativeDimensionDMStacks (φ := g) (n := 0))
  have hr : IsRepresentableWith (HoldsViaSome @IsFinite) f.left :=
    isRepresentableWith_fst_of_isTwoCartesian (isTwoCartesian_swap hs)
      (schemeMap_isRepresentableWith (P := @IsFinite) g inferInstance)
  have hf : IsProperMorphismDMStacks hM hP f :=
    isProperMorphismDMStacks_of_holdsViaSome_isFinite hM hP f hr
  have hfin : ∀ (U : Scheme.{0}) (t : StackInGroupoids.Hom (schemeStack U) P.X),
      ∃ (V : Scheme.{0}) (g' : V ⟶ U) (qV : StackInGroupoids.Hom (schemeStack V) M.X),
        Stacks.Morphisms.IsFiniteLocallyFreeOfRank g' d ∧
        IsTwoCartesian qV (schemeStackMap g') f.left t := by
    intro U t
    let φ : U ⟶ C := yoneda.preimage
      (homOfStrongTrans (X := yoneda.obj U) (Y := yoneda.obj C) (t.vcomp p))
    have hφ : schemeStackMap φ = t.vcomp p := schemeStackMap_preimage_homOfStrongTrans _
    have hpb := schemePullbackIsTwoCartesian (IsPullback.of_hasPullback g φ)
    obtain ⟨w, hw, _⟩ := exists_isTwoCartesian_of_paste hs (eqToIso hφ.symm) hpb
    exact ⟨Limits.pullback g φ, Limits.pullback.snd g φ, w,
      Stacks.Morphisms.IsFiniteLocallyFreeOfRank.of_isPullback
        (IsPullback.of_hasPullback g φ), hw⟩
  refine ⟨hf, fun k x => ?_⟩
  obtain ⟨hfgFlat, hfgDim, hcomp⟩ := rationalChowFlatPullback_comp hM hP hG f q hfFlat hq
    0 n hfDim dq k
  obtain ⟨e⟩ := he
  have hiso : rationalChowFlatPullback hM hG ρ hρ n dρ k x =
      rationalChowFlatPullback hM hG
        (Over.homMk (f.left ≫ q.left) (by rw [Category.assoc, Over.w q, Over.w f]))
        hfgFlat n hfgDim k x :=
    LinearMap.congr_fun (dmFlatPullbackIsoInvariance hM hG ρ _ e hρ hfgFlat n dρ hfgDim k) x
  have h1 : rationalChowFlatPullback hM hG ρ hρ n dρ k x =
      rationalChowReindex (show (k + (n : ℤ)) + ((0 : ℕ) : ℤ) = k + (n : ℤ) by omega)
        (rationalChowFlatPullback hM hP f hfFlat 0 hfDim (k + (n : ℤ))
          (rationalChowFlatPullback hP hG q hq n dq k x)) := by
    rw [hiso, ← hcomp x, rationalChowReindex_trans]
    exact (rationalChowReindex_rfl _).symm.trans (rationalChowReindex_eq_proof _ _ _)
  have hpp := chowProperPushforward_flatPullback_of_finiteLocallyFree hM hP f hf hfFlat hfDim
    d hfin (k + (n : ℤ)) (rationalChowFlatPullback hP hG q hq n dq k x)
  calc chowProperPushforward ℂ (k + n) hM hP f hf
        (rationalChowFlatPullback hM hG ρ hρ n dρ k x)
      = chowProperPushforward ℂ (k + n) hM hP f hf
          (rationalChowReindex (show (k + (n : ℤ)) + ((0 : ℕ) : ℤ) = k + (n : ℤ) by omega)
            (rationalChowFlatPullback hM hP f hfFlat 0 hfDim (k + (n : ℤ))
              (rationalChowFlatPullback hP hG q hq n dq k x))) := by rw [h1]
    _ = rationalChowReindex (show (k + (n : ℤ)) + ((0 : ℕ) : ℤ) = k + (n : ℤ) by omega)
          (chowProperPushforward ℂ ((k + (n : ℤ)) + ((0 : ℕ) : ℤ)) hM hP f hf
            (rationalChowFlatPullback hM hP f hfFlat 0 hfDim (k + (n : ℤ))
              (rationalChowFlatPullback hP hG q hq n dq k x))) :=
        chowProperPushforward_reindex hM hP f hf _ _
    _ = (d : ℚ) • rationalChowFlatPullback hP hG q hq n dq k x :=
        (rationalChowReindex_eq_proof _ _ _).trans hpp

end HodgeAtoms
