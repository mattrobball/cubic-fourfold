module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.cycle_fiber_integral.proper_dm_stack_chow_smooth_projective_generators
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.generator_push
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.coarse_pairing_cap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.first_chern_chow_operation_iter_iso_congr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.first_chern_chow_operation_iter_proper_pushforward
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks_public.isInvertible_rationalSectionPullbackTarget
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.flat_pullback_equiv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack

namespace HodgeAtoms

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Rep(" U ")" => (StackOver.mk (schemeStack (Over.left U)) (schemeStackMap (Over.hom U)) : StackOver S)

/-- Two linear evaluations of a rational cycle coincide if they agree on
proper pushforwards from smooth projective schemes of the cycle dimension. -/
theorem bigJFixed_cycle_ext {M : StackOver S} (hM : IsSeparatedDMFiniteType M)
    (hp : dmFiniteTypeProperStacks.IsProperStack M) (t : ℕ)
    (v w : rationalChowGroup M.X (t : ℤ) →ₗ[ℚ] ℂ)
    (h : ∀ (Z : Over S) [AlgebraicGeometry.IsIntegral Z.left] [IsLocallyNoetherian Z.left]
      [IsProjective Z.hom] [SmoothOfRelativeDimension t Z.hom]
      (u : StackOver.Hom Rep(Z) M) (hu : IsProperMorphismDMStacks (schemeStackOver_dm_ft Z) hM u)
      (x : rationalChowGroup Rep(Z).X (t : ℤ)),
      v (chowProperPushforward ℂ t (schemeStackOver_dm_ft Z) hM u hu x) =
        w (chowProperPushforward ℂ t (schemeStackOver_dm_ft Z) hM u hu x)) :
    v = w := by
  apply LinearMap.ext
  intro a
  obtain ⟨n, c, Z, hI, hN, hP, hS, f, x, -, rfl⟩ :=
    properDMStackChow_smoothProjective_generators M hM hp t a
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  let := hI i
  let := hN i
  let := hP i
  let := hS i
  rw [map_smul, map_smul]
  exact congrArg (c i • ·) (h (Z i) (f i)
    (properDMStack_hom_isProper (schemeStackOver_dm_ft (Z i)) hM
      (schemeStackOver_isProper (Z i)) (f i)) (x i))

/-- Move a reindexed iterated first Chern cap through a proper map, allowing
the chosen source line to be specified up to isomorphism. -/
theorem bigJFixed_cap_push {Z M : StackOver S}
    (hZ : IsSeparatedDMFiniteType Z) (hM : IsSeparatedDMFiniteType M)
    (u : StackOver.Hom Z M) (hu : IsProperMorphismDMStacks hZ hM u)
    (B : SheafOfModules.{1} (structureSheaf Z.X.toSchPseudofunctor))
    (N : SheafOfModules.{1} (structureSheaf M.X.toSchPseudofunctor))
    [TauCeti.SheafOfModules.IsInvertible (R := structureSheaf Z.X.toSchPseudofunctor) B]
    [hN : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf M.X.toSchPseudofunctor) N]
    (iso : B ≅ rationalSectionPullbackTarget u.left hZ.1 hM.1 N)
    (m k : ℤ) (j : ℕ) (hk : m - j = k) (x : rationalChowGroup Z.X m) :
    chowProperPushforward ℂ k hZ hM u hu
      (rationalChowReindex hk (firstChernChowOperationIter Z hZ B j m x)) =
    rationalChowReindex hk (firstChernChowOperationIter M hM N j m
      (chowProperPushforward ℂ m hZ hM u hu x)) := by
  let hpb := isInvertible_rationalSectionPullbackTarget u.left hZ.1 hM.1 N hN
  rw [chowProperPushforward_reindex hZ hM u hu,
    @firstChernChowOperationIter_iso_congr ℂ _ Z hZ B _ _ hpb iso j m,
    firstChernChowOperationIter_properPushforward hZ hM u hu N j m x]

end HodgeAtoms
