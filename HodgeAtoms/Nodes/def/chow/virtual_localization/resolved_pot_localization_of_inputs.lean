module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_truncated_virtual_class
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.localized_rankwise_top_chern_cap
public import HodgeAtoms.Nodes.Concepts.componentwise_truncated_virtual_class
public import HodgeAtoms.Nodes.Concepts.fixed_obstruction_weight_zero_morphism
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.is_descended_moving_coefficient
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_virtual_pullback
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_equivariant_inclusion_public.underlyingInclusion
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection
import HodgeAtoms.Nodes.«def».chow.virtual_localization.localized_cone_comparison
import HodgeAtoms.Nodes.«def».chow.virtual_localization.localized_rankwise_top_chern_cap.api
import HodgeAtoms.Nodes.«def».chow.localized_equivariant_chow_pushforward.api

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory MonObj Pseudofunctor.StrongTrans DirectSum

namespace HodgeAtoms

/-- The virtual localization formula for a resolved moving summand follows from three inputs:
concentration (surjectivity of the localized proper pushforward), invertibility of the rankwise
top Chern cap of the degree-zero bundle, and the localized cone comparison with a single degree -1
coefficient bundle. The bundle
and the cone identity are supplied as separate hypotheses (not packed into an existential),
because destructuring that existential forces Lean to unfold the large coefficient predicate. -/
theorem resolvedPotLocalization_of_inputs {k : Type} [Field k] {D : TorusObstructionFixedData k}
    (R : MovingBundleResolution D)
    (hconc : ∀ h : IsProperMorphismDMStacks D.fixed.isDM D.ambient.isDM
      (coherentActionUnderlyingMap (TauCeti.SplitTorus.groupScheme k (ULift (Fin 1)))
        D.fixed.stack D.fixed.action D.ambient.stack D.ambient.action D.equivariantInclusion),
      Function.Surjective
        (localizedEquivariantChowPushforward D.fixed D.ambient D.equivariantInclusion h))
    (hEuler : Function.Bijective (localizedRankwiseTopChernCap D.fixed
      (DescendedMovingBundle_spec R ▸ descendedMovingBundleChoice R).bundle))
    (N₁ : StackFiniteLocallyFreeModule (stackActionQuotient
      (TauCeti.SplitTorus.groupScheme k (ULift (Fin 1))) D.fixed.stack D.fixed.action).X)
    (hN₁ : IsDescendedMovingCoefficient R (-1) N₁)
    (hcone : ∀ x y, ComponentwiseTruncatedVirtualClass D.ambient D.torus.val D.isogeny D.action
        D.theory.presentation D.theory.phi D.theory.descent x →
        FixedTruncatedVirtualClass R y →
        localizedMovingVirtualPullback R (LocalizedEquivariantChow.tmul D.ambient 1 x) =
          localizedRankwiseTopChernCap D.fixed N₁
            (LocalizedEquivariantChow.tmul D.fixed 1 y)) :
    ∃ (e : LocalizedEquivariantChow D.fixed ≃ₗ[Localization (equivariantChowDenominators.{0} 1)]
        LocalizedEquivariantChow D.fixed)
      (h : IsProperMorphismDMStacks D.fixed.isDM D.ambient.isDM
        (coherentActionUnderlyingMap (TauCeti.SplitTorus.groupScheme k (ULift (Fin 1)))
          D.fixed.stack D.fixed.action D.ambient.stack D.ambient.action D.equivariantInclusion)),
      e.toLinearMap = localizedRankwiseTopChernCap D.fixed (DescendedMovingBundle_spec R ▸ descendedMovingBundleChoice R).bundle ∧
      ∃ N₁, IsDescendedMovingCoefficient R (-1) N₁ ∧
        ∀ x y, ComponentwiseTruncatedVirtualClass D.ambient D.torus.val D.isogeny D.action
        D.theory.presentation D.theory.phi D.theory.descent x →
          FixedTruncatedVirtualClass R y →
          LocalizedEquivariantChow.tmul D.ambient 1 x =
            localizedEquivariantChowPushforward D.fixed D.ambient D.equivariantInclusion h
              (e.symm (localizedRankwiseTopChernCap D.fixed N₁ (LocalizedEquivariantChow.tmul D.fixed 1 y))) := by
  have hself := movingPullbackSelfIntersection R
  have h := hself.1
  have hself2 := hself.2
  let f := localizedRankwiseTopChernCap D.fixed (DescendedMovingBundle_spec R ▸ descendedMovingBundleChoice R).bundle
  have hEuler' : Function.Bijective f := hEuler
  let e : LocalizedEquivariantChow D.fixed ≃ₗ[Localization (equivariantChowDenominators.{0} 1)]
      LocalizedEquivariantChow D.fixed := LinearEquiv.ofBijective f hEuler'
  have he : e.toLinearMap = localizedRankwiseTopChernCap D.fixed (DescendedMovingBundle_spec R ▸ descendedMovingBundleChoice R).bundle := by
    ext a
    rfl
  refine ⟨e, h, he, N₁, hN₁, ?_⟩
  intro x y hx hy
  obtain ⟨a, ha⟩ := hconc h (LocalizedEquivariantChow.tmul D.ambient 1 x)
  have hcap : f a = localizedRankwiseTopChernCap D.fixed N₁ (LocalizedEquivariantChow.tmul D.fixed 1 y) := by
    have h1 := hself2 a
    rw [ha] at h1
    rw [← h1]
    exact hcone x y hx hy
  rw [← ha]
  congr 1
  have hea : e a = f a := rfl
  rw [eq_comm, LinearEquiv.symm_apply_eq, hea]
  exact hcap.symm

end HodgeAtoms
