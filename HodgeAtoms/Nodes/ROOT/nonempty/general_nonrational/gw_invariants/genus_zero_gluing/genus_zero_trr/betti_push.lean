module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_twisted_correlator.degree.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.correlator_perm
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.correlator_evaluation_public.schemePowerProjTop
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.cycle_fiber_integral.stabilization_pullback_evaluation_cycle_helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.evaluation_perm_public.schemePowerPerm.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting_private.helpers_0
import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback.api

public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.gysin_scheme_push
import StacksFrontier.AlgebraicGeometry.Chow.ProperPushforwardPrincipal.DimensionDropApplications

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry AlgebraicTopology
open AlgebraicTopology.Singular HodgeAtoms.Stack
open scoped DirectSum

namespace HodgeAtoms

/-- The total cycle pairing transports proper pushforward to pullback in every dimension. -/
@[blueprint "HodgeAtoms.trrBetti_push"]
theorem trrBetti_push
    (X : Over (Spec (.of ℂ))) [AlgebraicGeometry.IsIntegral X.left]
    [IsLocallyNoetherian X.left] [IsProjective X.hom]
    [LocallyOfFiniteType (X.left ↘ Spec (.of ℂ))]
    (Y : Over (Spec (.of ℂ))) [AlgebraicGeometry.IsIntegral Y.left]
    [IsLocallyNoetherian Y.left] [IsProjective Y.hom]
    [LocallyOfFiniteType (Y.left ↘ Spec (.of ℂ))]
    (p : X ⟶ Y) [IsProper p.left] (k : ℤ)
    (z : TensorProduct ℤ ℚ (Chow.ChowGroup X.left k))
    (a : OrdinaryCohomologyRing (ComplexPoint Y) ℚ) :
    totalMixedKroneckerPairing ℚ (TopCat.of (ComplexPoint Y)) a
        (projectiveCycleClassTotal Y k
          (LinearMap.lTensor ℚ (HodgeAtoms.Chow.ChowGroup.map ℂ p.left).toIntLinearMap z)) =
      totalMixedKroneckerPairing ℚ (TopCat.of (ComplexPoint X))
        (ordinaryCohomologyPullback ℚ (complexAnalytification.map p).hom a)
        (projectiveCycleClassTotal X k z) := by
  cases k with
  | negSucc d => rw [(projectiveCycleClassTotal_apply Y).2, (projectiveCycleClassTotal_apply X).2,
      map_zero, map_zero]
  | ofNat d =>
    let f : TopCat.of (ComplexPoint X) ⟶ TopCat.of (ComplexPoint Y) := complexAnalytification.map p
    have hd : (ordinaryCohomologyPullback ℚ f.hom a) (2 * d) =
        TopCat.singularCohomologyMap f (2 * d) (a (2 * d)) := by
      change ((ordinaryCohomologyPullback ℚ f.hom).toLinearMap a) (2 * d) = _
      rw [ordinaryCohomologyPullback_toLinearMap]
      rfl
    rw [(projectiveCycleClassTotal_apply Y).1, (projectiveCycleClassTotal_apply X).1,
      totalMixedKroneckerPairing_lof_snd]
    refine Eq.trans ?_ (totalMixedKroneckerPairing_lof_snd ℚ (TopCat.of (ComplexPoint X))
      (2 * d) (projectiveCycleClass X (d : ℤ) z)
      (ordinaryCohomologyPullback ℚ f.hom a)).symm
    change mixedKroneckerPairing ℚ _ (2 * d) (a (2 * d))
      (projectiveCycleClass Y (d : ℤ)
        (TensorProduct.map LinearMap.id (HodgeAtoms.Chow.ChowGroup.map ℂ p.left).toIntLinearMap z)) =
        mixedKroneckerPairing ℚ _ (2 * d) ((ordinaryCohomologyPullback ℚ f.hom a) (2 * d))
          (projectiveCycleClass X (d : ℤ) z)
    rw [hd]
    exact (congrArg (mixedKroneckerPairing ℚ (TopCat.of (ComplexPoint Y)) (2 * d) (a (2 * d)))
      (projectiveCycleClass_proper_pushforward X Y p d z)).trans
        (mixedKroneckerPairing_naturality ℚ f (2 * d) (a (2 * d))
          (projectiveCycleClass X (d : ℤ) z)).symm

open HodgeAtoms.Chow.StacksHomotopyBridge
open scoped TensorProduct

/-- The same projection identity on a Stacks Chow generator under the comparison
used by the cut operation. -/
@[blueprint "HodgeAtoms.trrBetti_push_stacks"]
theorem trrBetti_push_stacks
    (X : Over (Spec (.of ℂ))) [AlgebraicGeometry.IsIntegral X.left]
    [IsLocallyNoetherian X.left] [IsProjective X.hom]
    [LocallyOfFiniteType (X.left ↘ Spec (.of ℂ))]
    (Y : Over (Spec (.of ℂ))) [AlgebraicGeometry.IsIntegral Y.left]
    [IsLocallyNoetherian Y.left] [IsProjective Y.hom]
    [LocallyOfFiniteType (Y.left ↘ Spec (.of ℂ))]
    (p : X ⟶ Y) [IsProper p.left] (k : ℤ)
    (z : Stacks.Chow.chowGroup (Stacks.Chow.fieldChowSituation ℂ) X.hom k)
    (a : OrdinaryCohomologyRing (ComplexPoint Y) ℚ) :
    let C := Stacks.Chow.fieldChowSituation ℂ
    let push := Stacks.Chow.properChowPushforward C X.hom Y.hom p.left (Over.w p) k
      (Stacks.Chow.properPushforwardFactorsThroughRationalEquivalence C X.hom Y.hom p.left (Over.w p) k)
    totalMixedKroneckerPairing ℚ (TopCat.of (ComplexPoint Y)) a
        (projectiveCycleClassTotal Y k (1 ⊗ₜ[ℤ] (tauCeti_chowEquiv Y.hom k).symm (push z))) =
      totalMixedKroneckerPairing ℚ (TopCat.of (ComplexPoint X))
        (ordinaryCohomologyPullback ℚ (complexAnalytification.map p).hom a)
        (projectiveCycleClassTotal X k (1 ⊗ₜ[ℤ] (tauCeti_chowEquiv X.hom k).symm z)) := by
  intro C push
  have h : (tauCeti_chowEquiv Y.hom k).symm (push z) =
      HodgeAtoms.Chow.ChowGroup.map ℂ p.left ((tauCeti_chowEquiv X.hom k).symm z) := by
    apply (tauCeti_chowEquiv Y.hom k).injective
    rw [AddEquiv.apply_symm_apply, tauCeti_chowEquiv_map_proper p,
      AddEquiv.apply_symm_apply]
  rw [h, ← trrBetti_push X Y p]
  rfl

end HodgeAtoms
