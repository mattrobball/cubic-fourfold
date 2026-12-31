module

public import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv_public.ordinaryToBorelCohomology.api
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelCohomology.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.initial_hodge_invariance.mirror_maps_fixed.base_mirror_origin_fixed.support_gysin_infinity_eval_aux
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.cohomology_parity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.tau_ceti_poincare_pairing.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.api
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.restricted_product.complex_betti_transport_public.complexBettiCompare
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting_private.helpers_0

public section
open AlgebraicGeometry CategoryTheory AlgebraicTopology.Singular
namespace HodgeAtoms
open QRR
set_option backward.isDefEq.respectTransparency false

/-- Pulling back an ordinary insertion between trivial actions agrees with
the degreewise singular pullback. -/
theorem bigJFixed_ordinary_pull {A F : Type} [TopologicalSpace A] [TopologicalSpace F]
    [MulAction ℂˣ A] [ContinuousSMul ℂˣ A] [MulAction ℂˣ F] [ContinuousSMul ℂˣ F]
    (ta : ∀ (t : ℂˣ) (v : A), t • v = v) (tf : ∀ (t : ℂˣ) (v : F), t • v = v)
    (r : C(A,F)) (hr : ∀ (t : ℂˣ) (v : A), r (t • v) = t • r v)
    (x : OrdinaryCohomologyRing F ℂ) :
    borelCohomologyRingPullback (R := ℂ) r hr (ordinaryToBorelCohomology F tf x) =
      ordinaryToBorelCohomology A ta (DirectSum.lmap (fun n =>
        (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
          (M := ModuleCat.of ℂ ℂ) (TopCat.ofHom r) n).hom) x) := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | of n a =>
    rw [DirectSum.lmap_of, ordinaryToBorelCohomology_apply_of,
      ordinaryToBorelCohomology_apply_of]
    refine (borelCohomologyRingPullback_apply_of (R := ℂ) r hr n _).trans ?_
    rw [borelRestriction_eq_singularCohomologyMap]
    have he : borelApproximationMap r hr n ≫ finiteModelProjection F tf n =
        finiteModelProjection A ta n ≫ TopCat.ofHom r := by
      ext v
      exact finiteModelProjection_borelApproximationMap_apply ta tf r hr n v
    have hm := congrArg (fun f => TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ)
      (k := ℂ) (M := ModuleCat.of ℂ ℂ) f n) he
    rw [TopCat.singularCohomologyMap_comp, TopCat.singularCohomologyMap_comp] at hm
    exact congrArg (DirectSum.of (fun q => (borelCohomology (ModuleCat.of ℂ ℂ) A q : Type)) n)
      (ConcreteCategory.congr_hom hm a)

/-- A rational homology class mapping to the fundamental class integrates
pulled-back insertions against the ordinary cohomology form. -/
theorem bigJFixed_fundamental_pairing (F : SmoothProjectiveComplexVariety)
    {A : TopCat.{0}} (r : A ⟶ TopCat.of (ComplexPoint F.over)) :
    let n := TopologicalSpace.dim F.over.left
    ∀ (z : Homology ℚ A (2*n)), homologyMap ℚ (2*n) r z = rationalFundamentalClass n F.over →
    ∀ x : CohomologyRing F,
      mixedKroneckerPairing ℂ A (2*n) (TopCat.singularCohomologyMap r (2*n) (x (2*n))) z =
        cohomologyForm F x := by
  intro n z hz x
  rw [mixedKroneckerPairing_naturality, hz]
  have eq : cohomologyForm F x = tauCetiPoincarePairing n F.over (1 : CohomologyRing F) x :=
    by rw [← cohomologyForm_mul, one_mul]
  rw [eq, tauCetiPoincarePairing_apply, one_mul, integration_eq_mixedKroneckerPairing,
    DirectSum.lmap_apply]
  have h := (cochainModelComparison ℂ (TopCat.of (ComplexPoint F.over)) (2*n)).inv_hom_id
  exact congrArg (fun a => mixedKroneckerPairing ℂ _ _ a (rationalFundamentalClass n F.over))
    (ConcreteCategory.congr_hom h (x (2*n))).symm

end HodgeAtoms
