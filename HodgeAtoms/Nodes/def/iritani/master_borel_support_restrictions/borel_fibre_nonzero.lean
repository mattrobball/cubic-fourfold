module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.borel_stage_restriction
public import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv_public.ordinaryToBorelCohomology
import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv_public.ordinaryToBorelCohomology.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelApproximationMap.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.finite_model_projection.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.finite_model_inclusion.api
import SymplecticGeometry.AlgebraicTopology.Cohomology.MapComp

public noncomputable section

open CategoryTheory

namespace HodgeAtoms

/-- Fibrewise nonvanishing on a fixed subspace detects fibrewise nonvanishing
in the finite models. The detecting map need not be an embedding. -/
theorem borel_fibre_nonzero_of_fixed_pullback
    {Y Z D : Type} [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
    [TopologicalSpace Z] [MulAction ℂˣ Z] [ContinuousSMul ℂˣ Z]
    [TopologicalSpace D] [MulAction ℂˣ D] [ContinuousSMul ℂˣ D]
    (hD : ∀ (t : ℂˣ) (x : D), t • x = x)
    (f : C(Y, Z)) (hf : ∀ (t : ℂˣ) (x : Y), f (t • x) = t • f x)
    (j : C(D, Y)) (hj : ∀ (t : ℂˣ) (x : D), j (t • x) = t • j x)
    {k N : ℕ} (hk : k < N) (c : borelRingFamily Y k)
    (p : (TopCat.of D).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k)
    (hc : borelCohomologyRingPullback (R := ℂ) j hj (DirectSum.of (borelRingFamily Y) k c) =
      ordinaryToBorelCohomology D hD (DirectSum.of _ k p))
    (hp : ∀ z : Z, TopCat.singularCohomologyMap
      (TopCat.ofHom (ContinuousMap.subtypeVal {x : D | f (j x) = z})) k p ≠ 0) :
    ∀ z : borelApproximation Z N, TopCat.singularCohomologyMap
      (TopCat.ofHom (ContinuousMap.subtypeVal
        {x : borelApproximation Y N | (borelApproximationMap f hf N).hom x = z})) k
          (borelStageComponent Y N k c) ≠ 0 := by
  let J := borelApproximationMap j hj N
  let P := finiteModelProjection D hD N
  let u := borelStageComponent Y N k c
  have hsmall : TopCat.singularCohomologyMap (borelApproximationMap j hj k) k c =
      TopCat.singularCohomologyMap (finiteModelProjection D hD k) k p := by
    apply DirectSum.of_injective (β := borelRingFamily D) k
    exact (borelCohomologyRingPullback_apply_of (R := ℂ) j hj k c).symm.trans
      (hc.trans (ordinaryToBorelCohomology_apply_of D hD k p))
  let I := finiteModelInclusion D k N hk.le
  let IY := finiteModelInclusion Y k N hk.le
  have hI : I ≫ P = finiteModelProjection D hD k := by
    ext x
    induction x using TauCeti.BalancedProduct.ind with
    | _ v y =>
      change finiteModelProjection D hD N (finiteModelInclusion D k N hk.le
        (TauCeti.BalancedProduct.mk ℂˣ v y)) = _
      rw [finiteModelInclusion_mk, finiteModelProjection_mk, finiteModelProjection_mk]
  have hY : TopCat.singularCohomologyMap IY k u = c := by
    unfold u
    rw [borelStageComponent_of_lt (not_le.mpr hk)]
    let e := LinearEquiv.ofBijective
      (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
        IY k).hom (finiteBorelCohomologyStability Y k N k hk.le (by omega))
    exact e.apply_symm_apply c
  have hlarge : TopCat.singularCohomologyMap J k u = TopCat.singularCohomologyMap P k p := by
    apply (finiteBorelCohomologyStability D k N k hk.le (by omega)).injective
    refine (TopCat.singularCohomologyMap_comp_apply I J k u).symm.trans ?_
    refine Eq.trans ?_ (TopCat.singularCohomologyMap_comp_apply I P k p)
    have hJ : I ≫ J = borelApproximationMap j hj k ≫ IY :=
      finiteModelInclusion_borelApproximationMap_comp j hj hk.le
    rw [hJ, hI, TopCat.singularCohomologyMap_comp_apply, hY, hsmall]
  intro z
  induction z using TauCeti.BalancedProduct.ind with
  | _ v z =>
    let A := {x : D | f (j x) = z}
    let B := {x : borelApproximation Y N | (borelApproximationMap f hf N).hom x =
      TauCeti.BalancedProduct.mk ℂˣ v z}
    let a := TopCat.ofHom (ContinuousMap.subtypeVal A)
    let b := TopCat.ofHom (ContinuousMap.subtypeVal B)
    let l : TopCat.of A ⟶ borelApproximation D N := TopCat.ofHom
      ⟨fun x => TauCeti.BalancedProduct.mk ℂˣ v x.val,
        continuous_quotient_mk'.comp (continuous_const.prodMk continuous_subtypeVal)⟩
    have hl : l ≫ P = a := by
      ext x
      exact finiteModelProjection_mk D hD N v x.val
    have hm (x : A) : J (l x) ∈ B := by
      change borelApproximationMap f hf N
        (borelApproximationMap j hj N (TauCeti.BalancedProduct.mk ℂˣ v x.val)) = _
      rw [borelApproximationMap_mk, borelApproximationMap_mk, show f (j x.val) = z from x.property]
    let m : TopCat.of A ⟶ TopCat.of B := TopCat.ofHom
      ⟨fun x => ⟨J (l x), hm x⟩, (J.hom.continuous.comp l.hom.continuous).subtype_mk hm⟩
    have hmb : l ≫ J = m ≫ b := by ext x; rfl
    intro hz
    change TopCat.singularCohomologyMap b k u = 0 at hz
    apply hp z
    change TopCat.singularCohomologyMap a k p = 0
    rw [← hl, TopCat.singularCohomologyMap_comp_apply, ← hlarge,
      ← TopCat.singularCohomologyMap_comp_apply, hmb, TopCat.singularCohomologyMap_comp_apply, hz]
    exact map_zero (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
      (M := ModuleCat.of ℂ ℂ) m k).hom

end HodgeAtoms
