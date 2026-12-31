module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelCohomology.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelApproximationMap.api

public section

open CategoryTheory

namespace HodgeAtoms

/-- Borel pullback along the identity continuous map is the identity. -/
theorem borelCohomologyRingPullback_id_apply {R : Type} [CommRing R] {Y : Type}
    [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
    (h : ∀ (t : ℂˣ) (y : Y), (ContinuousMap.id Y) (t • y) = t • (ContinuousMap.id Y) y)
    (x : BorelCohomologyRing Y R) :
    borelCohomologyRingPullback (R := R) (ContinuousMap.id Y) h x = x := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | of k a =>
      rw [← DirectSum.lof_eq_of R, borelCohomologyRingPullback_apply_of]
      have hmap : borelApproximationMap (ContinuousMap.id Y) h k = 𝟙 _ := by
        ext z
        induction z using TauCeti.BalancedProduct.ind with
        | h e y =>
            show borelApproximationMap (ContinuousMap.id Y) h k
                (TauCeti.BalancedProduct.mk ℂˣ e y) =
              TauCeti.BalancedProduct.mk ℂˣ e y
            rw [borelApproximationMap_mk]
            rfl
      have hrestr : (borelRestriction (ModuleCat.of R R) (ContinuousMap.id Y) h k).hom a = a := by
        rw [borelRestriction_eq_singularCohomologyMap, hmap, TopCat.singularCohomologyMap_id]
        rfl
      rw [hrestr, DirectSum.lof_eq_of]
  | add x y hx hy => rw [map_add, hx, hy]

/-- Borel pullback along a continuous map equal to the identity is the identity. -/
theorem borelCohomologyRingPullback_eq_id_apply {R : Type} [CommRing R] {Y : Type}
    [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
    (f : C(Y, Y)) (hf : ∀ (t : ℂˣ) (y : Y), f (t • y) = t • f y)
    (hid : ∀ (t : ℂˣ) (y : Y), (ContinuousMap.id Y) (t • y) = t • (ContinuousMap.id Y) y)
    (h : f = ContinuousMap.id Y) (x : BorelCohomologyRing Y R) :
    borelCohomologyRingPullback (R := R) f hf x = x := by
  subst h
  exact borelCohomologyRingPullback_id_apply hid x

end HodgeAtoms
