module

public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelCohomology.api
public import TauCeti.AlgebraicTopology.Cohomology.HomotopyInvariance

public section
open CategoryTheory
namespace HodgeAtoms

/-- Homotopy equivalences on the finite mixed spaces give a bijection on the
graded Borel cohomology rings. -/
theorem borelPullback_bijective_of_stageHomotopyEquiv
    (K : Type) [CommRing K] {X Y : Type} [TopologicalSpace X] [MulAction ℂˣ X]
    [ContinuousSMul ℂˣ X] [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
    (f : C(X,Y)) (hf : ∀ (t : ℂˣ) (x : X), f (t • x) = t • f x)
    (he : ∀ k, ∃ e : ContinuousMap.HomotopyEquiv (borelApproximation X k)
        (borelApproximation Y k), TopCat.ofHom e.toFun = borelApproximationMap f hf k) :
    Function.Bijective (borelCohomologyRingPullback (R := K) f hf) := by
  classical
  let C := ModuleCat.of K K
  have stage (k : ℕ) : IsIso (borelRestriction C f hf k) := by
    obtain ⟨e, eq⟩ := he k
    rw [borelRestriction_eq_singularCohomologyMap, ← eq]
    exact e.isIso_singularCohomologyMap C K C k
  let e := fun k => LinearEquiv.ofBijective (borelRestriction C f hf k).hom
    (by let _ := stage k; exact ConcreteCategory.bijective_of_isIso (borelRestriction C f hf k))
  have h (x : BorelCohomologyRing Y K) :
      borelCohomologyRingPullback (R := K) f hf x = DirectSum.congrLinearEquiv e x := by
    induction x using DirectSum.induction_on with
    | zero => rw [map_zero, map_zero]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | of i a =>
      rw [DirectSum.coe_congrLinearEquiv, DirectSum.lmap_of]
      exact borelCohomologyRingPullback_apply_of f hf i a
  have eq : (⇑(borelCohomologyRingPullback (R := K) f hf)) = ⇑(DirectSum.congrLinearEquiv e) :=
    funext h
  rw [eq]
  exact (DirectSum.congrLinearEquiv e).bijective

end HodgeAtoms
