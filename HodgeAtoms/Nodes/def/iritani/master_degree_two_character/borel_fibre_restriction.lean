module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_borel_restriction_public.masterFixedInclusion_equivariant
public import HodgeAtoms.Nodes.«def».iritani.borel_component_restriction
public import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv_public.ordinaryToBorelCohomology.api
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_numerical_group.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.initial_hodge_invariance.mirror_maps_fixed.base_mirror_origin_fixed.borel_eval_helpers
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.divisor_directions.child1_lam_weight_fibre
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelCohomology.api
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLambda.api.api
public import TauCeti.AlgebraicTopology.Cohomology.Basic

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj

namespace HodgeAtoms

/-- A degree-two Borel class that restricts to an ordinary class plus a multiple of `λ` on a
fixed locus agrees, after pullback along the Borel fibre inclusion, with that ordinary class. -/
theorem masterBorelFibre_restriction_eq
    {F Y : Type} [TopologicalSpace F] [MulAction ℂˣ F] [ContinuousSMul ℂˣ F]
    [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
    (htriv : ∀ (t : ℂˣ) (x : F), t • x = x)
    (j : C(F, Y)) (hj : ∀ (t : ℂˣ) (x : F), j (t • x) = t • j x)
    (ξ : borelCohomology (ModuleCat.of ℂ ℂ) Y 2)
    (x : (TopCat.of F).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2) (c : ℂ)
    (hξ : DirectSum.of (fun k : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) F k : Type)) 2
        ((borelRestriction (ModuleCat.of ℂ ℂ) j hj 2).hom ξ) =
      ordinaryToBorelCohomology F htriv (DirectSum.of (fun k : ℕ =>
        ((TopCat.of F).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k : Type)) 2 x) +
        c • borelLambda F ℂ) :
    (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
      (TopCat.ofHom j ≫ borelFibreInclusion Y 2) 2).hom ξ = x := by
  classical
  -- Apply the second-degree component to the degree-two restriction identity.
  have hcomp := congrArg (DirectSum.component ℂ ℕ
    (fun k : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) F k : Type)) 2) hξ
  have hleft : DirectSum.component ℂ ℕ
      (fun k : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) F k : Type)) 2
      (DirectSum.of (fun k : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) F k : Type)) 2
        ((borelRestriction (ModuleCat.of ℂ ℂ) j hj 2).hom ξ)) =
      (borelRestriction (ModuleCat.of ℂ ℂ) j hj 2).hom ξ := rfl
  have hord : DirectSum.component ℂ ℕ
      (fun k : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) F k : Type)) 2
      (ordinaryToBorelCohomology F htriv (DirectSum.of (fun k : ℕ =>
        ((TopCat.of F).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k : Type)) 2 x)) =
      (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
        (finiteModelProjection F htriv 2) 2).hom x := by
    rw [ordinaryToBorelCohomology_apply_of F htriv 2 x]
    rfl
  have hres : (borelRestriction (ModuleCat.of ℂ ℂ) j hj 2).hom ξ =
      DirectSum.component ℂ ℕ
        (fun k : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) F k : Type)) 2
        (ordinaryToBorelCohomology F htriv (DirectSum.of (fun k : ℕ =>
          ((TopCat.of F).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k : Type)) 2 x)) +
        c • DirectSum.component ℂ ℕ
          (fun k : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) F k : Type)) 2
          (borelLambda F ℂ) := by
    rw [hleft] at hcomp
    rw [map_add, map_smul] at hcomp
    exact hcomp
  -- Pull the restriction back along the fibre inclusion of `F`.
  rw [← borelFibreInclusion_borelApproximationMap_comp j hj 2]
  rw [TopCat.singularCohomologyMap_comp]
  change (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
    (borelFibreInclusion F 2) 2).hom
      ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
        (borelApproximationMap j hj 2) 2).hom ξ) = x
  rw [← borelRestriction_eq_singularCohomologyMap (ModuleCat.of ℂ ℂ) j hj 2]
  have hstep := congrArg (fun z => (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ)
    (k := ℂ) (M := ModuleCat.of ℂ ℂ) (borelFibreInclusion F 2) 2).hom z) hres
  refine hstep.trans ?_
  let f := (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ)
    (k := ℂ) (M := ModuleCat.of ℂ ℂ) (borelFibreInclusion F 2) 2).hom
  let A := DirectSum.component ℂ ℕ
    (fun k : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) F k : Type)) 2
    (ordinaryToBorelCohomology F htriv (DirectSum.of (fun k : ℕ =>
      ((TopCat.of F).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k : Type)) 2 x))
  let B := DirectSum.component ℂ ℕ
    (fun k : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) F k : Type)) 2
    (borelLambda F ℂ)
  change f (A + c • B) = x
  have hfadd : f (A + c • B) = f A + f (c • B) := map_add f A (c • B)
  have hfsmul : f (c • B) = c • f B := map_smul f c B
  rw [hfadd, hfsmul]
  dsimp only [A]
  rw [hord]
  have h1 : f ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
      (M := ModuleCat.of ℂ ℂ) (finiteModelProjection F htriv 2) 2).hom x) = x := by
    simpa only [f] using
      singularCohomologyMap_borelFibreInclusion_finiteModelProjection F htriv 2 2 x
  have h2 : f B = 0 := by
    change (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
      (borelFibreInclusion F 2) 2).hom
      (DirectSum.component ℂ ℕ
        (fun k : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) F k : Type)) 2
        (borelLambda F ℂ)) = 0
    exact (borelLambda_fibreInclusion_eq_zero (Y := F)).1
  rw [h1, h2, smul_zero, add_zero]

end HodgeAtoms
