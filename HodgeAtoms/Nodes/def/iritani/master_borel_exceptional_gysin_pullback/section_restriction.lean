module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLambda
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelApproximationMap
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring.api
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers.api
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLambda.api
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLambda.api.api
import HodgeAtoms.Nodes.«def».iritani.master_borel_blowup_coordinates.borel_pullback_id
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelCohomology.api

public section

open CategoryTheory MonoidalCategory

namespace HodgeAtoms

/-- Restriction along a section of a class whose self-intersection is known. Let `j : D → W`,
`π : D → Z` and `σ : Z → D` be equivariant with `π ∘ σ = id`, and let `c = j ∘ σ`. If a class `x`
of degree `k + 2` on `W` pulls back along `j`, at stage `k + 2`, to the cup product of the pullback
`π^* β` with minus a degree-two class `p`, and `σ^* p` is minus the equivariant parameter, then
`c^* x` is the equivariant parameter times `β`. -/
@[blueprint "borel_section_restriction_of_self_intersection"]
theorem borelCohomologyRingPullback_section_eq_lambda_mul {D W Z : Type}
    [TopologicalSpace D] [MulAction ℂˣ D] [ContinuousSMul ℂˣ D]
    [TopologicalSpace W] [MulAction ℂˣ W] [ContinuousSMul ℂˣ W]
    [TopologicalSpace Z] [MulAction ℂˣ Z] [ContinuousSMul ℂˣ Z]
    (j : C(D, W)) (hj : ∀ (t : ℂˣ) (y : D), j (t • y) = t • j y)
    (σ : C(Z, D)) (hσ : ∀ (t : ℂˣ) (z : Z), σ (t • z) = t • σ z)
    (π : C(D, Z)) (hπ : ∀ (t : ℂˣ) (y : D), π (t • y) = t • π y)
    (c : C(Z, W)) (hc : ∀ (t : ℂˣ) (z : Z), c (t • z) = t • c z)
    (hπσ : ∀ z, π (σ z) = z) (hcjσ : ∀ z, c z = j (σ z))
    (p : borelCohomology (ModuleCat.of ℂ ℂ) D 2)
    (hp : (borelRestriction (ModuleCat.of ℂ ℂ) σ hσ 2).hom p = -(borelLambda Z ℂ 2))
    (k : ℕ) (β : borelCohomology (ModuleCat.of ℂ ℂ) Z k)
    (x : borelCohomology (ModuleCat.of ℂ ℂ) W (k + 2))
    (hx : (borelRestriction (ModuleCat.of ℂ ℂ) j hj (k + 2)).hom x =
      (borelApproximation D (k + 2)).singularCup ℂ (λ_ (ModuleCat.of ℂ ℂ)).inv
        (λ_ (ModuleCat.of ℂ ℂ)).hom k 2 (k + 2) rfl
        ((borelStabilityEquiv (ModuleCat.of ℂ ℂ) D k (k + 2) (Nat.le_add_right k 2)).symm
          ((borelRestriction (ModuleCat.of ℂ ℂ) π hπ k).hom β))
        (-((borelStabilityEquiv (ModuleCat.of ℂ ℂ) D 2 (k + 2) (Nat.le_add_left 2 k)).symm p))) :
    borelCohomologyRingPullback (R := ℂ) c hc
        (DirectSum.lof ℂ ℕ (fun n : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) W n : Type))
          (k + 2) x) =
      borelLambda Z ℂ *
        DirectSum.lof ℂ ℕ (fun n : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) Z n : Type)) k β := by
  have hcomp : c = j.comp σ := ContinuousMap.ext hcjσ
  subst hcomp
  have hx' : (borelRestriction (ModuleCat.of ℂ ℂ) j hj (k + 2)).hom x =
      -(borelCup ℂ D k 2 ((borelRestriction (ModuleCat.of ℂ ℂ) π hπ k).hom β) p) := by
    rw [hx, borelCup_apply]
    exact map_neg _ _
  have hD : borelCohomologyRingPullback (R := ℂ) j hj
        (DirectSum.lof ℂ ℕ (fun n : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) W n : Type))
          (k + 2) x) =
      -(borelCohomologyRingPullback (R := ℂ) π hπ
          (DirectSum.lof ℂ ℕ (fun n : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) Z n : Type)) k β) *
        DirectSum.lof ℂ ℕ (fun n : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) D n : Type)) 2 p) := by
    rw [borelCohomologyRingPullback_apply_of, borelCohomologyRingPullback_apply_of, hx', map_neg]
    refine congrArg (fun y => -y) ?_
    exact (DirectSum.of_mul_of (A := fun n : ℕ =>
      (borelCohomology (ModuleCat.of ℂ ℂ) D n : Type))
      ((borelRestriction (ModuleCat.of ℂ ℂ) π hπ k).hom β) p).symm
  have hσπ : borelCohomologyRingPullback (R := ℂ) σ hσ (borelCohomologyRingPullback (R := ℂ) π hπ
        (DirectSum.lof ℂ ℕ (fun n : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) Z n : Type)) k β)) =
      DirectSum.lof ℂ ℕ (fun n : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) Z n : Type)) k β := by
    rw [← borelCohomologyRingPullback_comp π hπ σ hσ (fun t z => by
      simp only [ContinuousMap.comp_apply, hσ, hπ])]
    exact borelCohomologyRingPullback_eq_id_apply _ _ (fun _ _ => rfl) (ContinuousMap.ext hπσ) _
  have hσp : borelCohomologyRingPullback (R := ℂ) σ hσ
        (DirectSum.lof ℂ ℕ (fun n : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) D n : Type)) 2 p) =
      -borelLambda Z ℂ := by
    rw [borelCohomologyRingPullback_apply_of, hp, map_neg]
    exact congrArg (fun y => -y) (of_borelLambda_two Z ℂ)
  rw [borelCohomologyRingPullback_comp j hj σ hσ, hD, map_neg, map_mul, hσπ, hσp, mul_neg, neg_neg,
    borelLambda_comm]

end HodgeAtoms
