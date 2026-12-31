module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.finite_model_cohomology_stability
public import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv
public import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.BorelCohomologyRing
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.center_map_jacobian.linear_inversion.basic

/-!
# The unit of Borel cohomology on a finite stage
-/

public section

open CategoryTheory

namespace HodgeAtoms

local notation "Hβ" ":" X =>
  (fun j => (TopCat.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) X j : Type))

/-- A linear map defined by cases has a given value if it has it in each case. -/
theorem dite_linearMap_apply_eq {R A B : Type*} [Semiring R] [AddCommMonoid A] [AddCommMonoid B]
    [Module R A] [Module R B] {P : Prop} [Decidable P] (f : P → A →ₗ[R] B) (g : ¬P → A →ₗ[R] B)
    (a : A) (b : B) (hf : ∀ h, f h a = b) (hg : ∀ h, g h a = b) :
    (if h : P then f h else g h) a = b := by
  split_ifs with h
  · exact hf h
  · exact hg h

/-- If classes of degree zero on the models `0` and `s` restrict to each other, then the value on
the stage `s` of the first one is the second one. -/
theorem borelStageRestriction_lof_zero (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y]
    [ContinuousSMul ℂˣ Y] (s : ℕ)
    (u₀ : (TopCat.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ)
      (borelApproximation Y 0) 0 : Type))
    (u : (TopCat.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ)
      (borelApproximation Y s) 0 : Type))
    (h₁ : ∀ h : s ≤ 0, ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ
      (ModuleCat.of ℂ ℂ) 0).map (finiteModelInclusion Y s 0 h).op).hom u₀ = u)
    (h₂ : ∀ h : 0 ≤ s, ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ
      (ModuleCat.of ℂ ℂ) 0).map (finiteModelInclusion Y 0 s h).op).hom u = u₀) :
    (DirectSum.toModule ℂ ℕ (DirectSum ℕ (Hβ : borelApproximation Y s)) fun j =>
        (DirectSum.lof ℂ ℕ (Hβ : borelApproximation Y s) j).comp
          (if h : s ≤ j then
            ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) j).map
              (finiteModelInclusion Y s j h).op).hom
          else
            let hj : j ≤ s := Nat.le_of_lt (Nat.lt_of_not_ge h)
            (LinearEquiv.ofBijective
              ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) j).map
                (finiteModelInclusion Y j s hj).op).hom
              (finiteBorelCohomologyStability Y j s j hj (by omega))).symm.toLinearMap))
      (DirectSum.lof ℂ ℕ (fun k : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) Y k : Type)) 0 u₀) =
      DirectSum.lof ℂ ℕ (Hβ : borelApproximation Y s) 0 u := by
  refine (DirectSum.toModule_lof ℂ _ _).trans ?_
  refine congrArg (DirectSum.lof ℂ ℕ (Hβ : borelApproximation Y s) 0) ?_
  refine dite_linearMap_apply_eq _ _ u₀ u h₁ fun h => ?_
  exact (LinearEquiv.symm_apply_eq _).mpr (h₂ (Nat.zero_le s)).symm

/-- The value on a finite Borel stage of the unit of Borel cohomology is the unit. -/
theorem borelStageRestriction_one (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y]
    [ContinuousSMul ℂˣ Y] (s : ℕ) :
    (DirectSum.toModule ℂ ℕ (DirectSum ℕ (Hβ : borelApproximation Y s)) fun j =>
        (DirectSum.lof ℂ ℕ (Hβ : borelApproximation Y s) j).comp
          (if h : s ≤ j then
            ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) j).map
              (finiteModelInclusion Y s j h).op).hom
          else
            let hj : j ≤ s := Nat.le_of_lt (Nat.lt_of_not_ge h)
            (LinearEquiv.ofBijective
              ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) j).map
                (finiteModelInclusion Y j s hj).op).hom
              (finiteBorelCohomologyStability Y j s j hj (by omega))).symm.toLinearMap))
      (1 : BorelCohomologyRing Y ℂ) =
      (1 : OrdinaryCohomologyRing (borelApproximation Y s) ℂ) :=
  (borelStageRestriction_lof_zero Y s ((borelApproximation Y 0).singularCohomologyZeroOne (k := ℂ))
    ((borelApproximation Y s).singularCohomologyZeroOne (k := ℂ))
    (fun h => TauCeti.singularCohomologyMap_singularCohomologyZeroOne (finiteModelInclusion Y s 0 h))
    (fun h => TauCeti.singularCohomologyMap_singularCohomologyZeroOne
      (finiteModelInclusion Y 0 s h))).trans
    (one_ordinaryCohomologyRing (borelApproximation Y s)).symm

end HodgeAtoms
