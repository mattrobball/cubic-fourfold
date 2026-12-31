module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.stage_trace
public import HodgeAtoms.Nodes.change.finite_borel_descendant_coefficient.slot_lambda.api
import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.descendant_recurrence.chern_word_ops
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.correlator_evaluation
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.cohomology_cup_algebra

public section
open CategoryTheory AlgebraicTopology.Singular MonoidalCategory
namespace HodgeAtoms

local notation "Hβ(" X ")" => (fun j => (TopCat.singularCohomology
  (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) X j : Type))

/-- Testing a virtual pushforward against a power of the parameter is the
ordinary mixed pairing with the corresponding pullback on the source. -/
theorem bigJFixed_trace_projection (s : ℕ)
    [T2Space (borelApproximation PUnit.{1} s)] [CompactSpace (borelApproximation PUnit.{1} s)]
    [ChartedSpace (Fin (2 * s) → ℝ) (borelApproximation PUnit.{1} s)]
    (o : TauCeti.HomologicalOrientation (borelApproximation PUnit.{1} s) (Fin (2 * s) → ℝ) (2 * s)) :
    let l := borelStageRestriction PUnit.{1} s (borelLambda PUnit ℂ)
    ∃ tr : borelStageFamily PUnit s (2 * s) →ₗ[ℂ] ℂ, Function.Injective tr ∧
      ∀ (X : TopCat.{0}) (p : X ⟶ borelApproximation PUnit.{1} s)
        (v : ℕ) (z : Homology ℚ X v) (w : OrdinaryCohomologyRing X ℂ) (i : ℕ),
      tr ((l ^ i * cohomologyInvTotal
        (virtualBorelPushforward ℂ (2*s) v o p (qToCHomology X v z) w)) (2*s)) =
        mixedKroneckerPairing ℂ X v (((ordinaryCohomologyPullback ℂ p.hom l) ^ i * w) v) z := by
  intro l
  obtain ⟨tr, hinj, htr⟩ := bigJFixed_stage_trace s o
  refine ⟨tr, hinj, ?_⟩
  intro X p v z w i
  let B := borelApproximation PUnit.{1} s
  let a : Hβ(B) 2 := (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ)
    (k := ℂ) (M := ModuleCat.of ℂ ℂ)
    (TopCat.ofHom (finiteModelProjectiveProjection PUnit.{1} s)) 2).hom (weightOneChernClass s)
  let b : Hβ(X) 2 := (TopCat.singularCohomologyMap p 2).hom a
  have hl : ordinaryCohomologyPullback ℂ p.hom l = DirectSum.of Hβ(X) 2 b := by
    unfold l
    rw [borelStageRestriction_borelLambda]
    exact Stack.ordinaryCohomologyPullback_lof ℂ p 2 a
  have hc (u : OrdinaryCohomologyRing X ℂ) :
      ordinaryCohomologyPullback ℂ p.hom l * u = cupIn p a u := by
    rw [hl]
    induction u using DirectSum.induction_on with
    | zero => rw [mul_zero, map_zero]
    | add u v hu hv => rw [mul_add, map_add, hu, hv]
    | of j x =>
      rw [cupIn_of]
      have he (r : ℕ) (hr : 2+j = r) :
          DirectSum.of Hβ(X) 2 b * DirectSum.of Hβ(X) j x =
          DirectSum.of Hβ(X) r (X.singularCup ℂ (λ_ (ModuleCat.of ℂ ℂ)).inv
            (λ_ (ModuleCat.of ℂ ℂ)).hom 2 j r hr b x) := by
        subst r
        exact (singularCohomologyCupAlgebra X ℂ).1 2 j b x
      exact he (j+2) (by omega)
  rw [← htr X p v z]
  apply congrArg (fun y : OrdinaryCohomologyRing B ℂ => tr (y (2*s)))
  induction i with
  | zero => rw [pow_zero, pow_zero, one_mul, one_mul]
  | succ i ih =>
    rw [pow_succ', mul_assoc, ih, pow_succ', mul_assoc, hc]
    symm
    refine (virtualBorelPushforward_cup_degree_two (K := ℂ) (2*s) v o p (qToCHomology X v z) a
      (ordinaryCohomologyPullback ℂ p.hom l ^ i * w)).trans ?_
    simpa only [Function.iterate_one, LinearMap.comp_apply, cohomologyInvTotal_comp, pow_one]
        using cohomologyInvTotal_iter_cupL_eq_pow_mul s 1
          (virtualBorelPushforward (B := ↥(borelApproximation PUnit.{1} s)) ℂ (2*s) v o p (qToCHomology X v z)
            (ordinaryCohomologyPullback ℂ p.hom l ^ i * w))

end HodgeAtoms
