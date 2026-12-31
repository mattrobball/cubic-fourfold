module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.borel_stage_restriction
public import HodgeAtoms.Nodes.change.virtual_borel_pushforward.dual_cap
import HodgeAtoms.Nodes.change.geometric_borel_descendant_integral.slot_add
import HodgeAtoms.Nodes.change.geometric_borel_descendant_integral.slot_smul
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.contracted_stage_algebra
import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.lambda_power

public noncomputable section
open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory
open HodgeAtoms.Stack HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped MonObj
namespace HodgeAtoms
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

/-- The top component at stage s reads the coefficient of X^s against a nonzero
class independent of the polynomial. -/
theorem borelStage_top_aeval (s : ℕ) :
    ∃ u : borelStageFamily PUnit s (2*s), u ≠ 0 ∧ ∀ p : Polynomial ℂ,
      borelStageComponent PUnit s (2*s)
        ((Polynomial.aeval (borelLambda PUnit ℂ) p) (2*s)) = p.coeff s • u := by
  let f := borelStageComponent PUnit s (2*s)
  refine ⟨f ((borelLambda PUnit ℂ ^ s) (2*s)), ?_, ?_⟩
  · have hinj : Function.Injective f := by
      dsimp only [f]
      rw [borelStageComponent_of_le (by omega : s ≤ 2*s)]
      exact (finiteBorelCohomologyStability PUnit s (2*s) (2*s) (by omega) le_rfl).1
    intro h
    have he := hinj (h.trans (map_zero f).symm)
    obtain ⟨x,hx⟩ := borelLambda_pow_eq_of PUnit s
    rw [hx, DirectSum.of_eq_same] at he
    exact borelLambda_punit_pow_ne_zero s (by rw [hx, he, map_zero])
  · intro p
    have he : (Polynomial.aeval (borelLambda PUnit ℂ) p) (2*s) =
        p.coeff s • (borelLambda PUnit ℂ ^ s) (2*s) := by
      rw [Polynomial.aeval_eq_sum_range, DirectSum.sum_apply, Finset.sum_eq_single s]
      · rw [DirectSum.smul_apply]
      · intro i _ hi
        obtain ⟨x,hx⟩ := borelLambda_pow_eq_of PUnit i
        rw [DirectSum.smul_apply, hx, DirectSum.of_eq_of_ne _ _ _ (by omega), smul_zero]
      · intro hs
        rw [DirectSum.smul_apply, Polynomial.coeff_eq_zero_of_natDegree_lt
          (by simp only [Finset.mem_range] at hs; omega), zero_smul]
    rw [he, map_smul]

/-- At stage s the top component is the coefficient of X^s times one fixed
nonzero class for all geometrically represented descendant values. -/
theorem geometricBorel_top_coefficient (s : ℕ) :
    ∃ u : borelStageFamily PUnit s (2*s), u ≠ 0 ∧
    ∀ (Y : SmoothProjectiveComplexVariety) [ModObj (T).X Y.over]
      [MulAction ℂˣ (ComplexPoint Y.over)] [ContinuousSMul ℂˣ (ComplexPoint Y.over)]
      (n : ℕ) (d : effectiveNumericalCurveClasses Y.structureMap)
      (v : Fin n → BorelCohomologyRing (ComplexPoint Y.over) ℂ) (a : Fin n → ℕ)
      (p : Polynomial ℂ), IsGeometricBorelDescendantValue Y n d v a p →
    ∃ stage : FiniteBorelDescendantStage (representedStableMapNumericalFiber Y d) n s (2*s)
        (borelApproximation (ComplexPoint Y.over) s) (borelApproximation PUnit s),
      (∀ c : representedStableMapNumericalFiber Y d, IsGeometricStableMapBorelStage Y n
        c.val.2 s (stage.reindex (fun _ : PUnit.{1} => c))) ∧
      cohomologyModelInvFun ℂ (borelApproximation PUnit s) (2*s)
        ((finiteBorelDescendantCoefficient d (representedStableMapNumericalFiber Y d) Prod.fst
          (fun c => c.2 ∈ representedStableMapHomologyClasses Y.over c.1)
          (mem_representedStableMapNumericalFiber Y d) stage
          (fun j => borelStageRestriction (ComplexPoint Y.over) s (v j)) a) (2*s)) =
        p.coeff s • u := by
  obtain ⟨u,hu,hread⟩ := borelStage_top_aeval s
  refine ⟨u,hu,?_⟩
  intro Y _ _ _ n d v a p hp
  obtain ⟨⟨stages, mark, cv, hval⟩, _⟩ := hp
  refine ⟨stages s, mark s, ?_⟩
  rw [← hread p, hval, geometricBorelDescendantIntegral_component,
    cohomologyModelInvFun_eq_comparison, borelStageComponent_of_le (by omega : s ≤ 2*s)]
  have h := cv s (2*s) (2*s) (by omega) le_rfl
  let insertionAt : ∀ s, DirectSum ℕ (fun j => ↥(borelCohomology (ModuleCat.of ℂ ℂ)
      (ComplexPoint Y.over) j)) →ₗ[ℂ]
      DirectSum ℕ (borelStageFamily (ComplexPoint Y.over) s) :=
    fun s => DirectSum.toModule ℂ ℕ (DirectSum ℕ (borelStageFamily (ComplexPoint Y.over) s))
      fun j => (DirectSum.lof ℂ ℕ (borelStageFamily (ComplexPoint Y.over) s) j).comp
        (if h : s ≤ j then
          ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) j).map
            (finiteModelInclusion (ComplexPoint Y.over) s j h).op).hom
        else
          let hj : j ≤ s := Nat.le_of_lt (Nat.lt_of_not_ge h)
          (LinearEquiv.ofBijective
            ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) j).map
              (finiteModelInclusion (ComplexPoint Y.over) j s hj).op).hom
            (finiteBorelCohomologyStability (ComplexPoint Y.over) j s j hj (by omega))).symm.toLinearMap)
  have hat (ins : Fin n → BorelCohomologyRing (ComplexPoint Y.over) ℂ) (s : ℕ) :
      (fun j => insertionAt s (ins j)) =
        (fun j => borelStageRestriction (ComplexPoint Y.over) s (ins j)) := by
    funext j
    exact congrArg (fun f => f (ins j))
      ((atStage_eq_atStageMap (ComplexPoint Y.over) s).trans
        (atStageMap_eq_borelStageRestriction (ComplexPoint Y.over) s))
  let F (t : ℕ) := finiteBorelDescendantCoefficient d (representedStableMapNumericalFiber Y d)
    Prod.fst (fun c => c.2 ∈ representedStableMapHomologyClasses Y.over c.1)
    (mem_representedStableMapNumericalFiber Y d) (stages t)
    (fun j => insertionAt t (v j)) a
  change cohomologyMap ℂ (2*s) (finiteModelInclusion PUnit s (2*s) (by omega))
    (F (2*s) (2*s)) = F s (2*s) at h
  dsimp only [F] at h
  rw [hat v (2*s), hat v s] at h
  exact (congrArg (cohomologyModelInvFun ℂ (borelApproximation PUnit s) (2*s)) h.symm).trans
    (cohomologyModelInvFun_naturality (finiteModelInclusion PUnit s (2*s) (by omega)) (2*s) _)

end HodgeAtoms
