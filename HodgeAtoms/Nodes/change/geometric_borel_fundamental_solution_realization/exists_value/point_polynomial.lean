module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value
public import Mathlib.Algebra.Polynomial.AlgebraMap
import HodgeAtoms.Nodes.def.iritani.borel_graded_lambda_exact
import HodgeAtoms.Nodes.def.iritani.borel_stage_res_injective_low
import HodgeAtoms.Nodes.def.iritani.equivariant_fundamental_solution_coefficient.lambda_power
import TauCeti.AlgebraicTopology.Cohomology.Point
import TauCeti.AlgebraicTopology.Cohomology.DegreeZero

public section

open CategoryTheory CategoryTheory.Limits

namespace HodgeAtoms

/-- Every class in the Borel cohomology of a point is a polynomial in the weight-one class. -/
theorem borelPoint_aeval_surjective :
    Function.Surjective (Polynomial.aeval (R := ℂ) (borelLambda PUnit.{1} ℂ)) := by
  classical
  let A := fun k : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) PUnit.{1} k : Type)
  obtain ⟨lam, hX, hk⟩ := borelGradedLambdaExact PUnit.{1}
  have hof : ∀ (k : ℕ) (x : A k), ∃ p : Polynomial ℂ,
      Polynomial.aeval (R := ℂ) (borelLambda PUnit.{1} ℂ) p = DirectSum.of A k x := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro x
      match k, ih, x with
      | 0, _, x =>
        let ev : A 0 →ₗ[ℂ] ℂ :=
          (TauCeti.singularCohomologyZeroEvalEquiv (X := TopCat.of PUnit.{1}) (k := ℂ)
            PUnit.unit).toLinearMap.comp
            (borelStageRes PUnit.{1} 0 0)
        have hev : Function.Injective ev :=
          (TauCeti.singularCohomologyZeroEvalEquiv (X := TopCat.of PUnit.{1}) (k := ℂ)
            PUnit.unit).injective.comp
              (borelStageRes_injective_low PUnit.{1} 0 0 (by decide) (by decide))
        let u : A 0 := (1 : BorelCohomologyRing PUnit.{1} ℂ) 0
        have h1 : DirectSum.of A 0 u = (1 : BorelCohomologyRing PUnit.{1} ℂ) := by
          apply DirectSum.ext
          intro j
          by_cases hj : j = 0
          · subst hj
            exact DirectSum.of_eq_same 0 u
          · exact (DirectSum.of_eq_of_ne (β := A) 0 j u hj).trans
              (DirectSum.of_eq_of_ne (β := A) 0 j _ hj).symm
        have hu : ev u ≠ 0 := by
          intro h
          have hz : u = 0 := hev (h.trans (map_zero ev).symm)
          exact borelCohomologyRing_punit_one_ne_zero
            (h1.symm.trans ((congrArg (DirectSum.of A 0) hz).trans (map_zero _)))
        have hx : x = (ev x / ev u) • u := by
          apply hev
          rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hu]
        refine ⟨Polynomial.C (ev x / ev u), ?_⟩
        rw [Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, ← h1]
        exact ((DirectSum.lof ℂ ℕ A 0).map_smul _ u).symm.trans (congrArg (DirectSum.of A 0) hx.symm)
      | 1, _, x =>
        refine ⟨0, ?_⟩
        have hz : IsZero ((TopCat.of PUnit.{1}).singularCohomology (ModuleCat.of ℂ ℂ) ℂ
            (ModuleCat.of ℂ ℂ) 1) := TauCeti.isZero_singularCohomology_point _ _ _ _ one_ne_zero
        have := ModuleCat.subsingleton_of_isZero hz
        have h0 : x = 0 := borelStageRes_injective_low PUnit.{1} 1 1 (by decide) (by decide)
          (Subsingleton.elim _ _)
        rw [map_zero]
        exact ((congrArg (DirectSum.of A 1) h0).trans (map_zero _)).symm
      | k + 2, ih, x =>
        have hz : IsZero ((TopCat.of PUnit.{1}).singularCohomology (ModuleCat.of ℂ ℂ) ℂ
            (ModuleCat.of ℂ ℂ) (k + 2)) :=
          TauCeti.isZero_singularCohomology_point _ _ _ _ (Nat.succ_ne_zero _)
        have := ModuleCat.subsingleton_of_isZero hz
        have hm : x ∈ LinearMap.range (lam k) := by
          rw [← hk]
          exact Subsingleton.elim _ _
        obtain ⟨y, hy⟩ := hm
        obtain ⟨p, hp⟩ := ih k (by omega) y
        refine ⟨Polynomial.X * p, ?_⟩
        rw [map_mul, Polynomial.aeval_X, hp, ← hy]
        refine Eq.trans ?_ (hX k y)
        change _ = Polynomial.aeval (R := ℂ) (borelLambda PUnit.{1} ℂ) Polynomial.X * DirectSum.of A k y
        rw [Polynomial.aeval_X]
  intro w
  induction w using DirectSum.induction_on with
  | zero => exact ⟨0, map_zero _⟩
  | of k x => exact hof k x
  | add a b ha hb =>
    obtain ⟨p, hp⟩ := ha
    obtain ⟨q, hq⟩ := hb
    exact ⟨p + q, by rw [map_add, hp, hq]⟩

end HodgeAtoms
