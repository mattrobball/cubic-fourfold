module

public import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_inputs
public import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_realization
import HodgeAtoms.Nodes.def.iritani.equivariant_fundamental_solution_coefficient.descendant_recurrence.stage_values
import HodgeAtoms.Nodes.def.iritani.equivariant_fundamental_solution_coefficient.descendant_recurrence.stage_independent
import HodgeAtoms.Nodes.def.iritani.equivariant_fundamental_solution_coefficient.descendant_recurrence.stage_recurrence
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.borel_stage_restriction
import HodgeAtoms.Nodes.change.virtual_borel_pushforward.dual_cap_projection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.stage_transfer_pairing

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped MonObj

namespace HodgeAtoms

attribute [local instance] Classical.propDecidable

/-- For a fixed number `n` of marks and a fixed curve class `d`, one homogeneous relation in the
last cotangent class and the equivariant parameter, with nonzero leading coefficient, holds
between the last-mark descendant values, for all insertions. -/
theorem descendantCorrelator_homogeneousRecurrence
    (Y : SmoothProjectiveComplexVariety)
    [ModObj (TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))).X Y.over]
    [MulAction ℂˣ (ComplexPoint Y.over)] [ContinuousSMul ℂˣ (ComplexPoint Y.over)]
    (_action : letI : MulAction (𝟙_ (Over (Spec (CommRingCat.of ℂ))) ⟶
          (TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))).X) (ComplexPoint Y.over) :=
        CategoryTheory.Hom.mulAction (𝟙_ (Over (Spec (CommRingCat.of ℂ))))
      ∀ (g : 𝟙_ (Over (Spec (CommRingCat.of ℂ))) ⟶
          (TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))).X) (x : ComplexPoint Y.over),
        (TauCeti.SplitTorus.schemePointsMulEquiv (R := ℂ) (A := ℂ) (sigma := ULift (Fin 1))
          (ClosedPointAction.baseIso.hom ≫ g) ⟨0⟩) • x = g • x)
    (n : ℕ) (d : effectiveNumericalCurveClasses Y.structureMap) :
    let H := BorelCohomologyRing (ComplexPoint Y.over) ℂ
    letI : Module (Polynomial ℂ) H := Module.compHom H (Polynomial.aeval (R := ℂ)
      (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
    ∃ (D : ℕ) (c : ℕ → ℂ), c D ≠ 0 ∧
      ∀ (B : H ≃ₗ[Polynomial ℂ] Module.Dual (Polynomial ℂ) H)
        (cor : effectiveNumericalCurveClasses Y.structureMap → ℕ → List H →
          Module.Dual (Polynomial ℂ) H),
        GeometricBorelFundamentalSolutionInputs Y B cor →
        ∀ (xs : List H), xs.length + 1 = n → ∀ (b : H) (k : ℕ),
          ∑ j ∈ Finset.range (D + 1),
            Polynomial.C (c j) * Polynomial.X ^ (D - j) * cor d (k + j) xs b = 0 := by
  intro H
  letI : Module (Polynomial ℂ) H := Module.compHom H (Polynomial.aeval (R := ℂ)
    (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
  rcases Nat.eq_zero_or_pos n with hn | hn
  · exact ⟨0, fun _ => 1, one_ne_zero, fun _ _ _ xs hxs => by omega⟩
  obtain ⟨D, e, c, hD, hrec⟩ :=
    stageDescendantCoefficient_homogeneousRecurrence Y _action n hn d
  refine ⟨D, c, hD, ?_⟩
  intro B cor hin xs hxs b k
  have hlen : (xs ++ [b]).length = n := by rw [List.length_append]; exact hxs
  subst hlen
  let v := (xs ++ [b]).get
  let a := fun (m : ℕ) (i : Fin (xs ++ [b]).length) => if i.val + 1 = (xs ++ [b]).length then m else 0
  have ha (m : ℕ) : a m = fun i => if i.val = xs.length then m else 0 := by
    funext i
    simp only [a, List.length_append, List.length_singleton, Nat.add_right_cancel_iff]
  have hval (j : ℕ) : ∃ st mk co, Polynomial.aeval (R := ℂ) (borelLambda PUnit ℂ) (cor d (k + j) xs b) =
      geometricBorelDescendantIntegral Y (xs ++ [b]).length d v (a (k + j)) st mk co := by
    rw [ha]
    exact (hin.2 d (k + j) xs b).1
  choose st mk co hI using hval
  let l := borelLambda PUnit.{1} ℂ
  let I := fun j => geometricBorelDescendantIntegral Y (xs ++ [b]).length d v (a (k + j)) (st j) (mk j) (co j)
  have hz : ∑ j ∈ Finset.range (D + 1), c j • (l ^ (e + (D - j)) * I j) = 0 := by
    apply DirectSum.ext
    intro q
    have hR : (borelStageRestriction PUnit.{1} q
        (∑ j ∈ Finset.range (D + 1), c j • (l ^ (e + (D - j)) * I j))) q = 0 := by
      have hpow (m : ℕ) (x : BorelCohomologyRing PUnit.{1} ℂ) :
          borelStageRestriction PUnit.{1} q (l ^ m * x) =
            (borelStageRestriction PUnit.{1} q l) ^ m * borelStageRestriction PUnit.{1} q x := by
        induction m with
        | zero => rw [pow_zero, pow_zero, one_mul, one_mul]
        | succ m ih => rw [pow_succ', pow_succ', mul_assoc, borelStageRestriction_mul, ih, mul_assoc]
      let U := fun j => cohomologyInvTotal (finiteBorelDescendantCoefficient d
        (representedStableMapNumericalFiber Y d) Prod.fst
        (fun c => c.2 ∈ representedStableMapHomologyClasses Y.over c.1)
        (mem_representedStableMapNumericalFiber Y d) (st 0 q)
        (fun i => borelStageRestriction (ComplexPoint Y.over) q (v i)) (a (k + j)))
      have hU (j : ℕ) : ∀ i ≤ q, (borelStageRestriction PUnit.{1} q (I j) - U j) i = 0 := by
        intro i hi
        rw [DirectSum.sub_apply, sub_eq_zero]
        refine (borelStageRestriction_geometricBorelDescendantIntegral Y _ d v (a (k + j))
          (st j) (mk j) (co j) q i hi).trans ?_
        exact DFunLike.congr_fun (congrArg cohomologyInvTotal
          (finiteBorelDescendantCoefficient_stage_independent Y _ d (a (k + j)) v q
            (st j q) (st 0 q) (mk j q) (mk 0 q))) i
      have h0 := hrec q (st 0 q) (mk 0 q) v k
      have hdiff : borelStageRestriction PUnit.{1} q
          (∑ j ∈ Finset.range (D + 1), c j • (l ^ (e + (D - j)) * I j)) =
          ∑ j ∈ Finset.range (D + 1), c j • ((borelStageRestriction PUnit.{1} q l) ^ (e + (D - j)) *
            (borelStageRestriction PUnit.{1} q (I j) - U j)) := by
        rw [map_sum]
        refine (sub_zero _).symm.trans ((congrArg (_ - ·) h0.symm).trans ?_)
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_smul, hpow, mul_sub, smul_sub]
      rw [hdiff, DFinsupp.finsetSum_apply]
      refine Finset.sum_eq_zero fun j _ => ?_
      refine (DirectSum.smul_apply (c j) _ q).trans ?_
      rw [directSum_mul_apply_eq_zero_of_low _ _ q (hU j) q le_rfl, smul_zero]
    rw [borelStageRestriction_apply, borelStageComponent_of_le le_rfl] at hR
    exact (finiteBorelCohomologyStability PUnit.{1} q q q le_rfl (by omega)).1 (hR.trans (map_zero _).symm)
  have hP : (Polynomial.X : Polynomial ℂ) ^ e * ∑ j ∈ Finset.range (D + 1),
      Polynomial.C (c j) * Polynomial.X ^ (D - j) * cor d (k + j) xs b = 0 := by
    apply borelLambda_aeval_punit_injective
    rw [map_zero, ← hz, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, hI j, Algebra.smul_def, pow_add]
    change l ^ e * (algebraMap ℂ _ (c j) * l ^ (D - j) * I j) =
      algebraMap ℂ _ (c j) * (l ^ e * l ^ (D - j) * I j)
    rw [mul_assoc, ← mul_assoc (l ^ e), ← Algebra.commutes (c j) (l ^ e), mul_assoc, mul_assoc]
  exact (mul_eq_zero.mp hP).resolve_left (pow_ne_zero e Polynomial.X_ne_zero)

end HodgeAtoms
