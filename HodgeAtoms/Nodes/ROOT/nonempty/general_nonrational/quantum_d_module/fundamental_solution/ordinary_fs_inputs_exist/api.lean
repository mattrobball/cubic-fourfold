module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.ordinary_fs_inputs_exist
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.ordinary_fs_inputs_exist
public import HodgeAtoms.Nodes.def.iritani.borel_marking_symmetry.value_perm.api
public import HodgeAtoms.Nodes.def.iritani.equivariant_fundamental_solution_coefficient.stage_cap_coefficients
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting_private.helpers_0
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.initial_hodge_invariance.ordinary_pullback_comp
import HodgeAtoms.Nodes.def.qrr_twisted_correlator.degree.api

public section

open AlgebraicGeometry CategoryTheory AlgebraicTopology.Singular
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

namespace HodgeAtoms

/-- A comparison of the evaluation cycles in total rational homology suffices
for all complex insertions. Each summand may use its own target comparison. -/
theorem verticalEvaluationSum (V : SmoothProjectiveComplexVariety)
    (d : effectiveNumericalCurveClasses V.structureMap)
    {C : Type*} [Fintype C] {n a b : ℕ} {Y B : TopCat}
    (st : FiniteBorelDescendantStage C n a b Y B)
    (powers : Fin n → ℕ) (e : TopCat.of (ComplexPoint V.over) ⟶ Y)
    (f : C → (TopCat.of (ComplexPoint st.P) ⟶ TopCat.of (ComplexPoint (schemePower V.over n))))
    (hf : ∀ x i, (f x ≫ Stack.schemePowerProjTop V.over n i) ≫ e = st.pr i) :
    let Z := TopCat.of (ComplexPoint (schemePower V.over n))
    let r := fun x => (stageCappedCycle st x powers).1
    (∑ β ∈ (representedStableMapHomologyClasses_finite V d).toFinset,
      if h : 0 ≤ descendantCycleDim V n powers β then
        DirectSum.lof ℚ ℕ (fun j => ↥(Homology ℚ Z j))
          (2 * (descendantCycleDim V n powers β).toNat)
          (descendantCycleClass V n powers β _ (Int.toNat_of_nonneg h).symm)
      else 0) =
    (∑ x : C, if h : 0 ≤ r x then
        DirectSum.lof ℚ ℕ (fun j => ↥(Homology ℚ Z j)) (2 * (r x).toNat)
          (homologyMap ℚ _ (f x) (stageEvaluationCycle st x powers _ (Int.toNat_of_nonneg h).symm))
      else 0) →
    ∀ g : Fin n → OrdinaryCohomologyRing Y ℂ,
    (∑ β ∈ (representedStableMapHomologyClasses_finite V d).toFinset,
      complexDescendantFixed V n powers β (fun i => ordinaryCohomologyPullback ℂ e.hom (g i))) =
    ∑ x : C, if h : 0 ≤ r x then
      ((TopCat.of (ComplexPoint st.P)).singularKronecker ℂ (2 * (r x).toNat)
        (externalCupProduct ℂ n st.pr g (2 * (r x).toNat))).hom
        (qToCHomology _ _ (stageEvaluationCycle st x powers _ (Int.toNat_of_nonneg h).symm))
      else 0 := by
  classical
  intro Z r hsum g
  let w := externalCupProduct ℂ n (Stack.schemePowerProjTop V.over n)
    (fun i => ordinaryCohomologyPullback ℂ e.hom (g i))
  have pull (x : C) :
      ordinaryCohomologyPullback ℂ (f x).hom w = externalCupProduct ℂ n st.pr g := by
    unfold w
    rw [← externalCupProduct_precomp, externalCupProduct_eq_list_prod,
      externalCupProduct_eq_list_prod]
    congr 2
    funext i
    rw [← ordinaryCohomologyPullback_comp, ← hf x i]
    rfl
  have ht := congrArg (totalMixedKroneckerPairing ℂ Z w) hsum
  rw [map_sum, map_sum] at ht
  refine Eq.trans ?_ (ht.trans ?_)
  · refine Finset.sum_congr rfl fun β _ => ?_
    unfold complexDescendantFixed
    split
    · exact (totalMixedKroneckerPairing_lof_snd ℂ Z _ _ w).symm
    · exact (map_zero _).symm
  · refine Finset.sum_congr rfl fun x _ => ?_
    split
    · rw [totalMixedKroneckerPairing_lof_snd, ← mixedKroneckerPairing_naturality]
      change mixedKroneckerPairing ℂ _ _ (TopCat.singularCohomologyMap (f x) _ (w _)) _ = _
      rw [← Stack.ordinaryCohomologyPullback_apply, pull, mixedKroneckerPairing_apply,
        rationalToKHomology_complex_apply]
    · exact map_zero _

end HodgeAtoms
