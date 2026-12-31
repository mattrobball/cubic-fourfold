module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.integral_to_complex_homology
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.cycle_fiber_integral
import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.correlator_evaluation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.correlator_evaluation_public.evaluationCycleClass.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.correlator_evaluation_public.gwVirtualDimension.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.intrinsic_cone_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting_private.helpers_0
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator_public.evaluationProductMorphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.stable_map_relative_pot_on_slice
import Mathlib.Algebra.Group.Action.Option
import Mathlib.Data.FinEnum.Option
import Mathlib.Topology.List

@[expose] public section

open CategoryTheory AlgebraicGeometry
open scoped DirectSum

namespace HodgeAtoms

/-- The genus-zero primary divisor equation: for a smooth connected projective complex variety `Y`,
`n ≥ 0`, and a nonzero curve class `β ∈ H₂(Y(ℂ), ℤ)`, inserting a divisor class `D ∈ H²(Y(ℂ), ℂ)`
multiplies the genus-zero primary Gromov–Witten correlator by the Kronecker pairing `D · β`.
This includes `n = 0`, where the correlator on the right has no insertions. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation"]
theorem divisorEquation
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (hβ : β ≠ 0) :
    let TY : TopCat.{0} := TopCat.of (ComplexPoint Y.over)
    let H : ℕ → Type := fun r =>
      ↥(TY.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)
    let βℂ : AlgebraicTopology.Singular.Homology ℂ TY 2 :=
      HodgeAtoms.integralToComplexHomology (ComplexPoint Y.over) 2
        (HodgeAtoms.IntegralKronecker.homologyComparison TY 2 β)
    ∀ (D : H 2) (γ : Fin n → ⨁ r : ℕ, H r),
      primaryCorrelator Y (n + 1) β (Fin.cases (DirectSum.lof ℂ ℕ H 2 D) γ) =
        (TY.singularKronecker (R := ModuleCat.of ℂ ℂ) (M := ModuleCat.of ℂ ℂ) ℂ 2 D).hom βℂ *
          primaryCorrelator Y n β γ := by
  intro TY H βℂ D γ
  obtain ⟨hM, hM', flat, pure, _, hVFC⟩ :=
    Stack.stableMapFirstMarkingVirtualClass Y n β (Or.inl hβ)
  let TP : TopCat.{0} := TopCat.of (ComplexPoint (schemePower Y.over n))
  let TP' : TopCat.{0} := TopCat.of (ComplexPoint (schemePower Y.over (n + 1)))
  let drop : TP' ⟶ TP := complexAnalytification.map (schemePowerDropFirst Y.over n)
  let f : Fin n → (TP ⟶ TY) := Stack.schemePowerProjTop Y.over n
  let f' : Fin (n + 1) → (TP' ⟶ TY) := Stack.schemePowerProjTop Y.over (n + 1)
  let Γ := externalCupProduct ℂ n f γ
  let u := ordinaryCohomologyPullback ℂ (f' 0).hom (DirectSum.lof ℂ ℕ H 2 D)
  have hComposed : (fun i : Fin n => f' i.succ) = fun i => drop ≫ f i := by
    funext i
    dsimp only [f', drop, f, Stack.schemePowerProjTop]
    have hp : schemePowerDropFirst Y.over n ≫
        Over.homMk (Limits.WidePullback.π (fun _ : Fin n => Y.over.hom) i)
          (Limits.WidePullback.π_arrow (fun _ : Fin n => Y.over.hom) i) =
        Over.homMk (Limits.WidePullback.π (fun _ : Fin (n + 1) => Y.over.hom) i.succ)
          (Limits.WidePullback.π_arrow (fun _ : Fin (n + 1) => Y.over.hom) i.succ) := by
      apply Over.OverMorphism.ext
      exact Limits.WidePullback.lift_π (fun _ : Fin n => Y.over.hom) _ _ _ i
    exact (congrArg complexAnalytification.map hp.symm).trans
      (complexAnalytification.map_comp _ _)
  have hProduct : externalCupProduct ℂ (n + 1) f' (Fin.cases (DirectSum.lof ℂ ℕ H 2 D) γ) =
      u * ordinaryCohomologyPullback ℂ drop.hom Γ := by
    have hHead : externalCupProduct ℂ (n + 1) f' (Fin.cases (DirectSum.lof ℂ ℕ H 2 D) γ) =
        u * externalCupProduct ℂ n (fun i => f' i.succ) γ := by
      simp only [externalCupProduct, MultilinearMap.compLinearMap_apply,
        MultilinearMap.mkPiAlgebraFin_apply, List.ofFn_succ, List.prod_cons,
        Fin.cases_zero, Fin.cases_succ]
      rfl
    rw [hHead, hComposed]
    exact congrArg (u * ·) (externalCupProduct_precomp ℂ drop n f γ)
  have hu : u = DirectSum.of _ 2 (TopCat.singularCohomologyMap (f' 0) 2 D) :=
    (Stack.ordinaryCohomologyPullback_lof ℂ (f' 0) 2 D).trans (DirectSum.lof_eq_of _ _ _ _ _)
  have hLeft (d : ℕ) (hd : Stack.gwVirtualDimension Y (n + 1) β = d) :
      primaryCorrelator Y (n + 1) β (Fin.cases (DirectSum.lof ℂ ℕ H 2 D) γ) =
        mixedKroneckerPairing ℂ TP' (2 * d)
          ((u * ordinaryCohomologyPullback ℂ drop.hom Γ) (2 * d))
          (Stack.evaluationCycleClass Y (n + 1) β d
            (Stack.virtualFundamentalClass Y (n + 1) β (d : ℤ))) := by
    rw [Stack.primaryCorrelator_eq_pairing Y (n + 1) β d hd]
    exact congrArg (fun x => mixedKroneckerPairing ℂ TP' (2 * d) (x (2 * d)) _) hProduct
  by_cases hneg : Stack.gwVirtualDimension Y n β < 0
  · rw [Stack.primaryCorrelator_eq_zero_of_neg Y n β hneg γ, mul_zero]
    by_cases hm1 : Stack.gwVirtualDimension Y n β = -1
    · have h0 : Stack.gwVirtualDimension Y (n + 1) β = ((0 : ℕ) : ℤ) := by
        rw [Stack.gwVirtualDimension_succ, hm1]
        rfl
      rw [hLeft 0 h0]
      have hz : (u * ordinaryCohomologyPullback ℂ drop.hom Γ) (2 * 0) = 0 := by
        rw [hu]
        exact Stack.directSum_of_mul_apply_of_lt 2 (2 * 0) (by omega) _ _
      rw [hz, map_zero]
      rfl
    · apply Stack.primaryCorrelator_eq_zero_of_neg
      rw [Stack.gwVirtualDimension_succ]
      omega
  · obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le (not_lt.mp hneg)
    have hd1 : Stack.gwVirtualDimension Y (n + 1) β = ((d + 1 : ℕ) : ℤ) := by
      rw [Stack.gwVirtualDimension_succ, hd]
      push_cast
      rfl
    rw [hLeft (d + 1) hd1, Stack.primaryCorrelator_eq_pairing Y n β d hd]
    have hComp : (u * ordinaryCohomologyPullback ℂ drop.hom Γ) (2 * (d + 1)) =
        (u * ordinaryCohomologyPullback ℂ drop.hom
          (DirectSum.lof ℂ ℕ _ (2 * d) (Γ (2 * d)))) (2 * (d + 1)) := by
      rw [Stack.ordinaryCohomologyPullback_lof, DirectSum.lof_eq_of, hu]
      rw [Stack.directSum_of_mul_apply_of_eq 2 (2 * d) (2 * (d + 1)) (by ring)]
      rw [Stack.ordinaryCohomologyPullback_apply]
    rw [hComp]
    have hV : Stack.rationalChowFlatPullback hM' hM
        (Stack.actualStabilizationStableRange Y n β (Or.inl hβ)).2.val.2.1 flat 1 pure (d : ℤ)
          (Stack.virtualFundamentalClass Y n β (d : ℤ)) =
        Stack.virtualFundamentalClass Y (n + 1) β ((d + 1 : ℕ) : ℤ) := hVFC (d : ℤ)
    have key := Stack.firstMarkingCycleFiberIntegral Y n β hβ hM hM' flat pure d
      (Stack.virtualFundamentalClass Y n β (d : ℤ)) D (Γ (2 * d))
    rw [hV] at key
    exact key

end HodgeAtoms
