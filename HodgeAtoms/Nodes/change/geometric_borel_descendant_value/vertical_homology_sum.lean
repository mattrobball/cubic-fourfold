module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.vertical_cycle_sum.api
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.vertical_power_homotopy
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.correlator_evaluation.api.dimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.unfold.api
import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_realization.exists_value.compatible_stages.cycle_dimension.api

public section
open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory Opposite HodgeAtoms.Stack
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false in
/-- The graded evaluation comparison on one ordinary class, allowing
homotopic changes of coordinates between the algebraic and analytic maps. -/
theorem verticalHomologySum {C I : Type*} [Fintype I] {n a b : ℕ} {Y B : TopCat}
    (V : SmoothProjectiveComplexVariety) (β : IntegralSingularHomology 2 (ComplexPoint V.over))
    (A : FiniteBorelDescendantStage C n a b Y B) (x : I → C) (k : Fin n → ℕ)
    (hd : ∀ i, A.v (x i) + a = gwVirtualDimension V n β)
    (e : ComplexPoint V.over ≃ₜ Y)
    (f : I → (TopCat.of (ComplexPoint A.P) ⟶ TopCat.of (ComplexPoint (schemePower V.over n))))
    (hf : ∀ i j, (f i ≫ schemePowerProjTop V.over n j) ≫ TopCat.ofHom e.toContinuousMap = A.pr j) :
    let M := stableMapDMRealization V n β
    let hS := stableMapDMRealization_properties.{0} V n β
    let hM : IsSeparatedDMFiniteType M := ⟨hS.2.2.2.1, hS.2.2.2.2.1, hS.2.2.1⟩
    ∀ (q : ∀ i, StackOver.Hom (A.M (x i)) M)
      (hq : ∀ i, IsProperMorphismDMStacks (A.hM (x i)) hM (q i))
      (c : I → (A.P ⟶ schemePower V.over n)),
      (∀ i (U : Scheme.{0}) (w : (A.M (x i)).X.toSchPseudofunctor.obj ⟨op U⟩),
        ((schemeStackMap (c i).left).app ⟨op U⟩).toFunctor.obj
          (((A.ev (x i)).left.app ⟨op U⟩).toFunctor.obj w) =
        ((evaluationProductMorphism V n β).left.app ⟨op U⟩).toFunctor.obj
          (((q i).left.app ⟨op U⟩).toFunctor.obj w)) →
      (∀ i j, ContinuousMap.Homotopic
        ((complexAnalytification.map (c i) ≫ schemePowerProjTop V.over n j) ≫
          TopCat.ofHom e.toContinuousMap).hom (A.pr j).hom) →
      (∀ (t : ℕ) (_ : descendantCycleDim V n k β = (t : ℤ))
        (hx : ∀ i, (stageCappedCycle A (x i) k).1 = (t : ℤ)),
      descendantPsiCapClass V n β k (t : ℤ) =
        ∑ i, chowProperPushforward ℂ (t : ℤ) (A.hM (x i)) hM (q i) (hq i)
          (hx i ▸ (stageCappedCycle A (x i) k).2)) →
      let Z := TopCat.of (ComplexPoint (schemePower V.over n))
      let r := fun i => (stageCappedCycle A (x i) k).1
      (if h : 0 ≤ descendantCycleDim V n k β then
        DirectSum.lof ℚ ℕ (fun j => ↥(Homology ℚ Z j))
          (2 * (descendantCycleDim V n k β).toNat)
          (descendantCycleClass V n k β _ (Int.toNat_of_nonneg h).symm)
        else 0) =
      ∑ i, if h : 0 ≤ r i then
        DirectSum.lof ℚ ℕ (fun j => ↥(Homology ℚ Z j)) (2 * (r i).toNat)
          (homologyMap ℚ _ (f i) (stageEvaluationCycle A (x i) k _ (Int.toNat_of_nonneg h).symm))
        else 0 := by
  intro M hS hM q hq c he hc hs Z r
  have hr (i : I) : r i = descendantCycleDim V n k β := by
    unfold r
    rw [stageCappedCycle_dimension, hd, descendantCycleDim_eq]
    let D := Smooth.exists_smoothOfRelativeDimension V.structureMap
    have : SmoothOfRelativeDimension D.choose V.structureMap := D.choose_spec
    rw [gwVirtualDimension_eq V D.choose]
  by_cases h : 0 ≤ descendantCycleDim V n k β
  · let t := (descendantCycleDim V n k β).toNat
    have ht : descendantCycleDim V n k β = (t : ℤ) := (Int.toNat_of_nonneg h).symm
    have hx (i : I) := (hr i).trans ht
    rw [dite_eq_left h, verticalCycleClassSum V β A x k t ht hx q hq c he (hs t ht hx), map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [dite_eq_left (show 0 ≤ r i by rw [hr]; exact h)]
    have hmap := verticalPowerHomotopy V n e (complexAnalytification.map (c i)) (f i)
      (fun j => by rw [hf]; exact hc i j) (2 * t)
    rw [hmap]
    have eq : (r i).toNat = t := congrArg Int.toNat (hr i)
    suffices ∀ (u : ℕ) (hu : r i = (u : ℤ)), u = t →
        DirectSum.lof ℚ ℕ (fun j => ↥(Homology ℚ Z j)) (2*t)
          (homologyMap ℚ _ (f i) (stageEvaluationCycle A (x i) k t (hx i))) =
        DirectSum.lof ℚ ℕ (fun j => ↥(Homology ℚ Z j)) (2*u)
          (homologyMap ℚ _ (f i) (stageEvaluationCycle A (x i) k u hu)) from
      this _ (Int.toNat_of_nonneg (show 0 ≤ r i by rw [hr]; exact h)).symm eq
    rintro u hu rfl
    rfl
  · rw [dite_eq_right h]
    exact (Finset.sum_eq_zero fun i _ => dite_eq_right (show ¬ 0 ≤ r i by rw [hr]; exact h)).symm

end HodgeAtoms
