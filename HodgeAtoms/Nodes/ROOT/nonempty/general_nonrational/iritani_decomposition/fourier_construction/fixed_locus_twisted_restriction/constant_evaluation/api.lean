module

public import HodgeAtoms.Nodes.change.stable_map_fixed_evaluation_preimage
import all HodgeAtoms.Nodes.change.stable_map_fixed_evaluation_preimage
import HodgeAtoms.Nodes.change.stable_map_slice_marked_evaluation
import HodgeAtoms.Nodes.Concepts.stable_map_chow_evaluation.degree_zero
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.partition

public noncomputable section
open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory Opposite
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack
open scoped Bicategory MonObj Pseudofunctor.StrongTrans TensorProduct
namespace HodgeAtoms
local notation "S" => Spec (CommRingCat.of ℂ)

/-- Equality before passing to the coarse space or the topological realization. -/
theorem bigJFixed_constant_evaluation (Y : SmoothProjectiveComplexVariety)
    (T : Grp (Over S)) (hT : IsSplitTorusOver T) [ModObj T.X Y.over]
    (n : ℕ) {r : ℕ} (ρ : TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r)) ⟶ T)
    (i j : Fin n) :
    stableMapMarkedEvaluationOver Y T hT n 0 ρ i = stableMapMarkedEvaluationOver Y T hT n 0 ρ j := by
  have h := stableMapMarkedEvaluationSlice_existsUnique Y T hT n 0 ρ j
  have he : stableMapSliceMarkedEvaluation Y n 0 i = stableMapSliceMarkedEvaluation Y n 0 j :=
    h.unique (fun U x => (stableMapSliceMarkedEvaluation_obj Y n 0 i U x).trans
      (degreeEvaluationOver_eq_of_class_zero Y n U i j x))
      (stableMapSliceMarkedEvaluation_obj Y n 0 j)
  unfold stableMapMarkedEvaluationOver
  rw [he]

/-- The three factors of a constant-map component scalar combine in marking order,
even for odd insertions. Any postcomposition of marked evaluation may be used. -/
theorem bigJFixed_constant_scalar (Y : SmoothProjectiveComplexVariety)
    (T : Grp (Over S)) (hT : IsSplitTorusOver T) [ModObj T.X Y.over]
    [MulAction ℂˣ (ComplexPoint Y.over)] [ContinuousSMul ℂˣ (ComplexPoint Y.over)]
    {r : ℕ} (ρ : TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r)) ⟶ T)
    (A : TopCat.{0}) [MulAction ℂˣ A] [ContinuousSMul ℂˣ A]
    (tr : ∀ (t : ℂˣ) (a : A), t • a = a)
    (g : StackOver.Hom (stableMapEquivariantChowStack Y T hT 3 0 ρ).toStackOver
        (StackOver.ofAlgSpace ((Over.post AlgSpace.ofScheme).obj Y.over)) →
      C(A,ComplexPoint Y.over))
    (z : DirectSum ℕ (fun v => LaurentPolynomial ℂ ⊗[ℚ] (Homology ℚ A v : Type)))
    (x : Fin 3 → BorelCohomologyRing (ComplexPoint Y.over) ℂ) :
    let ev := fun i => g (stableMapMarkedEvaluationOver Y T hT 3 0 ρ i)
    let E := (borelTrivialActionPolynomialEquiv A tr).symm
    ∀ he : ∀ i (t : ℂˣ) (u : A), ev i (t • u) = t • ev i u,
      bigJFixed_componentScalar A z
        ((List.ofFn fun i => E (borelCohomologyRingPullback (R := ℂ) (ev i) (he i) (x i))).prod) =
      bigJFixed_componentScalar A z
        (E (borelCohomologyRingPullback (R := ℂ) (ev 0) (he 0) (x 0 * x 1 * x 2))) := by
  intro ev E he
  have heq (i : Fin 3) : ev i = ev 0 := congrArg g (bigJFixed_constant_evaluation Y T hT 3 ρ i 0)
  have hp (i : Fin 3) : borelCohomologyRingPullback (R := ℂ) (ev i) (he i) =
      borelCohomologyRingPullback (R := ℂ) (ev 0) (he 0) := by
    congr 1
    exact heq i
  simp only [hp, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one,
    map_mul, mul_assoc]
  rfl

end HodgeAtoms
