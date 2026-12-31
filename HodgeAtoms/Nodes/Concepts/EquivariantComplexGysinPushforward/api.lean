module

public import HodgeAtoms.Nodes.Concepts.EquivariantComplexGysinPushforward
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.candidate_classes_independent.child1
import all HodgeAtoms.Nodes.Concepts.EquivariantComplexGysinPushforward

public noncomputable section

open CategoryTheory

namespace HodgeAtoms

local notation "Hℂ" =>
  fun (k : ℕ) => TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k

/-- Evaluating the finite Borel Gysin map applies the oriented Betti Gysin map to the
unique input lifted through the zero-padding stability equivalence. -/
theorem equivariantComplexGysinPushforward_apply
    {D W : Type} [TopologicalSpace D] [MulAction ℂˣ D] [ContinuousSMul ℂˣ D]
    [TopologicalSpace W] [MulAction ℂˣ W] [ContinuousSMul ℂˣ W]
    (k n : ℕ)
    [T2Space (borelApproximation D (k + 2))]
    [ChartedSpace (Fin (2 * n) → ℝ) (borelApproximation D (k + 2))]
    [CompactSpace (borelApproximation D (k + 2))]
    [T2Space (borelApproximation W (k + 2))]
    [ChartedSpace (Fin (2 * (n + 1)) → ℝ) (borelApproximation W (k + 2))]
    [CompactSpace (borelApproximation W (k + 2))]
    (oD : TauCeti.HomologicalOrientation
      (borelApproximation D (k + 2)) (Fin (2 * n) → ℝ) (2 * n))
    (oW : TauCeti.HomologicalOrientation
      (borelApproximation W (k + 2)) (Fin (2 * (n + 1)) → ℝ) (2 * (n + 1)))
    (j : C(D, W)) (hj : ∀ (t : ℂˣ) (x : D), j (t • x) = t • j x)
    (hstable : Function.Bijective
      ((Hℂ k).map (finiteModelInclusion D k (k + 2) (by omega)).op).hom)
    (α : borelCohomology (ModuleCat.of ℂ ℂ) D k) :
    (equivariantComplexGysinPushforward k n oD oW j hj hstable).hom α =
      bettiOrientedGysinPushforward ℂ (2 * n) (2 * (n + 1)) _ _ oD oW
        (borelApproximationMap j hj (k + 2)) k (k + 2) (by omega)
        ((LinearEquiv.ofBijective
          ((Hℂ k).map (finiteModelInclusion D k (k + 2) (by omega)).op).hom
          hstable).symm α) := by
  rfl

end HodgeAtoms
