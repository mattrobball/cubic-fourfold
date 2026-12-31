module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.candidate_classes_independent.child1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.finite_model_inclusion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelCohomology
public import Mathlib.Algebra.Homology.GrothendieckAbelian
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.CategoryTheory.Linear.FunctorCategory
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import TauCeti.Algebra.Category.ModuleCat.Algebra
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Homological

public noncomputable section

open CategoryTheory

namespace HodgeAtoms

local notation "Hℂ" =>
  fun (k : ℕ) => TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k

/-- A degree-two Gysin map on the finite Borel cohomology carriers. Compute the ordinary
complex-coefficient Gysin map at stage `k + 2`, after lifting the input from stage `k`
by the inverse of zero-padding pullback. The finite-stage map is induced by the given
equivariant continuous map. -/
@[blueprint "equivariant_complex_gysin_pushforward"]
def equivariantComplexGysinPushforward
    {D W : Type} [TopologicalSpace D] [MulAction ℂˣ D] [ContinuousSMul ℂˣ D]
    [TopologicalSpace W] [MulAction ℂˣ W] [ContinuousSMul ℂˣ W] (k n : ℕ)
    [T2Space (borelApproximation D (k + 2))]
    [ChartedSpace (Fin (2 * n) → ℝ) (borelApproximation D (k + 2))]
    [CompactSpace (borelApproximation D (k + 2))]
    [T2Space (borelApproximation W (k + 2))]
    [ChartedSpace (Fin (2 * (n + 1)) → ℝ) (borelApproximation W (k + 2))]
    [CompactSpace (borelApproximation W (k + 2))]
    (oD : TauCeti.HomologicalOrientation (borelApproximation D (k + 2)) (Fin (2 * n) → ℝ) (2 * n))
    (oW : TauCeti.HomologicalOrientation (borelApproximation W (k + 2))
      (Fin (2 * (n + 1)) → ℝ) (2 * (n + 1)))
    (j : C(D, W)) (hj : ∀ (t : ℂˣ) (x : D), j (t • x) = t • j x)
    (hstable : Function.Bijective
      ((Hℂ k).map (finiteModelInclusion D k (k + 2) (by omega)).op).hom) :
    borelCohomology (ModuleCat.of ℂ ℂ) D k ⟶ borelCohomology (ModuleCat.of ℂ ℂ) W (k + 2) := by
  let pullback := ((Hℂ k).map (finiteModelInclusion D k (k + 2) (by omega)).op).hom
  let lift := (LinearEquiv.ofBijective pullback hstable).symm
  let push := bettiOrientedGysinPushforward ℂ (2 * n) (2 * (n + 1)) _ _ oD oW
    (borelApproximationMap j hj (k + 2)) k (k + 2) (by omega)
  exact ModuleCat.ofHom (push.comp lift.toLinearMap)

end HodgeAtoms
