module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.EquivariantComplexGysinPushforward
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.candidate_classes_independent.child1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelApproximationMap
public import TauCeti.AlgebraicTopology.Cohomology.Cup.Basic
import HodgeAtoms.Nodes.Concepts.EquivariantComplexGysinPushforward.api
import HodgeAtoms.Nodes.Concepts.EquivariantComplexGysinPushforward.self_intersection.complex_betti
import TauCeti.AlgebraicTopology.Cohomology.DegreeZero

public noncomputable section

open CategoryTheory MonoidalCategory

namespace HodgeAtoms

set_option quotPrecheck false

/-- Finite-stage self-intersection for the equivariant complex Gysin pushforward:
pulling the pushforward of a degree-`k` Borel class back along the stage-`k + 2`
map of `j` cups its stage-`k + 2` lift with the normal class `e`, the pullback
of the stage pushforward of the unit class. -/
@[blueprint "equivariant_gysin_self_intersection_stage"]
theorem equivariantGysin_selfIntersection_stage
    {D W : Type} [TopologicalSpace D] [MulAction ℂˣ D] [ContinuousSMul ℂˣ D]
    [TopologicalSpace W] [MulAction ℂˣ W] [ContinuousSMul ℂˣ W]
    (k n : ℕ) (hk : k ≤ 2 * n)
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
    (hjEmb : Topology.IsClosedEmbedding (borelApproximationMap j hj (k + 2)))
    (hstable : Function.Bijective
      (((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k).map
        (finiteModelInclusion D k (k + 2) (by omega)).op).hom))
    (x : ↥(borelCohomology (ModuleCat.of ℂ ℂ) D k)) :
    let lift : ↥((borelApproximation D (k + 2)).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k) :=
      (LinearEquiv.ofBijective
        (((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k).map
          (finiteModelInclusion D k (k + 2) (by omega)).op).hom) hstable).symm x
    let unitS : ↥((borelApproximation D (k + 2)).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 0) :=
      ((borelApproximation D (k + 2)).singularCochainComplex
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ)).homologyπ 0
        ((borelApproximation D (k + 2)).constSingularCocycle ℂ (𝟙 _))
    let eStage : ↥((borelApproximation D (k + 2)).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2) :=
      (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
        (M := ModuleCat.of ℂ ℂ) (borelApproximationMap j hj (k + 2)) 2).hom
        (bettiOrientedGysinPushforward ℂ (2 * n) (2 * (n + 1)) _ _ oD oW
          (borelApproximationMap j hj (k + 2)) 0 2 (by omega) unitS)
    (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
        (M := ModuleCat.of ℂ ℂ) (borelApproximationMap j hj (k + 2)) (k + 2)).hom
        ((equivariantComplexGysinPushforward k n oD oW j hj hstable).hom x) =
      (borelApproximation D (k + 2)).singularCup ℂ ((λ_ _).inv) ((λ_ _).hom)
        k 2 (k + 2) (by omega) lift eStage := by
  dsimp only []
  rw [equivariantComplexGysinPushforward_apply]
  have hunit : ((borelApproximation D (k + 2)).singularCochainComplex
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ)).homologyπ 0
        ((borelApproximation D (k + 2)).constSingularCocycle ℂ (𝟙 _)) =
      (TopCat.of (borelApproximation D (k + 2))).singularCohomologyZeroOne (k := ℂ) :=
    (TopCat.singularCohomologyZeroOne_def (TopCat.of (borelApproximation D (k + 2)))).symm
  rw [hunit]
  exact bettiOrientedGysin_selfIntersection_complex (2 * n) (2 * (n + 1)) (by omega)
    (borelApproximation D (k + 2)) (borelApproximation W (k + 2)) oD oW
    (borelApproximationMap j hj (k + 2)) hjEmb k _

end HodgeAtoms
