module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.poincare_cup_product_nondegenerate.canonical_cohomology_cap_evaluation_comparison.betti_hc_cochain_comparison
public import Other.AlgebraicGeometry.Cohomology.SingularComparison
public import Other.AlgebraicGeometry.Hodge.Filtration
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff
public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.Algebra.Category.ModuleCat.Adjunctions
public import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
public import Mathlib.Algebra.Field.ULift
public import Mathlib.Algebra.Homology.Monoidal
public import Mathlib.Algebra.Homology.ShortComplex.Linear
public import Mathlib.AlgebraicTopology.SimplicialCategory.SimplicialObject
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.CategoryTheory.Groupoid.VertexGroup
public import Mathlib.CategoryTheory.Linear.FunctorCategory
public import Mathlib.CategoryTheory.Monoidal.Braided.Opposite
public import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.Coalgebra.Basic
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
public import Mathlib.Topology.ContinuousMap.Star
public import Other.AlgebraicGeometry.ComplexPoint.Basic
public import TauCeti.Algebra.Category.ModuleCat.Algebra
public import TauCeti.AlgebraicTopology.Singular.Contractible
public import TauCeti.AlgebraicTopology.TopologicalSimplex
public import TauCeti.CategoryTheory.Sites.Limits
public import TauCeti.Topology.Algebra.Module.FiniteDimension
public import TauCeti.Topology.Sheaves.Flasque.Basic
import HodgeAtoms.Nodes.ROOT.rational_fourfold_degree_four_algebraicity.betti_comparison_naturality
import HodgeAtoms.Nodes.ROOT.rational_fourfold_degree_four_algebraicity.hodge_classes_pullback

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint CategoryTheory

namespace HodgeAtoms

/-- Sheaf pullback preserves Hodge classes and intertwines comparisons. -/
@[blueprint "blowdown_hodge_pullback"]
theorem blowdown_hodge_pullback
    (V W : Over (Spec (CommRingCat.of ℂ))) [AlgebraicGeometry.IsIntegral V.left] [AlgebraicGeometry.IsIntegral W.left]
    [IsLocallyNoetherian V.left] [IsLocallyNoetherian W.left]
    [IsProjective V.hom] [IsProjective W.hom]
    [LocallyOfFiniteType V.hom] [LocallyOfFiniteType W.hom]
    [Smooth V.hom] [Smooth W.hom]
    [T2Space (ComplexPoint V)]
    [∀ U : TopologicalSpace.Opens (ComplexPoint V), ParacompactSpace U]
    [T2Space (ComplexPoint W)]
    [∀ U : TopologicalSpace.Opens (ComplexPoint W), ParacompactSpace U]
    (f : W ⟶ V) :
    let T_V := TopCat.of (ComplexPoint V)
    let T_W := TopCat.of (ComplexPoint W)
    let cochainComparison := Classical.choose (betti_hc_cochain_comparison ℚ)
    let cohomologyComparison_V :=
      (HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) 4).mapIso
        (cochainComparison T_V)
    let cohomologyComparison_W :=
      (HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) 4).mapIso
        (cochainComparison T_W)
    let e_V := (rationalCohomologyLinearEquivSingularCohomology V 4).trans
      cohomologyComparison_V.toLinearEquiv.symm
    let e_W := (rationalCohomologyLinearEquivSingularCohomology W 4).trans
      cohomologyComparison_W.toLinearEquiv.symm
    let fTop : TopCat.of (ComplexPoint W) ⟶ TopCat.of (ComplexPoint V) :=
      complexAnalytification.map f
    let tauPull := (TopCat.singularCohomologyMap fTop 4).hom
    let sheafPull :=
      e_W.symm.toLinearMap.comp (tauPull.comp e_V.toLinearMap)
    (∀ a, e_W.toLinearMap (sheafPull a) = tauPull (e_V.toLinearMap a)) ∧
      (∀ a, a ∈ hodgeClasses ℚ V 2 → sheafPull a ∈ hodgeClasses ℚ W 2) := by
  intro T_V T_W cochainComparison cohomologyComparison_V cohomologyComparison_W e_V e_W fTop
    tauPull sheafPull
  refine ⟨fun a => e_W.apply_symm_apply _, fun a ha => ?_⟩
  have hsq : cohomologyComparison_W.toLinearEquiv (tauPull (e_V a)) =
      AlgebraicTopology.Singular.cohomologyMap ℚ 4 fTop
        (rationalCohomologyLinearEquivSingularCohomology V 4 a) := by
    refine (chosenBettiComparison_naturality fTop 4 (e_V a)).trans ?_
    exact congrArg _ (cohomologyComparison_V.toLinearEquiv.apply_symm_apply _)
  have hf : fTop = TopCat.ofHom (Point.continuousMap f) := TopCat.ext (fun _ => rfl)
  have hmem := cohomologyMap_mem_hodgeClasses V W f 2 a (by with_reducible_and_instances exact ha)
  have hpull : sheafPull a = (rationalCohomologyLinearEquivSingularCohomology W 4).symm
      (AlgebraicTopology.Singular.cohomologyMap ℚ 4 fTop
        (rationalCohomologyLinearEquivSingularCohomology V 4 a)) :=
    congrArg (rationalCohomologyLinearEquivSingularCohomology W 4).symm hsq
  rw [hpull, hf]
  with_reducible_and_instances exact hmem

end HodgeAtoms
