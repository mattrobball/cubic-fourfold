module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.complexify
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveParacompact
public import Other.AlgebraicGeometry.Hodge.Filtration
public import Other.AlgebraicGeometry.Cohomology.SingularComparison
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.hc_hodge_piece_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.exceptional_hodge_morphism.decomposition_hodge_map.singular_to_de_rham_j_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.complexify.api
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison.chosen_witness_transport_eq

public section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint CategoryTheory
open scoped Manifold ContDiff TensorProduct

attribute [local instance 2000] ModuleCat.Algebra.instLinear

namespace HodgeAtoms

set_option maxRecDepth 4096 in
/-- On a smooth projective complex fourfold, a rational degree-four class whose de Rham class lies
in the Hodge piece of bidegree `(2,2)` has complexification in the space of classes of closed
`(2,2)` forms. -/
@[blueprint "betti_hodge_of_hodge_piece"]
theorem rationalToComplexCohomology_mem_of_mem_hodgePiece
    (X : Over (Spec (CommRingCat.of ℂ)))
    [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [SmoothOfRelativeDimension 4 X.hom]
    [IsProjective X.hom] [CompactSpace (ComplexPoint X)] [T2Space (ComplexPoint X)]
    [IsManifold 𝓘(ℝ, Fin 4 → ℂ) ∞ (ComplexPoint X)]
    [∀ U : TopologicalSpace.Opens (ComplexPoint X), ParacompactSpace U]
    (c : (TopCat.of (ComplexPoint X)).singularCohomology
      (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 4)
    (hc : fieldToDeRhamCohomologyLinear ℚ X 4
      ((rationalCohomologyLinearEquivSingularCohomology X 4).symm
        ((cochainModelComparison ℚ (TopCat.of (ComplexPoint X)) 4).inv c)) ∈
      hodgePiece X 2 2 4) :
    rationalToComplexCohomology (TopCat.of (ComplexPoint X)) 4 c ∈
      (deRhamClass (E := Fin 4 → ℂ) (ComplexPoint X)).2 2 2 := by
  have h1 : singularToDeRhamComparison X 4
        (rationalToComplexCohomology (TopCat.of (ComplexPoint X)) 4 c) =
      fieldToDeRhamCohomologyLinear ℚ X 4
        ((rationalCohomologyLinearEquivSingularCohomology X 4).symm
          ((cochainModelComparison ℚ (TopCat.of (ComplexPoint X)) 4).inv c)) := by
    rw [rationalToComplexCohomology_apply]
    refine (singularToDeRhamComparison_j_eq X 4 c).trans ?_
    rw [LinearMap.liftBaseChange_one_tmul]
    exact congrArg (fun y => fieldToDeRhamCohomologyLinear ℚ X 4
      ((rationalCohomologyLinearEquivSingularCohomology X 4).symm y))
      (chosenWitnessTransportEq (TopCat.of (ComplexPoint X)) 4 c)
  have h2 : ((deRhamClass (E := Fin 4 → ℂ) (ComplexPoint X)).2 2 2).map
      (singularToDeRhamComparison X 4).toLinearMap = hodgePiece X 2 2 4 := by
    simpa only [Nat.reduceAdd, Nat.cast_ofNat] using
      singularToDeRhamComparison_hodgePiece 4 X 2 2
  rw [← h1, ← h2] at hc
  obtain ⟨y, hy, he⟩ := Submodule.mem_map.1 hc
  rwa [(singularToDeRhamComparison X 4).injective he] at hy

end HodgeAtoms
