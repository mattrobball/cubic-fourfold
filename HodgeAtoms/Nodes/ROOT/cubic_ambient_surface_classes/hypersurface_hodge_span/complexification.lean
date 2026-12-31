module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.rational_fourfold_degree_four_algebraicity.fourfold_sheaf_to_singular_cohomology_equiv
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.complexify
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class
public import Other.AlgebraicGeometry.Hodge.Filtration
public import Other.AlgebraicGeometry.ComplexPoint.SmoothConnected
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff
import HodgeAtoms.Nodes.ROOT.rational_fourfold_degree_four_algebraicity.fourfold_sheaf_to_singular_cohomology_equiv.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.divisor_lift
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.hc_hodge_piece_comparison
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison.chosen_witness_transport_eq

public section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint CategoryTheory
open scoped Manifold ContDiff

namespace HodgeAtoms

/-- A rational singular class of degree four on a smooth projective complex fourfold whose sheaf
form is a Hodge class has complexification of type `(2,2)` in smooth forms. -/
theorem rationalToComplex_mem_two_two_of_hodgeClass
    (Y : Over (Spec (CommRingCat.of ℂ)))
    [AlgebraicGeometry.IsIntegral Y.left] [IsLocallyNoetherian Y.left] [IsProjective Y.hom]
    [LocallyOfFiniteType Y.hom] [LocallyOfFiniteType (Y.left ↘ Spec (CommRingCat.of ℂ))]
    [Smooth Y.hom] [SmoothOfRelativeDimension 4 Y.hom] [T2Space (ComplexPoint Y)]
    [∀ U : TopologicalSpace.Opens (ComplexPoint Y), ParacompactSpace U]
    [IsManifold 𝓘(ℝ, Fin 4 → ℂ) ∞ (ComplexPoint Y)]
    (x : (TopCat.of (ComplexPoint Y)).singularCohomology
      (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 4)
    (hx : (fourfoldSheafToSingularCohomologyEquiv Y 4).symm x ∈ hodgeClasses ℚ Y 2) :
    rationalToComplexCohomology (TopCat.of (ComplexPoint Y)) 4 x ∈
      (deRhamClass (E := Fin 4 → ℂ) (ComplexPoint Y)).2 2 2 := by
  have : SecondCountableTopology (ComplexPoint Y) :=
    ChartedSpace.secondCountable_of_sigmaCompact (Fin 4 → ℂ) (ComplexPoint Y)
  have h1 : (fourfoldSheafToSingularCohomologyEquiv Y 4).symm x =
      ((rationalCohomologyLinearEquivSingularCohomology Y 4).trans
        (cochainModelComparison ℚ (TopCat.of (ComplexPoint Y)) 4).toLinearEquiv).symm x := by
    rw [fourfoldSheafToSingularCohomologyEquiv_eq]
    simp only [LinearEquiv.symm_trans_apply, LinearEquiv.symm_symm]
    exact congrArg _ (chosenWitnessTransportEq (TopCat.of (ComplexPoint Y)) 4 x)
  have h2 := rationalCohomology_to_deRham_comparison Y 4 4 x
  have h3 : fieldToDeRhamCohomologyLinear ℚ Y 4
      ((fourfoldSheafToSingularCohomologyEquiv Y 4).symm x) ∈ hodgePiece Y 2 2 4 :=
    Submodule.mem_comap.mp hx
  rw [h1, h2] at h3
  have h4 : singularToDeRhamComparison Y 4
      (rationalToComplexCohomology (TopCat.of (ComplexPoint Y)) 4 x) ∈
      ((deRhamClass (E := Fin 4 → ℂ) (ComplexPoint Y)).2 2 2).map
        (singularToDeRhamComparison Y (2 + 2)).toLinearMap := by
    rw [singularToDeRhamComparison_hodgePiece 4 Y 2 2]
    exact h3
  obtain ⟨w, hw, hwx⟩ := h4
  have hwx' : w = rationalToComplexCohomology (TopCat.of (ComplexPoint Y)) 4 x :=
    (singularToDeRhamComparison Y 4).injective hwx
  exact hwx' ▸ hw

end HodgeAtoms
