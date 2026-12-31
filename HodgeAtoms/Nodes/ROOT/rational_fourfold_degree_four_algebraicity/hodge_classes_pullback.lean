module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.twist_invarianceChild3
public import Other.AlgebraicGeometry.Cohomology.SingularComparison
public import HodgeConjecture.Definitions.AlgebraicGeometry.Hodge.Filtration
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.twist_invarianceChild3.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.twist_invarianceChild2.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.componentwise_betti_integral
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.chern_cycle_classes_fixed_helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.exceptional_hodge_morphism.decomposition_hodge_map.base_pullback_total_preserves

public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open AlgebraicTopology.Singular
open scoped DirectSum TensorProduct

namespace HodgeAtoms

/-- A rational singular class in the diagonal `(p, p)` piece of the canonical rational Hodge
structure is a Hodge class of codimension `p` in sheaf form. -/
theorem mem_hodgeClasses_of_canonicalPiece
    (Y : Over (Spec (CommRingCat.of ℂ))) [AlgebraicGeometry.IsIntegral Y.left] [Smooth Y.hom]
    [IsProjective Y.hom] [T2Space (ComplexPoint Y)]
    [∀ U : TopologicalSpace.Opens (ComplexPoint Y), ParacompactSpace U] (p : ℕ)
    (x : Cohomology ℚ (TopCat.of (ComplexPoint Y)) (2 * p))
    (hx : (1 : ℂ) ⊗ₜ[ℚ] (DirectSum.lof ℚ ℕ
        (fun k => Cohomology ℚ (TopCat.of (ComplexPoint Y)) k) (2 * p) x) ∈
      (canonicalRationalHodgeStructure Y).piece ((p : ℤ), (p : ℤ))) :
    (rationalCohomologyLinearEquivSingularCohomology Y (2 * p)).symm x ∈ hodgeClasses ℚ Y p := by
  rw [canonicalRationalHodgeStructure_piece_nat] at hx
  simp only [Submodule.mem_comap] at hx
  rw [TwistInvariance.totalBettiToDeRham_tmul_lof, one_smul] at hx
  have hpp : p + p = 2 * p := by ring
  rw [hpp] at hx
  obtain ⟨w, hw, hwx⟩ := hx
  have hwx' := DirectSum.of_injective (2 * p) hwx
  rw [hwx'] at hw
  exact hw

/-- Pullback in rational singular cohomology along a morphism of integral smooth projective
complex varieties sends Hodge classes of codimension `p` to Hodge classes of codimension `p`. -/
theorem cohomologyMap_mem_hodgeClasses
    (V W : Over (Spec (CommRingCat.of ℂ)))
    [AlgebraicGeometry.IsIntegral V.left] [Smooth V.hom] [IsProjective V.hom]
    [T2Space (ComplexPoint V)] [∀ U : TopologicalSpace.Opens (ComplexPoint V), ParacompactSpace U]
    [AlgebraicGeometry.IsIntegral W.left] [Smooth W.hom] [IsProjective W.hom]
    [T2Space (ComplexPoint W)] [∀ U : TopologicalSpace.Opens (ComplexPoint W), ParacompactSpace U]
    (f : W ⟶ V) (p : ℕ) (a : H^(2 * p)(V; ℚ)) (ha : a ∈ hodgeClasses ℚ V p) :
    (rationalCohomologyLinearEquivSingularCohomology W (2 * p)).symm
        (cohomologyMap ℚ (2 * p) (TopCat.ofHom (Point.continuousMap f))
          (rationalCohomologyLinearEquivSingularCohomology V (2 * p) a)) ∈
      hodgeClasses ℚ W p := by
  have hx : (rationalCohomologyLinearEquivSingularCohomology V (2 * p)).symm
      (rationalCohomologyLinearEquivSingularCohomology V (2 * p) a) ∈ hodgeClasses ℚ V p := by
    rw [LinearEquiv.symm_apply_apply]
    with_reducible_and_instances exact ha
  generalize rationalCohomologyLinearEquivSingularCohomology V (2 * p) a = x at hx ⊢
  have hV : (1 : ℂ) ⊗ₜ[ℚ] (DirectSum.lof ℚ ℕ
        (fun k => Cohomology ℚ (TopCat.of (ComplexPoint V)) k) (2 * p) x) ∈
      (canonicalRationalHodgeStructure V).piece ((p : ℤ), (p : ℤ)) := by
    have h := hodgeClassesCanonicalPiece V p x
    exact h (by with_reducible_and_instances exact hx)
  rw [← TwistInvariance.componentwiseBettiIntegral] at hV
  have hW := basePullbackTotalPreserves V W f ((p : ℤ), (p : ℤ))
    (Submodule.mem_map_of_mem hV)
  rw [TwistInvariance.componentwiseBettiIntegral, LinearMap.baseChange_tmul,
    DirectSum.lmap_lof] at hW
  exact mem_hodgeClasses_of_canonicalPiece W p _ hW

end HodgeAtoms
