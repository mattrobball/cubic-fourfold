module

public import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.graded_cohomology_ring_public.singularCohomologyGSemiring

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_restrictions.coefficient_equivariance.betti_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.restricted_product.complex_betti_transport_public.complexBettiToTauCeti
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.componentwise_betti_hodge_piece.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.smooth_projective_betti_hodge_structure.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_restrictions.hodge_weight_spaces.abstract_fixed_span.span_le_fixed
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.rational_hodge_classes_fixed.fixed_subspace.abstract_complex_fixed_subspace.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.smooth_projective_betti_hodge_structure
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.complex_point_action_hom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.birkhoff_block_matrix
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.center_map_jacobian.linear_inversion.basic

public section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory
open scoped DirectSum TensorProduct
open HodgeAtoms.TwistInvariance
namespace HodgeAtoms

/-- The Hodge group action transported to ordinary complex cohomology
fixes the unit because it comes from the rational degree-zero summand. -/
theorem eulerBetti_action_one (X : SmoothProjectiveComplexVariety) :
    let T := TopCat.of (ComplexPoint X.over)
    let V := ⨁ d : ℕ, (Cohomology ℚ T d : Type)
    letI : FiniteDimensional ℚ V := (componentwiseBettiHodgeFacts X.over).1
    let D := smoothProjectiveBettiHodgeStructure X.over
    let E := eulerBettiComparison X
    let c := complexBettiToTauCeti T
    ∀ pt, let g : OrdinaryCohomologyRing (ComplexPoint X.over) ℂ ≃ₗ[ℂ]
      OrdinaryCohomologyRing (ComplexPoint X.over) ℂ := (c.symm.trans ((E.symm.trans
      (hodgeGroupComplexPointActionHom V D pt)).trans E)).trans c
    g 1 = 1 := by
  intro T V D E c pt g
  let : FiniteDimensional ℚ V := (componentwiseBettiHodgeFacts X.over).1
  let u0 : Cohomology ℚ T 0 :=
    (((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) 0).mapIso
      (bettiHcCochainIso ℚ T).symm).toLinearEquiv.symm
      (TopCat.singularCohomologyZeroOne (k := ℚ) T))
  let u : V := DirectSum.lof ℚ ℕ (fun k => Cohomology ℚ T k) 0 u0
  have hu : c (E ((1 : ℂ) ⊗ₜ[ℚ] u)) = (1 : OrdinaryCohomologyRing (ComplexPoint X.over) ℂ) := by
    rw [one_ordinaryCohomologyRing]
    exact complexBettiToTauCeti_eulerBettiComparison_unit X
  have hm : (1 : ℂ) ⊗ₜ[ℚ] u ∈ D.piece (0, 0) := by
    rw [smoothProjectiveBettiHodgeStructure_piece X.over]
    exact degreeZero_mem_componentwiseBettiHodgePiece X.over u0
  have hf : (1 : ℂ) ⊗ₜ[ℚ] u ∈ Offline.hodgeGroupComplexFixedSubspace V D :=
    hodgeGroupDiagonalSpan_le_fixedSubspace V D (Submodule.subset_span
      ⟨⟨u, (le_iSup (fun p : ℤ => D.piece (p, p)) 0) hm⟩, rfl⟩)
  have h := (Offline.mem_hodgeGroupComplexFixedSubspace_iff V D _).1 hf pt
  rw [← hu]
  simp only [g, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply, h]

end HodgeAtoms
