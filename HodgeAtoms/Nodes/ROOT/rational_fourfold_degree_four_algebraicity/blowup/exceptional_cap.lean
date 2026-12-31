module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.rational_fourfold_degree_four_algebraicity.hodge_algebraic
public import HodgeAtoms.Nodes.ROOT.rational_fourfold_degree_four_algebraicity.hodge_classes_pullback
public import HodgeAtoms.Nodes.ROOT.rational_fourfold_degree_four_algebraicity.fourfold_cycle_transport_of_iso.complex_point_rational_cap
public import HodgeAtoms.Nodes.ROOT.rational_fourfold_degree_four_algebraicity.fourfold_cycle_transport_of_iso.complex_point_rational_cap.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.dec
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.dec.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.complex_chart_tau_orientation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.twist_invarianceChild3
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.exceptional_hodge_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.exceptional_hodge_morphism.decomposition_hodge_map.cup_step_lof_mem
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.exceptional_hodge_morphism.decomposition_hodge_map.center_pullback_hodge_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.cycle_class_hodge.component_class_hodge.poincare_dual_pushforward_pairing.cup_cap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.dimension_drop_vanishing.projective_homology_bound
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.graded_cohomology_ring_public.singularCup_one_gradedMonoid_mk
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison.api.rational_naturality
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.pullback_hodge_morphism.analytic_blowup_map.blowup_projectivity
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.center_variety.smooth_connected_projective.closed_subscheme_projective
public import HodgeAtoms.Nodes.«def».iritani.master_exceptional_proj
public import HodgeAtoms.Nodes.Concepts.ComplexOrientedGysinPushforward
import HodgeAtoms.Nodes.Concepts.ComplexOrientedGysinPushforward.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.exceptional_divisor_submanifold.exceptional_divisor_smooth.exceptional_divisor_nonempty_integral
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.blowup_steps.blowup_integral
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_exceptional_divisor_is_effective_cartier
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.exceptional_gysin_self_intersection.cartier_divisor_restricted_bundle
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.tangent_first_chern_classChild1
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class
import HodgeConjecture.Mathlib.Topology.KrullDimension
import Hironaka.Scheme.FiniteType
import StacksFrontier.AlgebraicGeometry.Blowup.Transform.Integral
import HodgeConjecture.Lemmas.AlgebraicGeometry.Smooth.PointwiseDimension
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
import HodgeConjecture.Definitions.AlgebraicTopology.Singular.Cohomology
import Mathlib.Algebra.Module.ULift
public import HodgeAtoms.Nodes.ROOT.rational_fourfold_degree_four_algebraicity.blowup.exceptional_divisor_integral
public import HodgeAtoms.Nodes.ROOT.rational_fourfold_degree_four_algebraicity.blowup.blowup_scheme_integral
import HodgeAtoms.Nodes.ROOT.rational_fourfold_degree_four_algebraicity.blowup.homology_vanishing
import HodgeAtoms.Nodes.ROOT.rational_fourfold_degree_four_algebraicity.blowup.gysin_pushforward_nat_cap
import HodgeAtoms.Nodes.ROOT.rational_fourfold_degree_four_algebraicity.blowup.exceptional_zero
import HodgeAtoms.Nodes.ROOT.rational_fourfold_degree_four_algebraicity.blowup.exceptional_one

public section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint CategoryTheory
open AlgebraicTopology.Singular
open scoped DirectSum TensorProduct Manifold ContDiff

namespace HodgeAtoms

theorem blowupExceptional_cap
    (V : Over (Spec (CommRingCat.of ℂ))) [AlgebraicGeometry.IsIntegral V.left]
    [IsProjective V.hom] [Smooth V.hom] [SmoothOfRelativeDimension 4 V.hom]
    (C : V.left.IdealSheafData) (r : ℕ)
    [AlgebraicGeometry.IsIntegral C.subscheme]
    [SmoothOfRelativeDimension (4 - r) (C.subschemeι ≫ V.hom)]
    (hr : 2 ≤ r) (hrn : r ≤ 4)
 :
    let YX : Over (Spec (CommRingCat.of ℂ)) := Over.mk V.hom
    let YZ : Over (Spec (CommRingCat.of ℂ)) := Over.mk (C.subschemeι ≫ V.hom)
    let YB : Over (Spec (CommRingCat.of ℂ)) := Over.mk (C.blowUpπ ≫ V.hom)
    let YD : Over (Spec (CommRingCat.of ℂ)) :=
      Over.mk (C.exceptionalDivisor.subschemeι ≫ C.blowUpπ ≫ V.hom)
    let jOver : YD ⟶ YB := Over.homMk C.exceptionalDivisor.subschemeι (by dsimp [YB, YD])
    let πOver : YD ⟶ YZ := masterExceptionalProj YX C
    letI : SmoothOfRelativeDimension 4 YB.hom :=
      AlgebraicGeometry.smoothOfRelativeDimension_blowUpπ_comp V.hom 4 r C hrn
    letI : Smooth YB.hom := SmoothOfRelativeDimension.smooth (n := 4) (f := YB.hom)
    letI : IsProjective YX.hom := by dsimp [YX]; infer_instance
    letI : IsProjective YB.hom := (HodgeAtoms.blowup_projectivity (X := YX) C).2
    letI : SmoothOfRelativeDimension 3 YD.hom :=
      AlgebraicGeometry.smoothOfRelativeDimension_exceptional V.hom 4 r C hrn
    letI : Smooth YD.hom := SmoothOfRelativeDimension.smooth (n := 3) (f := YD.hom)
    letI : IsProjective YD.hom :=
      HodgeAtoms.closedSubscheme_isProjective ℂ YB.hom C.exceptionalDivisor.subschemeι
    letI : AlgebraicGeometry.IsIntegral YD.left :=
      exceptionalDivisor_isIntegral V C r hr hrn
    letI : AlgebraicGeometry.IsIntegral YB.left :=
      blowupScheme_isIntegral V C r hr hrn
    letI : Smooth YZ.hom :=
      SmoothOfRelativeDimension.smooth (n := 4 - r) (f := C.subschemeι ≫ V.hom)
    letI : IsProjective YZ.hom :=
      HodgeAtoms.closedSubscheme_isProjective ℂ V.hom C.subschemeι
    letI : AlgebraicGeometry.IsIntegral YZ.left :=
      (inferInstance : AlgebraicGeometry.IsIntegral C.subscheme)
    let TZ : TopCat := TopCat.of (ComplexPoint YZ)
    let TD : TopCat := TopCat.of (ComplexPoint YD)
    let TB : TopCat := TopCat.of (ComplexPoint YB)
    ∀ (l : ℕ) (hl : l ≤ r - 2) (hl1 : l ≤ 1)
      (β : Cohomology ℚ TZ (4 - 2 * l - 2)),
      ((1 : ℂ) ⊗ₜ[ℚ] (DirectSum.lof ℚ ℕ
        (fun k => (Cohomology ℚ TZ k : Type)) (4 - 2 * l - 2) β) ∈
        (canonicalRationalHodgeStructure YZ).piece ((1 : ℤ) - l, (1 : ℤ) - l)) →
      ∃ y : Cohomology ℚ TD 2,
        ((1 : ℂ) ⊗ₜ[ℚ] (DirectSum.lof ℚ ℕ
          (fun k => (Cohomology ℚ TD k : Type)) 2 y) ∈
        (canonicalRationalHodgeStructure YD).piece (1, 1)) ∧
        complexPointRationalCap YB 4 2 (by decide)
          ((cochainModelComparison ℚ TB 4).hom.hom
            (blowupDecompositionExceptional V.hom 4 r C hr hrn l 4 (by omega) β)) =
          homologyMap ℚ 4 (complexAnalytification.map jOver)
            (complexPointRationalCap YD 3 2 (by decide)
              ((cochainModelComparison ℚ TD 2).hom.hom y)) ∧
        homologyMap ℚ 4 (complexAnalytification.map πOver)
          (complexPointRationalCap YD 3 2 (by decide)
            ((cochainModelComparison ℚ TD 2).hom.hom y)) = 0 := by
  intro YX YZ YB YD jOver πOver TZ TD TB l hl hl1 β hβ
  letI instYZsmooth : Smooth YZ.hom :=
    SmoothOfRelativeDimension.smooth (n := 4 - r) (f := C.subschemeι ≫ V.hom)
  letI instYZproj : IsProjective YZ.hom :=
    HodgeAtoms.closedSubscheme_isProjective ℂ V.hom C.subschemeι
  letI instYZint : AlgebraicGeometry.IsIntegral YZ.left :=
    (inferInstance : AlgebraicGeometry.IsIntegral C.subscheme)
  letI instYBdim : SmoothOfRelativeDimension 4 YB.hom :=
    AlgebraicGeometry.smoothOfRelativeDimension_blowUpπ_comp V.hom 4 r C hrn
  letI instYBsmooth : Smooth YB.hom := SmoothOfRelativeDimension.smooth (n := 4) (f := YB.hom)
  letI instYXproj : IsProjective YX.hom := by dsimp [YX]; infer_instance
  letI instYBproj : IsProjective YB.hom := (HodgeAtoms.blowup_projectivity (X := YX) C).2
  letI instYDdim : SmoothOfRelativeDimension 3 YD.hom :=
    AlgebraicGeometry.smoothOfRelativeDimension_exceptional V.hom 4 r C hrn
  letI instYDsmooth : Smooth YD.hom := SmoothOfRelativeDimension.smooth (n := 3) (f := YD.hom)
  letI instYDproj : IsProjective YD.hom :=
    HodgeAtoms.closedSubscheme_isProjective ℂ YB.hom C.exceptionalDivisor.subschemeι
  letI instYDint : AlgebraicGeometry.IsIntegral YD.left :=
    exceptionalDivisor_isIntegral V C r hr hrn
  letI instYBint : AlgebraicGeometry.IsIntegral YB.left :=
    blowupScheme_isIntegral V C r hr hrn
  have hl01 : l = 0 ∨ l = 1 := by omega
  rcases hl01 with rfl | rfl
  · have h0 := blowupExceptional_zero V C r hr hrn β hβ
    rcases h0 with ⟨hyHodge, hdec0, hpush0⟩
    let y0 : Cohomology ℚ TD 2 :=
      cohomologyMap ℚ 2 (TopCat.ofHom (Point.continuousMap πOver)) β
    refine ⟨y0, ?_, ?_, ?_⟩
    · exact hyHodge
    · have h5 := gysinPushforwardNat_cap_eq YD YB jOver y0
      rw [hdec0]
      exact h5
    · exact hpush0
  · have h1 := blowupExceptional_one V C r hr hrn β hβ
    rcases h1 with ⟨y, hyHodge, hdec1⟩
    refine ⟨y, ?_, ?_, ?_⟩
    · exact hyHodge
    · have h5 := gysinPushforwardNat_cap_eq YD YB jOver y
      rw [hdec1]
      exact h5
    · have hr3 : 3 ≤ r := by omega
      haveI hYZdim : SmoothOfRelativeDimension (4 - r) YZ.hom :=
        (inferInstance : SmoothOfRelativeDimension (4 - r) (C.subschemeι ≫ V.hom))
      have hzero := singularHomology_eq_zero_of_dim YZ (4 - r) 4 (by omega)
      exact hzero (homologyMap ℚ 4 (complexAnalytification.map πOver)
        (complexPointRationalCap YD 3 2 (by decide)
          ((cochainModelComparison ℚ TD 2).hom.hom y)))

end HodgeAtoms
