module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_restrictions.coefficient_equivariance.betti_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.restricted_product.complex_betti_transport_public.complexBettiToTauCeti
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_frame
public import HodgeAtoms.Nodes.«def».iritani.geometric_fourier_unit_factorization
public import HodgeAtoms.Nodes.«def».iritani.iritani_base_euler_series
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data_public.masterCenterNormalData
public import HodgeAtoms.Nodes.«def».algebraic_bundle_chern_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_restrictions.coefficient_equivariance.correlator_invariant.comparison_insertion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_product_hodge_equivariance.bulk_correlator_insertion.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_correlators.perm
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.ordinary_fs_inputs_exist
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists.chern_nonzero.top_chern_formula.flag_pullback_injective.rank_two_projective_bundle_left_inverse.child1.api.cochain_cup_compatibility.rationalCohomologyTauCetiEquiv_cup
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.chern_cycle_classes_fixed_algebraic_chern_piece
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.chern_cycle_classes_fixed_normal_chern_identification.complexification
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.complexify.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization.actual_cohomology_coefficient_ulift_iso.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.center_variety.smooth_connected_projective.closed_subscheme_projective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data_public.masterCenterNormalData.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_fixed_decomposition.hodge_adapted_rational_basis_exists.unit_comparison
import HodgeAtoms.Nodes.«def».topological_vector_bundle_on_points.api
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.graded_cohomology_ring_public.singularCohomologyGSemiring.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.initial_hodge_invariance.mirror_maps_fixed.base_mirror_origin_fixed.raw_euler_origin
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.initial_hodge_invariance.mirror_maps_fixed.base_mirror_origin_fixed.origin_ample
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.initial_hodge_invariance.mirror_maps_fixed.base_mirror_origin_fixed.origin_gysin
import HodgeAtoms.Nodes.ROOT.cubic_ambient_surface_classes.betti_weil.betti_global_sections

public noncomputable section

open AlgebraicGeometry CategoryTheory AlgebraicTopology.Singular
open HodgeAtoms.TwistInvariance
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj DirectSum TensorProduct
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots

namespace HodgeAtoms

set_option cleanup.letToHave false

local notation "Torus" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)

/-- The coefficient at Laurent exponent -1 of the first positive base Euler coefficient is nonzero. -/
theorem baseOrigin_linear_ne_zero
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (n r : ℕ) [SmoothOfRelativeDimension n X.over.hom]
    [SmoothOfRelativeDimension (n - r) (I.subschemeι ≫ X.over.hom)]
    (hr : 2 ≤ r) (hrn : r ≤ n)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I
      ⟨Torus, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩) :
    (PowerSeries.coeff 1 (iritaniBaseEulerSeries X I n r hr hrn codimension)).coeff (-1) ≠ 0 := by
  classical
  let cn := masterCenterNormalData X I r hr codimension
  let iotaTop : TopCat.of (ComplexPoint cn.1.over) ⟶ TopCat.of (ComplexPoint X.over) :=
    TopCat.ofHom (Point.continuousMap (cn.2.1.hom ≫ Over.homMk I.subschemeι rfl))
  let f : cn.1.over ⟶ X.over := cn.2.1.hom ≫ Over.homMk I.subschemeι rfl
  let : SmoothOfRelativeDimension (n - r) cn.1.over.hom := by
    change SmoothOfRelativeDimension (n - r) (I.subschemeι ≫ X.over.hom)
    infer_instance
  let := complexChartRealCharts n (ComplexPoint X.over)
  let := complexChartRealCharts (n - r) (ComplexPoint cn.1.over)
  let oX := complexChartTauOrientationData n (ComplexPoint X.over)
  let oZ := complexChartTauOrientationData (n - r) (ComplexPoint cn.1.over)
  let : AlgebraicGeometry.IsIntegral cn.1.over.left := cn.1.isIntegral
  let : IsProjective cn.1.over.hom := cn.1.projective
  let : Smooth cn.1.over.hom := SmoothOfRelativeDimension.smooth (n := n - r) (f := cn.1.over.hom)
  have : IsIso cn.2.1.hom.left := inferInstance
  have hfci : IsClosedImmersion f.left := by
    change IsClosedImmersion (cn.2.1.hom.left ≫ I.subschemeι)
    infer_instance
  let : AlgebraicGeometry.IsIntegral X.over.left := X.isIntegral
  let : IsProjective X.over.hom := X.projective
  obtain ⟨a, ha⟩ := baseOrigin_ample_restriction cn.1.over X.over (n - r) n f
  rw [baseEuler_positive_coeff X I n r hr hrn codimension g 1 one_pos (-1)]
  set cn' := masterCenterNormalData X I r hr codimension with hcn'
  dsimp only
  simp only [Nat.cast_one, Nat.sub_self, List.range_zero, List.map_nil, List.prod_nil,
    Polynomial.coeff_one, Nat.factorial_one, Nat.cast_one, inv_one, one_smul]
  rw [show (-1 : ℤ) + 1 = (0 : ℤ) from rfl, Int.toNat_zero,
    ite_eq_left (le_refl 0), ite_eq_left (rfl : (0 : ℕ) = 0)]
  have hZc : (1 : OrdinaryCohomologyRing (ComplexPoint cn'.fst.over) ℂ) =
      DirectSum.lof ℂ ℕ
        (fun n => ↥((TopCat.of (ComplexPoint cn'.fst.over)).singularCohomology
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n))
        0 (TopCat.singularCohomologyZeroOne (k := ℂ)
          (TopCat.of (ComplexPoint cn'.fst.over))) :=
    (((DirectSum.one_def
          (fun n => ↥((TopCat.of (ComplexPoint cn'.fst.over)).singularCohomology
            (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n))).trans
        (congrArg _ (singularCohomology_gOne_eq _ ℂ))).trans
      (DirectSum.lof_eq_of ℂ ℕ _ 0 _).symm)
  have : PathConnectedSpace (ComplexPoint cn.1.over) :=
    BettiWeil.pathConnectedSpace_complexPoint_of_isIntegral cn.1.over
  intro h
  simp only [hZc] at h
  rw [DirectSum.toModule_lof, LinearMap.comp_apply, DirectSum.lof_eq_of] at h
  have hgys : bettiOrientedGysinPushforward ℂ (2 * (n - r)) (2 * n)
      (ComplexPoint cn.1.over) (ComplexPoint X.over) oZ oX iotaTop 0 (0 + 2 * r)
      (by omega) ((TopCat.of (ComplexPoint cn.1.over)).singularCohomologyZeroOne (k := ℂ)) = 0 :=
    (DirectSum.of_injective (β := fun d : ℕ => ((TopCat.of (ComplexPoint X.over)).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) d : Type)) (0 + 2 * r))
      (h.trans (map_zero _).symm)
  exact baseOrigin_gysin_one_ne_zero (d := 2 * (n - r)) (x := 2 * n) (t := 0 + 2 * r)
    oZ oX iotaTop (by omega) a ha hgys

end HodgeAtoms
