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
import TauCeti.Algebra.Polynomial.Laurent.Coeff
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

public noncomputable section

open AlgebraicGeometry CategoryTheory AlgebraicTopology.Singular
open HodgeAtoms.TwistInvariance
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj DirectSum TensorProduct
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots

namespace HodgeAtoms

set_option cleanup.letToHave false

local notation "Torus" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)

/-- Such a pair of automorphisms fixes every coefficient of the Euler series. -/
theorem baseEuler_coeff_fixed
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (n r : ℕ) [SmoothOfRelativeDimension n X.over.hom]
    [SmoothOfRelativeDimension (n - r) (I.subschemeι ≫ X.over.hom)]
    (hr : 2 ≤ r) (hrn : r ≤ n)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I
      ⟨Torus, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩) :
    let cn := masterCenterNormalData X I r hr codimension
    let iotaTop : TopCat.of (ComplexPoint cn.1.over) ⟶ TopCat.of (ComplexPoint X.over) :=
      TopCat.ofHom (Point.continuousMap (cn.2.1.hom ≫ Over.homMk I.subschemeι rfl))
    letI : SmoothOfRelativeDimension (n - r) cn.1.over.hom := by
      change SmoothOfRelativeDimension (n - r) (I.subschemeι ≫ X.over.hom)
      infer_instance
    letI := complexChartRealCharts n (ComplexPoint X.over)
    letI := complexChartRealCharts (n - r) (ComplexPoint cn.1.over)
    let oX := complexChartTauOrientationData n (ComplexPoint X.over)
    let oZ := complexChartTauOrientationData (n - r) (ComplexPoint cn.1.over)
    let HX := OrdinaryCohomologyRing (ComplexPoint X.over) ℂ
    let HC := OrdinaryCohomologyRing (ComplexPoint cn.1.over) ℂ
    let gysOrd : HC →ₗ[ℂ] HX :=
      DirectSum.toModule ℂ ℕ _ fun k =>
        (DirectSum.lof ℂ ℕ _ (k + 2 * r)).comp
          (bettiOrientedGysinPushforward ℂ (2 * (n - r)) (2 * n)
            (ComplexPoint cn.1.over) (ComplexPoint X.over) oZ oX iotaTop k (k + 2 * r) (by omega))
    ∀ (σX : HX ≃ₐ[ℂ] HX) (σZ : HC ≃ₐ[ℂ] HC),
        (∀ v : HC, σX (gysOrd v) = gysOrd (σZ v)) →
        (
        ∀ i : Fin r,
          σZ (algebraicBundleChernClass cn.1.over r cn.2.2.2.2.2.2.1 ℂ
              (i.succ.cast (congrArg (· + 1) (Module.finrank_fin_fun ℂ).symm))) =
            algebraicBundleChernClass cn.1.over r cn.2.2.2.2.2.2.1 ℂ
              (i.succ.cast (congrArg (· + 1) (Module.finrank_fin_fun ℂ).symm))) →
      ∀ (k : ℕ) (z : ℤ),
        σX ((PowerSeries.coeff k (iritaniBaseEulerSeries X I n r hr hrn codimension)).coeff z) =
          (PowerSeries.coeff k (iritaniBaseEulerSeries X I n r hr hrn codimension)).coeff z := by
  intro cn iotaTop oX oZ HX HC gysOrd σX σZ hgy hch2 k z
  rcases k with _ | k'
  · -- k = 0: the constant coefficient is 1
    rw [iritaniBaseEulerSeries_def]
    dsimp only
    rw [PowerSeries.coeff_mk, ite_eq_left rfl]
    by_cases hz : z = 0
    · subst hz
      rw [LaurentPolynomial.coeff_one, ite_eq_left rfl]
      exact map_one σX
    · rw [LaurentPolynomial.coeff_one, ite_eq_right hz]
      exact map_zero σX
  · -- 0 < k
    have hk : 0 < k' + 1 := Nat.succ_pos k'
    -- the zeroth Chern class is 1
    have hc0 : algebraicBundleChernClass cn.1.over r cn.2.2.2.2.2.2.1 ℂ
        ((0 : Fin (r + 1)).cast (congrArg (· + 1) (Module.finrank_fin_fun ℂ).symm)) = 1 := by
      have heq := algebraicBundleChernClass_eq cn.1.over r cn.2.2.2.2.2.2.1
        (exists_topologicalVectorBundleOnPointsAtlas cn.1.over r
          cn.2.2.2.2.2.2.1).some ℂ
      rw [show ((0 : Fin (r + 1)).cast (congrArg (· + 1) (Module.finrank_fin_fun ℂ).symm)) =
          (0 : Fin (Module.finrank ℂ (Fin r → ℂ) + 1)) from rfl, heq]
      exact (masterNormalChernClass_spec _ _ _ ℂ).1
    -- all Chern classes are fixed by σZ (in ring-hom form)
    have h2' : ∀ i' : Fin (r + 1),
        σZ.toRingHom (algebraicBundleChernClass cn.1.over r cn.2.2.2.2.2.2.1 ℂ
          (i'.cast (congrArg (· + 1) (Module.finrank_fin_fun ℂ).symm))) =
        algebraicBundleChernClass cn.1.over r cn.2.2.2.2.2.2.1 ℂ
          (i'.cast (congrArg (· + 1) (Module.finrank_fin_fun ℂ).symm)) := by
      intro i'
      rcases Fin.eq_zero_or_eq_succ i' with h0 | ⟨j, hj⟩
      · rw [h0, hc0]
        exact map_one σZ.toRingHom
      · rw [hj]
        exact hch2 j
    -- the ordinary Euler factor polynomials
    let ordC : ℕ → Polynomial HC := fun ν => ∑ i : Fin (r + 1),
      Polynomial.C (algebraicBundleChernClass cn.1.over r cn.2.2.2.2.2.2.1 ℂ
        (i.cast (congrArg (· + 1) (Module.finrank_fin_fun ℂ).symm))) *
        ((-(ν : ℂ)) • Polynomial.X) ^ (r - i.val)
    have hXm : ∀ ν : ℕ,
        Polynomial.mapRingHom σZ.toRingHom ((-(ν : ℂ)) • (Polynomial.X : Polynomial HC)) =
          (-(ν : ℂ)) • Polynomial.X := by
      intro ν
      have hAlg : ∀ c : ℂ,
          algebraMap ℂ (Polynomial HC) c = Polynomial.C (algebraMap ℂ HC c) := fun c => rfl
      have hsmul : (-(ν : ℂ)) • (Polynomial.X : Polynomial HC) =
          algebraMap ℂ (Polynomial HC) (-(ν : ℂ)) * Polynomial.X := Algebra.smul_def _ _
      rw [hsmul, map_mul]
      simp only [Polynomial.coe_mapRingHom, Polynomial.map_X]
      congr 1
      simp only [hAlg, Polynomial.map_C]
      congr 1
      exact σZ.toAlgHom.commutes _
    have hord : ∀ ν : ℕ, Polynomial.mapRingHom σZ.toRingHom (ordC ν) = ordC ν := by
      intro ν
      show Polynomial.mapRingHom σZ.toRingHom (∑ i : Fin (r + 1),
          Polynomial.C (algebraicBundleChernClass cn.1.over r cn.2.2.2.2.2.2.1 ℂ
            (i.cast (congrArg (· + 1) (Module.finrank_fin_fun ℂ).symm))) *
            ((-(ν : ℂ)) • Polynomial.X) ^ (r - i.val)) = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only
      rw [map_mul, map_pow, hXm ν]
      simp only [Polynomial.coe_mapRingHom, Polynomial.map_C]
      rw [h2' i]
    have hprod : ∀ l : List ℕ,
        Polynomial.mapRingHom σZ.toRingHom ((l.map fun i => ordC (i + 1)).prod) =
          (l.map fun i => ordC (i + 1)).prod := by
      intro l
      induction l with
      | nil => rw [List.map_nil, List.prod_nil, map_one]
      | cons a l ih => rw [List.map_cons, List.prod_cons, map_mul, ih, hord (a + 1)]
    have hfix : ∀ (l : List ℕ) (j : ℕ),
        σZ (((l.map fun i => ordC (i + 1)).prod).coeff j) =
          ((l.map fun i => ordC (i + 1)).prod).coeff j := by
      intro l j
      have h := congrArg (fun p : Polynomial HC => p.coeff j) (hprod l)
      simp only [Polynomial.coe_mapRingHom, Polynomial.coeff_map] at h
      exact h
    -- the positive coefficient is fixed
    have hpos := baseEuler_positive_coeff X I n r hr hrn codimension g (k' + 1) hk z
    rw [hpos]
    split_ifs with hz
    · rw [map_smul]
      congr 1
      rw [baseEuler_chern_eq X I n r hr hrn codimension g]
      dsimp only
      exact (hgy _).trans (congrArg gysOrd (hfix (List.range (k' + 1 - 1)) (z + (↑(k' + 1) : ℤ)).toNat))
    · exact map_zero σX

end HodgeAtoms
