module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.dec
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.smooth_projective_betti_hodge_structure
public import TauCeti.AlgebraicTopology.Cohomology.DegreeZero
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.rational_hodge_classes_fixed.fixed_subspace.abstract_complex_fixed_subspace
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.twist_invarianceChild1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.poincare_cup_product_nondegenerate.canonical_cohomology_cap_evaluation_comparison.betti_hc_cochain_iso
public import Mathlib.RingTheory.GradedAlgebra.TensorProduct
public import Mathlib.RingTheory.HopfAlgebra.TensorProduct
public import TauCeti.Topology.Algebra.Module.ModuleTopology
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.pullback_hodge_morphism.analytic_blowup_map.blowup_projectivity
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.center_variety.smooth_connected_projective.closed_subscheme_projective
public import HodgeAtoms.Nodes.Concepts.ComplexOrientedGysinPushforward
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.complex_chart_tau_orientation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists.chern_nonzero.top_chern_formula.flag_pullback_injective.rank_two_projective_bundle_left_inverse.child1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists.chern_nonzero.top_chern_formula.flag_pullback_injective.rank_two_projective_bundle_left_inverse.child1.api.cochain_cup_compatibility.rationalCohomologyTauCetiEquiv_cup
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.rational_integration
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.blowup_steps.blowup_integral
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.piece_map_eq_of_bijective
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.dec_hodge_quotient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.cup_pairing_invariance
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.rational_hodge_classes_fixed
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.inclusion_gysin_equivariance
import StacksFrontier.AlgebraicGeometry.GroupScheme.AbelianVariety.Cube.FaceAlgebra
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.cup_pairing_preservation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.rational_hodge_structure.prod_rational_hodge_structure.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.rational_hodge_classes_fixed.fixed_subspace.abstract_complex_fixed_subspace.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.componentwise_betti_hodge_piece.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.smooth_projective_betti_hodge_structure.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_restrictions.hodge_weight_spaces.abstract_fixed_span.fixed_le_span.rational_fixed_diagonal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_restrictions.hodge_weight_spaces.abstract_fixed_span.span_le_fixed
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.hodge_subspace_stabilizer.canonical_degree_hodge_pieces
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.c_morphisms_equivariant
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.generic_degree_fundamental_class.holomorphic_regular_point_local_index.projected_fundamental_class_local_orientation
import HodgeAtoms.Nodes.«def».concept.poincare_dual.child2.api.coefficient_fundamental_class_value

public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicTopology
open AlgebraicTopology.Singular
open TauCeti.Hodge HodgeAtoms.TwistInvariance HodgeAtoms.Offline
open scoped DirectSum TensorProduct

namespace HodgeAtoms

open scoped Manifold in
private theorem blowupHodgeActionGysinEqAux (n r : ℕ) (hrn : r ≤ n)
    {YX YZ : Over (Spec (CommRingCat.of ℂ))}
    [IsIntegral YX.left] [Smooth YX.hom] [AlgebraicGeometry.IsProjective YX.hom]
    [IsIntegral YZ.left] [Smooth YZ.hom] [AlgebraicGeometry.IsProjective YZ.hom]
    [CompactSpace (ComplexPoint YX)] [CompactSpace (ComplexPoint YZ)]
    [ChartedSpace (Fin n → ℂ) (ComplexPoint YX)] [ChartedSpace (Fin (n - r) → ℂ) (ComplexPoint YZ)]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ⊤ (ComplexPoint YX)]
    [IsManifold 𝓘(ℂ, Fin (n - r) → ℂ) ⊤ (ComplexPoint YZ)]
    [ChartedSpace (Fin (2 * n) → ℝ) (ComplexPoint YX)]
    [ChartedSpace (Fin (2 * (n - r)) → ℝ) (ComplexPoint YZ)]
    {oX : TauCeti.HomologicalOrientation (ComplexPoint YX) (Fin (2 * n) → ℝ) (2 * n)}
    {oZ : TauCeti.HomologicalOrientation (ComplexPoint YZ) (Fin (2 * (n - r)) → ℝ) (2 * (n - r))}
    (hoX : ∀ (y : ComplexPoint YX) (φ : OpenPartialHomeomorph (ComplexPoint YX) (Fin n → ℂ)),
      φ ∈ IsManifold.maximalAtlas (modelWithCornersSelf ℂ (Fin n → ℂ)) ⊤ (ComplexPoint YX) →
      ∀ hy : y ∈ φ.source,
        (relativeHomologyProjection ℤ (pointComplementPair y) (2 * n)).hom
          ((TauCeti.uliftIntHomologyIso (TopCat.of (ComplexPoint YX)) (2 * n)).hom
            (oX.fundamentalClass (Module.finrank_fin_fun ℝ))) = chartLocalClass n φ y hy)
    (hoZ : ∀ (y : ComplexPoint YZ) (φ : OpenPartialHomeomorph (ComplexPoint YZ) (Fin (n - r) → ℂ)),
      φ ∈ IsManifold.maximalAtlas (modelWithCornersSelf ℂ (Fin (n - r) → ℂ)) ⊤ (ComplexPoint YZ) →
      ∀ hy : y ∈ φ.source,
        (relativeHomologyProjection ℤ (pointComplementPair y) (2 * (n - r))).hom
          ((TauCeti.uliftIntHomologyIso (TopCat.of (ComplexPoint YZ)) (2 * (n - r))).hom
            (oZ.fundamentalClass (Module.finrank_fin_fun ℝ))) = chartLocalClass (n - r) φ y hy)
    (ι : YZ ⟶ YX) (k : ℕ) :
    complexOrientedGysinPushforwardNat ℚ (2 * (n - r)) (2 * n) (ComplexPoint YZ) (ComplexPoint YX)
        oZ oX (TopCat.ofHom (Point.continuousMap ι)) k (k + 2 * r) (by omega) =
      @complexOrientedGysinPushforwardNat ℚ _ (2 * (n - r)) (2 * n) (ComplexPoint YZ) (ComplexPoint YX)
        _ _ (Classical.choose (complexChartTauOrientation (n - r) (ComplexPoint YZ))) _ _ _
        (Classical.choose (complexChartTauOrientation n (ComplexPoint YX))) _
        (Classical.choose (Classical.choose_spec (complexChartTauOrientation (n - r) (ComplexPoint YZ))))
        (Classical.choose (Classical.choose_spec (complexChartTauOrientation n (ComplexPoint YX))))
        (TopCat.ofHom (Point.continuousMap ι)) k (k + 2 * r) (by omega) := by
  have hlocX : ∀ x : ComplexPoint YX, (oX x).val =
      ((Classical.choose (Classical.choose_spec
        (complexChartTauOrientation n (ComplexPoint YX)))) x).val := by
    intro x
    have h1 := projected_fundamental_class_local_orientation n (ComplexPoint YX) oX
      (chartAt (Fin n → ℂ) x) x (mem_chart_source _ x)
      (hoX x (chartAt (Fin n → ℂ) x) (IsManifold.chart_mem_maximalAtlas x) (mem_chart_source _ x))
    letI := Classical.choose (complexChartTauOrientation n (ComplexPoint YX))
    have h2 := projected_fundamental_class_local_orientation n (ComplexPoint YX)
      (Classical.choose (Classical.choose_spec (complexChartTauOrientation n (ComplexPoint YX))))
      (chartAt (Fin n → ℂ) x) x (mem_chart_source _ x)
      (Classical.choose_spec (Classical.choose_spec (complexChartTauOrientation n (ComplexPoint YX))) x
        (chartAt (Fin n → ℂ) x) (IsManifold.chart_mem_maximalAtlas x) (mem_chart_source _ x))
    have hcongr := congrArg (CategoryTheory.ConcreteCategory.hom (relativeHomologyULiftIntegralIso (pointComplementPair x) (2 * n)).inv)
      (h1.trans h2.symm)
    rw [CategoryTheory.Iso.hom_inv_id_apply, CategoryTheory.Iso.hom_inv_id_apply] at hcongr
    exact hcongr
  have hlocZ : ∀ x : ComplexPoint YZ, (oZ x).val =
      ((Classical.choose (Classical.choose_spec
        (complexChartTauOrientation (n - r) (ComplexPoint YZ)))) x).val := by
    intro x
    have h1 := projected_fundamental_class_local_orientation (n - r) (ComplexPoint YZ) oZ
      (chartAt (Fin (n - r) → ℂ) x) x (mem_chart_source _ x)
      (hoZ x (chartAt (Fin (n - r) → ℂ) x) (IsManifold.chart_mem_maximalAtlas x) (mem_chart_source _ x))
    letI := Classical.choose (complexChartTauOrientation (n - r) (ComplexPoint YZ))
    have h2 := projected_fundamental_class_local_orientation (n - r) (ComplexPoint YZ)
      (Classical.choose (Classical.choose_spec (complexChartTauOrientation (n - r) (ComplexPoint YZ))))
      (chartAt (Fin (n - r) → ℂ) x) x (mem_chart_source _ x)
      (Classical.choose_spec (Classical.choose_spec (complexChartTauOrientation (n - r) (ComplexPoint YZ))) x
        (chartAt (Fin (n - r) → ℂ) x) (IsManifold.chart_mem_maximalAtlas x) (mem_chart_source _ x))
    have hcongr := congrArg (CategoryTheory.ConcreteCategory.hom (relativeHomologyULiftIntegralIso (pointComplementPair x) (2 * (n - r))).inv)
      (h1.trans h2.symm)
    rw [CategoryTheory.Iso.hom_inv_id_apply, CategoryTheory.Iso.hom_inv_id_apply] at hcongr
    exact hcongr
  have hfcX : oX.fundamentalClass (Module.finrank_fin_fun ℝ) =
      @TauCeti.HomologicalOrientation.fundamentalClass _ _ _ _ _ _ _
        (Classical.choose (complexChartTauOrientation n (ComplexPoint YX))) _
        (Classical.choose (Classical.choose_spec (complexChartTauOrientation n (ComplexPoint YX))))
        (Module.finrank_fin_fun ℝ) _ := by
    exact @TauCeti.HomologicalOrientation.eq_fundamentalClass _ _ _ _ _ _ _
      (Classical.choose (complexChartTauOrientation n (ComplexPoint YX))) _
      (Classical.choose (Classical.choose_spec (complexChartTauOrientation n (ComplexPoint YX))))
      (Module.finrank_fin_fun ℝ) _ _ (fun x => by
        rw [TauCeti.HomologicalOrientation.singularHomologyToLocalHomology_fundamentalClass]
        exact hlocX x)
  have hfcZ : oZ.fundamentalClass (Module.finrank_fin_fun ℝ) =
      @TauCeti.HomologicalOrientation.fundamentalClass _ _ _ _ _ _ _
        (Classical.choose (complexChartTauOrientation (n - r) (ComplexPoint YZ))) _
        (Classical.choose (Classical.choose_spec (complexChartTauOrientation (n - r) (ComplexPoint YZ))))
        (Module.finrank_fin_fun ℝ) _ := by
    exact @TauCeti.HomologicalOrientation.eq_fundamentalClass _ _ _ _ _ _ _
      (Classical.choose (complexChartTauOrientation (n - r) (ComplexPoint YZ))) _
      (Classical.choose (Classical.choose_spec (complexChartTauOrientation (n - r) (ComplexPoint YZ))))
      (Module.finrank_fin_fun ℝ) _ _ (fun x => by
        rw [TauCeti.HomologicalOrientation.singularHomologyToLocalHomology_fundamentalClass]
        exact hlocZ x)
  have hcoeffX : coefficientFundamentalClass ℚ (2 * n) (ComplexPoint YX) oX =
      @coefficientFundamentalClass ℚ _ (2 * n) (ComplexPoint YX) _ _
        (Classical.choose (complexChartTauOrientation n (ComplexPoint YX))) _
        (Classical.choose (Classical.choose_spec (complexChartTauOrientation n (ComplexPoint YX)))) := by
    rw [coefficientFundamentalClass_value, coefficientFundamentalClass_value, hfcX]
  have hcoeffZ : coefficientFundamentalClass ℚ (2 * (n - r)) (ComplexPoint YZ) oZ =
      @coefficientFundamentalClass ℚ _ (2 * (n - r)) (ComplexPoint YZ) _ _
        (Classical.choose (complexChartTauOrientation (n - r) (ComplexPoint YZ))) _
        (Classical.choose (Classical.choose_spec (complexChartTauOrientation (n - r) (ComplexPoint YZ)))) := by
    rw [coefficientFundamentalClass_value, coefficientFundamentalClass_value, hfcZ]
  have hcapX : ∀ (p q : ℕ) (h : p + q = 2 * n),
      capFundamentalClass ℚ (2 * n) (ComplexPoint YX) oX p q h =
        @capFundamentalClass ℚ _ (2 * n) (ComplexPoint YX) _ _
          (Classical.choose (complexChartTauOrientation n (ComplexPoint YX))) _
          (Classical.choose (Classical.choose_spec (complexChartTauOrientation n (ComplexPoint YX)))) p q h := by
    intro p q h
    unfold capFundamentalClass
    rw [hcoeffX]
  have hcapZ : ∀ (p q : ℕ) (h : p + q = 2 * (n - r)),
      capFundamentalClass ℚ (2 * (n - r)) (ComplexPoint YZ) oZ p q h =
        @capFundamentalClass ℚ _ (2 * (n - r)) (ComplexPoint YZ) _ _
          (Classical.choose (complexChartTauOrientation (n - r) (ComplexPoint YZ))) _
          (Classical.choose (Classical.choose_spec (complexChartTauOrientation (n - r) (ComplexPoint YZ)))) p q h := by
    intro p q h
    unfold capFundamentalClass
    rw [hcoeffZ]
  ext α
  unfold complexOrientedGysinPushforwardNat
  dsimp only
  by_cases hm : k ≤ 2 * (n - r)
  · rw [dif_pos hm, dif_pos hm]
    apply (capFundamentalClass_bijective ℚ (2 * n) (ComplexPoint YX) oX (k + 2 * r)
      (2 * (n - r) - k) (by omega)).injective
    have keyO : ∀ y, capFundamentalClass ℚ (2 * n) (ComplexPoint YX) oX (k + 2 * r)
          (2 * (n - r) - k) (by omega)
        ((LinearEquiv.ofBijective (capFundamentalClass ℚ (2 * n) (ComplexPoint YX) oX (k + 2 * r)
            (2 * (n - r) - k) (by omega))
          (capFundamentalClass_bijective ℚ (2 * n) (ComplexPoint YX) oX (k + 2 * r)
            (2 * (n - r) - k) (by omega))).symm y) = y := by
      intro y
      rw [← LinearEquiv.ofBijective_apply]
      exact LinearEquiv.apply_symm_apply _ _
    have keyT : ∀ y, @capFundamentalClass ℚ _ (2 * n) (ComplexPoint YX) _ _
          (Classical.choose (complexChartTauOrientation n (ComplexPoint YX))) _
          (Classical.choose (Classical.choose_spec (complexChartTauOrientation n (ComplexPoint YX)))) (k + 2 * r) (2 * (n - r) - k) (by omega)
        ((LinearEquiv.ofBijective (@capFundamentalClass ℚ _ (2 * n) (ComplexPoint YX) _ _
            (Classical.choose (complexChartTauOrientation n (ComplexPoint YX))) _
            (Classical.choose (Classical.choose_spec (complexChartTauOrientation n (ComplexPoint YX)))) (k + 2 * r) (2 * (n - r) - k) (by omega))
          (@capFundamentalClass_bijective ℚ _ (2 * n) (ComplexPoint YX) _ _
            (Classical.choose (complexChartTauOrientation n (ComplexPoint YX))) _
            (Classical.choose (Classical.choose_spec (complexChartTauOrientation n (ComplexPoint YX)))) (k + 2 * r) (2 * (n - r) - k) (by omega))).symm y) = y := by
      intro y
      rw [← LinearEquiv.ofBijective_apply]
      exact LinearEquiv.apply_symm_apply _ _
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    rw [keyO, hcapZ k (2 * (n - r) - k) (by omega), hcapX (k + 2 * r) (2 * (n - r) - k) (by omega), keyT]
  · rw [dif_neg hm, dif_neg hm]

private theorem blowupHodgeActionPieceDeg : ∀ (Y : Over (Spec (CommRingCat.of ℂ))) [IsIntegral Y.left] [Smooth Y.hom]
    [AlgebraicGeometry.IsProjective Y.hom] (p q : ℤ)
    (ξ : ℂ ⊗[ℚ] (⨁ k : ℕ, (Cohomology ℚ (TopCat.of (ComplexPoint Y)) k : Type))),
    ξ ∈ (smoothProjectiveBettiHodgeStructure Y).piece (p, q) →
    (0 ≤ p ∧ 0 ≤ q ∧ ξ ∈ LinearMap.range ((DirectSum.lof ℚ ℕ
        (fun k => Cohomology ℚ (TopCat.of (ComplexPoint Y)) k) (p + q).toNat).baseChange ℂ)) ∨
      ξ = 0 := by
  intro Y _ _ _ p q ξ hξ
  classical
  have hid : (DirectSum.lmap (fun k : ℕ =>
      cohomologyMap ℚ k (TopCat.ofHom (Point.continuousMap (𝟙 Y))))).baseChange ℂ =
      LinearMap.id := by
    have hid0 : DirectSum.lmap (fun k : ℕ =>
        cohomologyMap ℚ k (TopCat.ofHom (Point.continuousMap (𝟙 Y)))) = LinearMap.id := by
      apply DirectSum.linearMap_ext
      intro k
      simp only [LinearMap.id_comp]
      ext x
      have hidmap : TopCat.ofHom (Point.continuousMap (𝟙 Y)) =
          𝟙 (TopCat.of (ComplexPoint Y)) := rfl
      simp [DirectSum.lmap_lof, hidmap]
    rw [hid0]
    exact LinearMap.baseChange_id
  simp only [smoothProjectiveBettiHodgeStructure_piece, componentwiseBettiHodgePiece,
    Submodule.mem_iInf, Submodule.mem_comap] at hξ
  have hcan := hξ Y (𝟙 Y) inferInstance inferInstance inferInstance inferInstance inferInstance
  rw [hid] at hcan
  simp only [LinearMap.id_apply] at hcan
  by_cases hnn : 0 ≤ p ∧ 0 ≤ q
  · left
    refine ⟨hnn.1, hnn.2, ?_⟩
    have hdegY := Offline.canonicalDegreeHodgePieces Y (p + q).toNat
    dsimp only at hdegY
    rw [LinearMap.range_baseChange, hdegY]
    refine (le_iSup (fun i : ↥(Finset.antidiagonal (p + q).toNat) =>
      (canonicalRationalHodgeStructure Y).piece (((i.1.1 : ℕ) : ℤ), ((i.1.2 : ℕ) : ℤ)))
      ⟨(p.toNat, q.toNat), Finset.mem_antidiagonal.mpr (by omega)⟩) ?_
    simpa [Int.toNat_of_nonneg hnn.1, Int.toNat_of_nonneg hnn.2] using hcan
  · right
    have hbot : (canonicalRationalHodgeStructure Y).piece (p, q) = ⊥ := by
      unfold canonicalRationalHodgeStructure
      dsimp only
      rw [if_neg hnn]
    rw [hbot] at hcan
    simpa using hcan

private theorem blowupHodgeActionDeg : ∀ (Y : Over (Spec (CommRingCat.of ℂ))) [IsIntegral Y.left] [Smooth Y.hom]
    [AlgebraicGeometry.IsProjective Y.hom] [ConnectedSpace Y.left]
    [FiniteDimensional ℚ (⨁ j : ℕ, (Cohomology ℚ (TopCat.of (ComplexPoint Y)) j : Type))]
    (pt : (Spec (CommRingCat.of ℂ)).asOver (Spec (CommRingCat.of ℚ)) ⟶
      (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).obj
        (Subobject.underlying.obj
          (Offline.hodgeGroup (⨁ j : ℕ, (Cohomology ℚ (TopCat.of (ComplexPoint Y)) j : Type)) (smoothProjectiveBettiHodgeStructure Y)).1))
    (k : ℕ),
    (LinearMap.range ((DirectSum.lof ℚ ℕ
        (fun j => Cohomology ℚ (TopCat.of (ComplexPoint Y)) j) k).baseChange ℂ)).map
      (hodgeGroupComplexPointActionHom (⨁ j : ℕ, (Cohomology ℚ (TopCat.of (ComplexPoint Y)) j : Type)) (smoothProjectiveBettiHodgeStructure Y) pt).toLinearMap =
    LinearMap.range ((DirectSum.lof ℚ ℕ
        (fun j => Cohomology ℚ (TopCat.of (ComplexPoint Y)) j) k).baseChange ℂ) := by
  intro Y _ _ _ _ _ pt k
  classical
  set e : (⨁ j : ℕ, (Cohomology ℚ (TopCat.of (ComplexPoint Y)) j : Type)) →ₗ[ℚ] (⨁ j : ℕ, (Cohomology ℚ (TopCat.of (ComplexPoint Y)) j : Type)) := (DirectSum.lof ℚ ℕ
      (fun j => Cohomology ℚ (TopCat.of (ComplexPoint Y)) j) k).comp
    (DirectSum.component ℚ ℕ (fun j => Cohomology ℚ (TopCat.of (ComplexPoint Y)) j) k) with hedef
  have hecomp : ∀ j : ℕ, (DirectSum.component ℚ ℕ
      (fun j => Cohomology ℚ (TopCat.of (ComplexPoint Y)) j) k).comp
      (DirectSum.lof ℚ ℕ (fun j => Cohomology ℚ (TopCat.of (ComplexPoint Y)) j) j) =
      if h : j = k then h ▸ LinearMap.id else 0 :=
    fun j => DirectSum.component_comp_lof (R := ℚ) (ι := ℕ)
      (M := fun j => Cohomology ℚ (TopCat.of (ComplexPoint Y)) j) k j
  have he : ∀ p q : ℤ, ((smoothProjectiveBettiHodgeStructure Y).piece (p, q)).map
      (e.baseChange ℂ) ≤ (smoothProjectiveBettiHodgeStructure Y).piece (p + 0, q + 0) := by
    intro p q ξ hξ
    obtain ⟨η, hη, rfl⟩ := hξ
    obtain (⟨-, -, hmem⟩ | h0) := blowupHodgeActionPieceDeg Y p q η hη
    · obtain ⟨w, hw⟩ := LinearMap.mem_range.mp hmem
      rw [← hw] at hη
      rw [← hw]
      have hcompη : e.baseChange ℂ ((DirectSum.lof ℚ ℕ
          (fun j => Cohomology ℚ (TopCat.of (ComplexPoint Y)) j) (p + q).toNat).baseChange ℂ w) =
          if (p + q).toNat = k then (DirectSum.lof ℚ ℕ
            (fun j => Cohomology ℚ (TopCat.of (ComplexPoint Y)) j) (p + q).toNat).baseChange ℂ w
          else 0 := by
        have htmp : e.baseChange ℂ ((DirectSum.lof ℚ ℕ
              (fun j => Cohomology ℚ (TopCat.of (ComplexPoint Y)) j) (p + q).toNat).baseChange ℂ w) =
            (DirectSum.lof ℚ ℕ (fun j => Cohomology ℚ (TopCat.of (ComplexPoint Y)) j) k).baseChange ℂ
              (((DirectSum.component ℚ ℕ
                (fun j => Cohomology ℚ (TopCat.of (ComplexPoint Y)) j) k).comp
                (DirectSum.lof ℚ ℕ
                  (fun j => Cohomology ℚ (TopCat.of (ComplexPoint Y)) j) (p + q).toNat)).baseChange ℂ w) := by
          rw [hedef, LinearMap.baseChange_comp, LinearMap.baseChange_comp, LinearMap.comp_apply,
            LinearMap.comp_apply]
        rw [htmp, hecomp]
        by_cases hjk : (p + q).toNat = k
        · rw [if_pos hjk, dif_pos hjk]
          cases hjk
          simp
        · rw [if_neg hjk, dif_neg hjk]
          simp
      rw [hcompη]
      by_cases hjk : (p + q).toNat = k
      · rw [if_pos hjk]
        simpa using hη
      · rw [if_neg hjk]
        exact Submodule.zero_mem _
    · rw [h0]
      simpa using Submodule.zero_mem ((smoothProjectiveBettiHodgeStructure Y).piece (p + 0, q + 0))
  have hcomm := (c_morphisms_equivariant (⨁ j : ℕ, (Cohomology ℚ (TopCat.of (ComplexPoint Y)) j : Type)) (smoothProjectiveBettiHodgeStructure Y) 0 e he).1 pt
  have hex : ∀ η : ℂ ⊗[ℚ] Cohomology ℚ (TopCat.of (ComplexPoint Y)) k,
      e.baseChange ℂ ((DirectSum.lof ℚ ℕ
        (fun j => Cohomology ℚ (TopCat.of (ComplexPoint Y)) j) k).baseChange ℂ η) =
      (DirectSum.lof ℚ ℕ
        (fun j => Cohomology ℚ (TopCat.of (ComplexPoint Y)) j) k).baseChange ℂ η := by
    intro η
    have htmp : e.baseChange ℂ ((DirectSum.lof ℚ ℕ
          (fun j => Cohomology ℚ (TopCat.of (ComplexPoint Y)) j) k).baseChange ℂ η) =
        (DirectSum.lof ℚ ℕ (fun j => Cohomology ℚ (TopCat.of (ComplexPoint Y)) j) k).baseChange ℂ
          (((DirectSum.component ℚ ℕ
            (fun j => Cohomology ℚ (TopCat.of (ComplexPoint Y)) j) k).comp
            (DirectSum.lof ℚ ℕ
              (fun j => Cohomology ℚ (TopCat.of (ComplexPoint Y)) j) k)).baseChange ℂ η) := by
      rw [hedef, LinearMap.baseChange_comp, LinearMap.baseChange_comp, LinearMap.comp_apply,
        LinearMap.comp_apply]
    rw [htmp, hecomp, dif_pos rfl]
    show (DirectSum.lof ℚ ℕ (fun j => Cohomology ℚ (TopCat.of (ComplexPoint Y)) j) k).baseChange ℂ
        ((LinearMap.id.baseChange ℂ) η) = _
    rw [LinearMap.baseChange_id, LinearMap.id_apply]
  have hle : ∀ (b : (ℂ ⊗[ℚ] (⨁ j : ℕ, (Cohomology ℚ (TopCat.of (ComplexPoint Y)) j : Type))) ≃ₗ[ℂ] (ℂ ⊗[ℚ] (⨁ j : ℕ, (Cohomology ℚ (TopCat.of (ComplexPoint Y)) j : Type)))),
      (∀ v, e.baseChange ℂ (b v) = b (e.baseChange ℂ v)) →
      (LinearMap.range ((DirectSum.lof ℚ ℕ
          (fun j => Cohomology ℚ (TopCat.of (ComplexPoint Y)) j) k).baseChange ℂ)).map
        b.toLinearMap ≤
      LinearMap.range ((DirectSum.lof ℚ ℕ
          (fun j => Cohomology ℚ (TopCat.of (ComplexPoint Y)) j) k).baseChange ℂ) := by
      intro b hb ξ hξ
      obtain ⟨x, hx, rfl⟩ := hξ
      obtain ⟨η, hη⟩ := LinearMap.mem_range.mp hx
      have hreach : b.toLinearMap x = e.baseChange ℂ (b.toLinearMap x) := by
        simp only [LinearEquiv.coe_toLinearMap]
        rw [hb x, ← hη, hex η, hη]
      rw [hreach]
      exact LinearMap.mem_range.mpr ⟨(DirectSum.component ℚ ℕ
          (fun j => Cohomology ℚ (TopCat.of (ComplexPoint Y)) j) k).baseChange ℂ
        (b.toLinearMap x), by
        rw [hedef, LinearMap.baseChange_comp, LinearMap.comp_apply]⟩
  have hcomm' : ∀ v, e.baseChange ℂ
      ((hodgeGroupComplexPointActionHom (⨁ j : ℕ, (Cohomology ℚ (TopCat.of (ComplexPoint Y)) j : Type)) (smoothProjectiveBettiHodgeStructure Y) pt).symm v) =
      (hodgeGroupComplexPointActionHom (⨁ j : ℕ, (Cohomology ℚ (TopCat.of (ComplexPoint Y)) j : Type)) (smoothProjectiveBettiHodgeStructure Y) pt).symm
        (e.baseChange ℂ v) := by
    intro v
    apply (hodgeGroupComplexPointActionHom (⨁ j : ℕ, (Cohomology ℚ (TopCat.of (ComplexPoint Y)) j : Type))
      (smoothProjectiveBettiHodgeStructure Y) pt).injective
    rw [LinearEquiv.apply_symm_apply, ← hcomm, LinearEquiv.apply_symm_apply]
  apply le_antisymm (hle _ hcomm)
  intro ξ hξ
  obtain ⟨η, hη⟩ := LinearMap.mem_range.mp hξ
  refine ⟨(hodgeGroupComplexPointActionHom (⨁ j : ℕ, (Cohomology ℚ (TopCat.of (ComplexPoint Y)) j : Type))
      (smoothProjectiveBettiHodgeStructure Y) pt).symm
    ((DirectSum.lof ℚ ℕ
      (fun j => Cohomology ℚ (TopCat.of (ComplexPoint Y)) j) k).baseChange ℂ η), ?_, ?_⟩
  · exact hle _ hcomm' ⟨(DirectSum.lof ℚ ℕ
      (fun j => Cohomology ℚ (TopCat.of (ComplexPoint Y)) j) k).baseChange ℂ η,
      LinearMap.mem_range.mpr ⟨η, rfl⟩, rfl⟩
  · simp only [LinearEquiv.coe_toLinearMap]
    rw [LinearEquiv.apply_symm_apply, hη]

private theorem blowupHodgeActionPullPiece {X : Scheme.{0}} (fX : X ⟶ Spec (CommRingCat.of ℂ))
    (n r : ℕ) [IsIntegral X] [SmoothOfRelativeDimension n fX]
    [AlgebraicGeometry.IsProjective fX] (I : X.IdealSheafData)
    [IsIntegral I.subscheme] [SmoothOfRelativeDimension (n - r) (I.subschemeι ≫ fX)]
    (hr : 2 ≤ r) (hrn : r ≤ n) (pq : ℤ × ℤ) :
    ((@smoothProjectiveBettiHodgeStructure (Over.mk fX) (SmoothOfRelativeDimension.smooth n fX)
      (inferInstanceAs (AlgebraicGeometry.IsProjective fX))).piece pq).map
      ((DirectSum.lmap (fun k : ℕ => cohomologyMap ℚ k
        (TopCat.ofHom (Point.continuousMap (Over.homMk I.subschemeι rfl))))).baseChange ℂ) ≤
      (@smoothProjectiveBettiHodgeStructure (Over.mk (I.subschemeι ≫ fX))
        (SmoothOfRelativeDimension.smooth (n - r) (I.subschemeι ≫ fX))
        (closedSubscheme_isProjective ℂ fX I.subschemeι)).piece pq := by
  intro ξ hξ
  obtain ⟨η, hη, rfl⟩ := hξ
  letI : Smooth (Over.mk fX).hom := SmoothOfRelativeDimension.smooth n fX
  letI : Smooth (Over.mk (I.subschemeι ≫ fX)).hom :=
    SmoothOfRelativeDimension.smooth (n - r) (I.subschemeι ≫ fX)
  letI : AlgebraicGeometry.IsProjective (Over.mk fX).hom :=
    inferInstanceAs (AlgebraicGeometry.IsProjective fX)
  letI : AlgebraicGeometry.IsProjective (Over.mk (I.subschemeι ≫ fX)).hom :=
    closedSubscheme_isProjective ℂ fX I.subschemeι
  letI : IsIntegral (Over.mk fX).left := inferInstanceAs (IsIntegral X)
  letI : IsIntegral (Over.mk (I.subschemeι ≫ fX)).left := inferInstanceAs (IsIntegral I.subscheme)
  letI : SmoothOfRelativeDimension n (Over.mk fX).hom :=
    inferInstanceAs (SmoothOfRelativeDimension n fX)
  letI : SmoothOfRelativeDimension (n - r) (Over.mk (I.subschemeι ≫ fX)).hom :=
    inferInstanceAs (SmoothOfRelativeDimension (n - r) (I.subschemeι ≫ fX))
  haveI : IsClosedImmersion (Over.homMk I.subschemeι rfl :
      Over.mk (I.subschemeι ≫ fX) ⟶ Over.mk fX).left :=
    inferInstanceAs (IsClosedImmersion I.subschemeι)
  have hIG := inclusionGysinEquivariance (X := Over.mk fX)
    (Z := Over.mk (I.subschemeι ≫ fX)) (Over.homMk I.subschemeι rfl) n r
    (by omega) (by omega) hrn 0
  exact hIG.1 pq.1 pq.2 η hη

private theorem blowupHodgeActionGysinPiece {X : Scheme.{0}} (fX : X ⟶ Spec (CommRingCat.of ℂ))
    (n r : ℕ) [IsIntegral X] [SmoothOfRelativeDimension n fX]
    [AlgebraicGeometry.IsProjective fX] (I : X.IdealSheafData)
    [IsIntegral I.subscheme] [SmoothOfRelativeDimension (n - r) (I.subschemeι ≫ fX)]
    (hr : 2 ≤ r) (hrn : r ≤ n) (pq : ℤ × ℤ) :
    letI : AlgebraicGeometry.IsProjective (Over.mk fX).hom :=
      inferInstanceAs (AlgebraicGeometry.IsProjective fX)
    letI : AlgebraicGeometry.IsProjective (Over.mk (I.subschemeι ≫ fX)).hom :=
      closedSubscheme_isProjective ℂ fX I.subschemeι
    letI : T2Space (ComplexPoint (Over.mk (I.subschemeι ≫ fX))) :=
      IsProjective.complexPoint_t2Space
    letI : T2Space (ComplexPoint (Over.mk fX)) := IsProjective.complexPoint_t2Space
    letI : CompactSpace (ComplexPoint (Over.mk (I.subschemeι ≫ fX))) :=
      IsProjective.complexPoint_compactSpace
    letI : CompactSpace (ComplexPoint (Over.mk fX)) := IsProjective.complexPoint_compactSpace
    letI : Smooth (Over.mk fX).hom := SmoothOfRelativeDimension.smooth n fX
    letI : Smooth (Over.mk (I.subschemeι ≫ fX)).hom :=
      SmoothOfRelativeDimension.smooth (n - r) (I.subschemeι ≫ fX)
    letI : SmoothOfRelativeDimension n (Over.mk fX).hom :=
      inferInstanceAs (SmoothOfRelativeDimension n fX)
    letI : SmoothOfRelativeDimension (n - r) (Over.mk (I.subschemeι ≫ fX)).hom :=
      inferInstanceAs (SmoothOfRelativeDimension (n - r) (I.subschemeι ≫ fX))
    letI : ChartedSpace (Fin (2 * (n - r)) → ℝ) (ComplexPoint (Over.mk (I.subschemeι ≫ fX))) :=
      complexChartRealCharts (n - r) (ComplexPoint (Over.mk (I.subschemeι ≫ fX)))
  letI : ChartedSpace (Fin (2 * n) → ℝ) (ComplexPoint (Over.mk fX)) :=
    complexChartRealCharts n (ComplexPoint (Over.mk fX))
  ((smoothProjectiveBettiHodgeStructure (Over.mk (I.subschemeι ≫ fX))).piece pq).map
    ((DirectSum.toModule ℚ ℕ (⨁ k : ℕ, (Cohomology ℚ (TopCat.of (ComplexPoint (Over.mk fX))) k : Type))
      fun k => (DirectSum.lof ℚ ℕ
          (fun j => Cohomology ℚ (TopCat.of (ComplexPoint (Over.mk fX))) j) (k + 2 * r)).comp
        (complexOrientedGysinPushforwardNat ℚ (2 * (n - r)) (2 * n)
          (ComplexPoint (Over.mk (I.subschemeι ≫ fX))) (ComplexPoint (Over.mk fX))
          (complexChartTauOrientationData (n - r) (ComplexPoint (Over.mk (I.subschemeι ≫ fX))))
          (complexChartTauOrientationData n (ComplexPoint (Over.mk fX)))
          (TopCat.ofHom (Point.continuousMap (Over.homMk I.subschemeι rfl)))
          k (k + 2 * r) (by omega))).baseChange ℂ) ≤
    (smoothProjectiveBettiHodgeStructure (Over.mk fX)).piece (pq.1 + (r : ℤ), pq.2 + (r : ℤ)) := by
  refine fun ξ hξ => ?_
  letI : Smooth (Over.mk fX).hom := SmoothOfRelativeDimension.smooth n fX
  letI : Smooth (Over.mk (I.subschemeι ≫ fX)).hom :=
    SmoothOfRelativeDimension.smooth (n - r) (I.subschemeι ≫ fX)
  letI : AlgebraicGeometry.IsProjective (Over.mk fX).hom :=
    inferInstanceAs (AlgebraicGeometry.IsProjective fX)
  letI : AlgebraicGeometry.IsProjective (Over.mk (I.subschemeι ≫ fX)).hom :=
    closedSubscheme_isProjective ℂ fX I.subschemeι
  letI : IsIntegral (Over.mk fX).left := inferInstanceAs (IsIntegral X)
  letI : IsIntegral (Over.mk (I.subschemeι ≫ fX)).left := inferInstanceAs (IsIntegral I.subscheme)
  letI : SmoothOfRelativeDimension n (Over.mk fX).hom :=
    inferInstanceAs (SmoothOfRelativeDimension n fX)
  letI : SmoothOfRelativeDimension (n - r) (Over.mk (I.subschemeι ≫ fX)).hom :=
    inferInstanceAs (SmoothOfRelativeDimension (n - r) (I.subschemeι ≫ fX))
  haveI : IsClosedImmersion (Over.homMk I.subschemeι rfl :
      Over.mk (I.subschemeι ≫ fX) ⟶ Over.mk fX).left :=
    inferInstanceAs (IsClosedImmersion I.subschemeι)
  have hIG := inclusionGysinEquivariance (X := Over.mk fX)
    (Z := Over.mk (I.subschemeι ≫ fX)) (Over.homMk I.subschemeι rfl) n r
    (by omega) (by omega) hrn
  obtain ⟨ξ, hξ, rfl⟩ := hξ
  obtain (⟨-, -, hmem⟩ | h0) := blowupHodgeActionPieceDeg (Over.mk (I.subschemeι ≫ fX)) pq.1 pq.2 ξ hξ
  · obtain ⟨η, hη⟩ := LinearMap.mem_range.mp hmem
    rw [← hη] at hξ ⊢
    letI : ChartedSpace (Fin (2 * n) → ℝ) (ComplexPoint (Over.mk fX)) :=
      complexChartRealCharts n (ComplexPoint (Over.mk fX))
    letI : ChartedSpace (Fin (2 * (n - r)) → ℝ) (ComplexPoint (Over.mk (I.subschemeι ≫ fX))) :=
      complexChartRealCharts (n - r) (ComplexPoint (Over.mk (I.subschemeι ≫ fX)))
    let oX : TauCeti.HomologicalOrientation (ComplexPoint (Over.mk fX)) (Fin (2 * n) → ℝ) (2 * n) :=
      complexChartTauOrientationData n (ComplexPoint (Over.mk fX))
    let oZ : TauCeti.HomologicalOrientation (ComplexPoint (Over.mk (I.subschemeι ≫ fX)))
        (Fin (2 * (n - r)) → ℝ) (2 * (n - r)) :=
      complexChartTauOrientationData (n - r) (ComplexPoint (Over.mk (I.subschemeι ≫ fX)))
    let gysinDeg : ∀ k : ℕ, Cohomology ℚ (TopCat.of (ComplexPoint (Over.mk (I.subschemeι ≫ fX)))) k →ₗ[ℚ]
        Cohomology ℚ (TopCat.of (ComplexPoint (Over.mk fX))) (k + 2 * r) := fun k =>
      complexOrientedGysinPushforwardNat ℚ (2 * (n - r)) (2 * n)
        (ComplexPoint (Over.mk (I.subschemeι ≫ fX))) (ComplexPoint (Over.mk fX)) oZ oX
        (TopCat.ofHom (Point.continuousMap (Over.homMk I.subschemeι rfl))) k (k + 2 * r) (by omega)
    let gys : (⨁ k : ℕ, (Cohomology ℚ (TopCat.of (ComplexPoint (Over.mk (I.subschemeι ≫ fX)))) k : Type)) →ₗ[ℚ]
        (⨁ k : ℕ, (Cohomology ℚ (TopCat.of (ComplexPoint (Over.mk fX))) k : Type)) :=
      DirectSum.toModule ℚ ℕ _ fun k =>
        (DirectSum.lof ℚ ℕ (fun j => Cohomology ℚ (TopCat.of (ComplexPoint (Over.mk fX))) j)
          (k + 2 * r)).comp (gysinDeg k)
    show gys.baseChange ℂ ((DirectSum.lof ℚ ℕ
          (fun k => Cohomology ℚ (TopCat.of (ComplexPoint (Over.mk (I.subschemeι ≫ fX)))) k)
          (pq.1 + pq.2).toNat).baseChange ℂ η) ∈
        (smoothProjectiveBettiHodgeStructure (Over.mk fX)).piece (pq.1 + (r : ℤ), pq.2 + (r : ℤ))
    have hcompEq : gys.comp (DirectSum.lof ℚ ℕ
          (fun k => Cohomology ℚ (TopCat.of (ComplexPoint (Over.mk (I.subschemeι ≫ fX)))) k) (pq.1 + pq.2).toNat) =
        (DirectSum.lof ℚ ℕ (fun k => Cohomology ℚ (TopCat.of (ComplexPoint (Over.mk fX))) k)
          ((pq.1 + pq.2).toNat + 2 * r)).comp (gysinDeg (pq.1 + pq.2).toNat) := by
      apply LinearMap.ext
      intro x
      simp only [LinearMap.comp_apply]
      simp only [gys]
      rw [DirectSum.toModule_lof, LinearMap.comp_apply]
    have hstep : gys.baseChange ℂ ((DirectSum.lof ℚ ℕ
          (fun k => Cohomology ℚ (TopCat.of (ComplexPoint (Over.mk (I.subschemeι ≫ fX)))) k) (pq.1 + pq.2).toNat).baseChange ℂ η) =
        (DirectSum.lof ℚ ℕ (fun k => Cohomology ℚ (TopCat.of (ComplexPoint (Over.mk fX))) k)
          ((pq.1 + pq.2).toNat + 2 * r)).baseChange ℂ
          ((gysinDeg (pq.1 + pq.2).toNat).baseChange ℂ η) := by
      rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, ← LinearMap.comp_apply,
        ← LinearMap.baseChange_comp, hcompEq]
    rw [hstep]
    have hoX : ∀ (y : ComplexPoint (Over.mk fX)) (φ : OpenPartialHomeomorph (ComplexPoint (Over.mk fX)) (Fin n → ℂ)),
        φ ∈ IsManifold.maximalAtlas (modelWithCornersSelf ℂ (Fin n → ℂ)) ⊤ (ComplexPoint (Over.mk fX)) →
        ∀ hy : y ∈ φ.source,
          (relativeHomologyProjection ℤ (pointComplementPair y) (2 * n)).hom
            ((TauCeti.uliftIntHomologyIso (TopCat.of (ComplexPoint (Over.mk fX))) (2 * n)).hom
              (oX.fundamentalClass (Module.finrank_fin_fun ℝ))) = chartLocalClass n φ y hy :=
      fun y φ hφ hy => complexChartTauOrientationData_spec n (ComplexPoint (Over.mk fX)) y φ hφ hy
    have hoZ : ∀ (y : ComplexPoint (Over.mk (I.subschemeι ≫ fX)))
        (φ : OpenPartialHomeomorph (ComplexPoint (Over.mk (I.subschemeι ≫ fX))) (Fin (n - r) → ℂ)),
        φ ∈ IsManifold.maximalAtlas (modelWithCornersSelf ℂ (Fin (n - r) → ℂ)) ⊤ (ComplexPoint (Over.mk (I.subschemeι ≫ fX))) →
        ∀ hy : y ∈ φ.source,
          (relativeHomologyProjection ℤ (pointComplementPair y) (2 * (n - r))).hom
            ((TauCeti.uliftIntHomologyIso (TopCat.of (ComplexPoint (Over.mk (I.subschemeι ≫ fX)))) (2 * (n - r))).hom
              (oZ.fundamentalClass (Module.finrank_fin_fun ℝ))) =
            chartLocalClass (n - r) φ y hy :=
      fun y φ hφ hy => complexChartTauOrientationData_spec (n - r) (ComplexPoint (Over.mk (I.subschemeι ≫ fX))) y φ hφ hy
    have hgysEq := blowupHodgeActionGysinEqAux n r hrn hoX hoZ
      (Over.homMk I.subschemeι rfl) (pq.1 + pq.2).toNat
    rw [show gysinDeg (pq.1 + pq.2).toNat =
        @complexOrientedGysinPushforwardNat ℚ _ (2 * (n - r)) (2 * n) (ComplexPoint (Over.mk (I.subschemeι ≫ fX)))
          (ComplexPoint (Over.mk fX)) _ _
          (Classical.choose (complexChartTauOrientation (n - r) (ComplexPoint (Over.mk (I.subschemeι ≫ fX))))) _ _ _
          (Classical.choose (complexChartTauOrientation n (ComplexPoint (Over.mk fX)))) _
          (Classical.choose (Classical.choose_spec
            (complexChartTauOrientation (n - r) (ComplexPoint (Over.mk (I.subschemeι ≫ fX))))))
          (Classical.choose (Classical.choose_spec
            (complexChartTauOrientation n (ComplexPoint (Over.mk fX)))))
          (TopCat.ofHom (Point.continuousMap (Over.homMk I.subschemeι rfl)))
          (pq.1 + pq.2).toNat ((pq.1 + pq.2).toNat + 2 * r) (by omega) from hgysEq]
    exact (hIG (pq.1 + pq.2).toNat).2.1 pq.1 pq.2 η hξ
  · rw [h0, map_zero]
    exact Submodule.zero_mem _
section

variable {X : Scheme.{0}} (fX : X ⟶ Spec (CommRingCat.of ℂ)) (n r : ℕ)
    [IsIntegral X] [ConnectedSpace X] [SmoothOfRelativeDimension n fX] [AlgebraicGeometry.IsProjective fX]
    (I : X.IdealSheafData) [Nonempty I.subscheme] [ConnectedSpace I.subscheme]
    [IsIntegral I.subscheme]
    [SmoothOfRelativeDimension (n - r) (I.subschemeι ≫ fX)]
    (hr : 2 ≤ r) (hrn : r ≤ n)

private theorem blowupHodgeActionPiRightProj {m : ℕ} {B : Type} [AddCommGroup B] [Module ℚ B]
    (ζ : ℂ ⊗[ℚ] (Fin m → B)) (j : Fin m) :
    TensorProduct.piRight ℚ ℂ ℂ (fun _ : Fin m => B) ζ j =
      (LinearMap.proj (R := ℚ) (φ := fun _ : Fin m => B) j).baseChange ℂ ζ := by
  induction ζ using TensorProduct.inductionOn with
  | tmul c x => simp
  | add x y hx hy => simp only [map_add, Pi.add_apply, hx, hy]

private theorem blowupHodgeActionActionHomEq {H : Type} [AddCommGroup H] [Module ℚ H]
    [FiniteDimensional ℚ H] (D : RationalHodgeStructure H)
    {G1 : Grp (Over (Spec (CommRingCat.of ℚ)))}
    (e : G1 ⟶ Subobject.underlying.obj (Offline.hodgeGroup H D).1)
    (g : (Spec (CommRingCat.of ℂ)).asOver (Spec (CommRingCat.of ℚ)) ⟶
      (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).obj G1)
    (v : ℂ ⊗[ℚ] H) :
    hodgeGroupComplexPointActionHom H D
        (g ≫ (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map e) v =
      ((Algebra.TensorProduct.basis ℂ (Module.finBasis ℚ H)).toGL.symm
        ((TauCeti.GeneralLinear.schemePointsMulEquiv (Module.finrank ℚ H) ℂ)
          (g ≫ (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map e ≫
            (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map
              (Subobject.arrow (Offline.hodgeGroup H D).1)))) v := by
  have hgB : ∀ (pt : (Spec (CommRingCat.of ℂ)).asOver (Spec (CommRingCat.of ℚ)) ⟶
      (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).obj
        (Subobject.underlying.obj (Offline.hodgeGroup H D).1)),
      (hodgeGroupComplexPointActionHom H D pt) =
        (Algebra.TensorProduct.basis ℂ (Module.finBasis ℚ H)).toGL.symm
          ((TauCeti.GeneralLinear.schemePointsMulEquiv (Module.finrank ℚ H) ℂ)
            (pt ≫ (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map
              (Subobject.arrow (Offline.hodgeGroup H D).1))) :=
    fun pt => rfl
  have hpt := hgB (g ≫ (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map e)
  have hassoc := Category.assoc (f := g)
    (g := (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map e)
    (h := (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map
      (Subobject.arrow (Offline.hodgeGroup H D).1))
  exact (congrFun (congrArg DFunLike.coe hpt) v).trans
    (congrArg (fun pt : (Spec (CommRingCat.of ℂ)).asOver (Spec (CommRingCat.of ℚ)) ⟶
        (TauCeti.GeneralLinear.groupScheme ℚ (Module.finrank ℚ H)).X =>
      (((Algebra.TensorProduct.basis ℂ (Module.finBasis ℚ H)).toGL.symm
        ((TauCeti.GeneralLinear.schemePointsMulEquiv (Module.finrank ℚ H) ℂ) pt)) v)) hassoc)

private theorem blowupHodgeActionInclZPiece {VX VZ : Type} [AddCommGroup VX] [Module ℚ VX]
    [FiniteDimensional ℚ VX] [AddCommGroup VZ] [Module ℚ VZ] [FiniteDimensional ℚ VZ]
    (HX : RationalHodgeStructure VX) (HZ : RationalHodgeStructure VZ) (r : ℕ) (hr : 2 ≤ r)
    (l : Fin (r - 1)) (pq : ℤ × ℤ) :
    (HZ.piece pq).map (((LinearMap.inr ℚ VX (Fin (r - 1) → VZ)).comp
        (LinearMap.single ℚ (fun _ : Fin (r - 1) => VZ) l)).baseChange ℂ) ≤
      (prodRationalHodgeStructure HX
        (piRationalHodgeStructure (fun j : Fin (r - 1) =>
          tateTwist HZ (-(((j : ℕ) : ℤ) + 1))))).piece
        (pq.1 + ((l : ℕ) : ℤ) + 1, pq.2 + ((l : ℕ) : ℤ) + 1) := by
  intro ξ hξ
  obtain ⟨η, hη, rfl⟩ := hξ
  rw [prodPiRationalHodgeStructure_piece_mem HX
    (fun j : Fin (r - 1) => tateTwist HZ (-(((j : ℕ) : ℤ) + 1)))
    (pq.1 + ((l : ℕ) : ℤ) + 1, pq.2 + ((l : ℕ) : ℤ) + 1)]
  refine ⟨?_, fun j => ?_⟩
  · rw [Stacks.Cube.prodRight_fst]
    have hr0 : (LinearMap.fst ℚ VX (Fin (r - 1) → VZ)).comp
        ((LinearMap.inr ℚ VX (Fin (r - 1) → VZ)).comp
          (LinearMap.single ℚ (fun _ : Fin (r - 1) => VZ) l)) = 0 := by
      ext x; simp
    have h0 : (LinearMap.fst ℚ VX (Fin (r - 1) → VZ)).baseChange ℂ
        ((((LinearMap.inr ℚ VX (Fin (r - 1) → VZ)).comp
          (LinearMap.single ℚ (fun _ : Fin (r - 1) => VZ) l)).baseChange ℂ) η) = 0 := by
      rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, hr0]
      simp
    rw [h0]; exact Submodule.zero_mem _
  · rw [blowupHodgeActionPiRightProj, Stacks.Cube.prodRight_snd,
      ← LinearMap.comp_apply, ← LinearMap.comp_apply,
      ← LinearMap.baseChange_comp, ← LinearMap.baseChange_comp]
    have hrZ : ((LinearMap.proj (R := ℚ) (φ := fun _ : Fin (r - 1) => VZ) j).comp
          (LinearMap.snd ℚ VX (Fin (r - 1) → VZ))).comp
          ((LinearMap.inr ℚ VX (Fin (r - 1) → VZ)).comp
            (LinearMap.single ℚ (fun _ : Fin (r - 1) => VZ) l)) =
        if j = l then LinearMap.id else 0 := by
      ext x
      by_cases hj : j = l <;> simp [hj, LinearMap.single_apply]
    rw [hrZ]
    by_cases hj : j = l
    · subst hj
      rw [if_pos rfl]
      simp only [LinearMap.baseChange_id, LinearMap.id_apply]
      show η ∈ HZ.piece (pq.1 + ((j : ℕ) : ℤ) + 1 + -(((j : ℕ) : ℤ) + 1),
        pq.2 + ((j : ℕ) : ℤ) + 1 + -(((j : ℕ) : ℤ) + 1))
      rw [show pq.1 + ((j : ℕ) : ℤ) + 1 + -(((j : ℕ) : ℤ) + 1) = pq.1 from by omega,
        show pq.2 + ((j : ℕ) : ℤ) + 1 + -(((j : ℕ) : ℤ) + 1) = pq.2 from by omega]
      exact hη
    · rw [if_neg hj]
      simp

private theorem blowupHodgeActionProjZPiece {VX VZ : Type} [AddCommGroup VX] [Module ℚ VX]
    [FiniteDimensional ℚ VX] [AddCommGroup VZ] [Module ℚ VZ] [FiniteDimensional ℚ VZ]
    (HX : RationalHodgeStructure VX) (HZ : RationalHodgeStructure VZ) (r : ℕ) (hr : 2 ≤ r)
    (l : Fin (r - 1)) (pq : ℤ × ℤ) :
    ((prodRationalHodgeStructure HX
        (piRationalHodgeStructure (fun j : Fin (r - 1) =>
          tateTwist HZ (-(((j : ℕ) : ℤ) + 1))))).piece pq).map
      (((LinearMap.proj (R := ℚ) (φ := fun _ : Fin (r - 1) => VZ) l).comp
        (LinearMap.snd ℚ VX (Fin (r - 1) → VZ))).baseChange ℂ) ≤
      HZ.piece (pq.1 + -(((l : ℕ) : ℤ) + 1), pq.2 + -(((l : ℕ) : ℤ) + 1)) := by
  intro ξ hξ
  obtain ⟨η, hη, rfl⟩ := hξ
  have h := ((prodPiRationalHodgeStructure_piece_mem HX
    (fun j : Fin (r - 1) => tateTwist HZ (-(((j : ℕ) : ℤ) + 1))) pq η).mp hη).2 l
  rw [LinearMap.baseChange_comp, LinearMap.comp_apply, ← Stacks.Cube.prodRight_snd,
    ← blowupHodgeActionPiRightProj]
  exact h

private theorem blowupHodgeActionUnitFix (Y : Over (Spec (CommRingCat.of ℂ)))
    [IsIntegral Y.left] [Smooth Y.hom] [AlgebraicGeometry.IsProjective Y.hom]
    [FiniteDimensional ℚ (⨁ k : ℕ, (Cohomology ℚ (TopCat.of (ComplexPoint Y)) k : Type))]
    (pt : (Spec (CommRingCat.of ℂ)).asOver (Spec (CommRingCat.of ℚ)) ⟶
      (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).obj
        (Subobject.underlying.obj
          (Offline.hodgeGroup (⨁ k : ℕ, (Cohomology ℚ (TopCat.of (ComplexPoint Y)) k : Type))
            (smoothProjectiveBettiHodgeStructure Y)).1)) :
    let D := smoothProjectiveBettiHodgeStructure Y
    let V := ⨁ k : ℕ, (Cohomology ℚ (TopCat.of (ComplexPoint Y)) k : Type)
    let Fix := Offline.hodgeGroupComplexFixedSubspace V D
    let u0 : Cohomology ℚ (TopCat.of (ComplexPoint Y)) 0 :=
      (((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) 0).mapIso
        (bettiHcCochainIso ℚ (TopCat.of (ComplexPoint Y))).symm).toLinearEquiv.symm
        (TopCat.singularCohomologyZeroOne (k := ℚ) (TopCat.of (ComplexPoint Y))))
    let unit : V := DirectSum.lof ℚ ℕ (fun k => Cohomology ℚ (TopCat.of (ComplexPoint Y)) k) 0 u0
    let a := hodgeGroupComplexPointActionHom V D pt
    ((1 : ℂ) ⊗ₜ[ℚ] unit ∈ Fix ∧ a ((1 : ℂ) ⊗ₜ[ℚ] unit) = (1 : ℂ) ⊗ₜ[ℚ] unit) ∧
    ((∀ x : V, (1 : ℂ) ⊗ₜ[ℚ] x ∈ Fix ↔ (1 : ℂ) ⊗ₜ[ℚ] x ∈ ⨆ p : ℤ, D.piece (p, p)) ∧
      ∀ y : ℂ ⊗[ℚ] V, y ∈ Fix → a y = y) := by
  intro D V Fix u0 unit a
  have hUnitMem : (1 : ℂ) ⊗ₜ[ℚ] unit ∈ Fix := by
    have hu : (1 : ℂ) ⊗ₜ[ℚ] unit ∈ D.piece (0, 0) := by
      rw [smoothProjectiveBettiHodgeStructure_piece Y]
      exact degreeZero_mem_componentwiseBettiHodgePiece Y u0
    exact hodgeGroupDiagonalSpan_le_fixedSubspace V D
      (Submodule.subset_span ⟨⟨unit, (le_iSup (fun p : ℤ => D.piece (p, p)) 0) hu⟩, rfl⟩)
  refine ⟨⟨hUnitMem, (mem_hodgeGroupComplexFixedSubspace_iff V D _).1 hUnitMem pt⟩, ?_⟩
  refine ⟨fun x => ⟨hodgeGroupRationalFixed_mem_diagonal V D x,
    fun hx => hodgeGroupDiagonalSpan_le_fixedSubspace V D
      (Submodule.subset_span ⟨⟨x, hx⟩, rfl⟩)⟩, ?_⟩
  intro y hy
  exact (mem_hodgeGroupComplexFixedSubspace_iff V D y).1 hy pt

private theorem blowupHodgeActionBlocksAux {VX VZ VB : Type} [AddCommGroup VX] [Module ℚ VX]
    [FiniteDimensional ℚ VX] [AddCommGroup VZ] [Module ℚ VZ] [FiniteDimensional ℚ VZ]
    [AddCommGroup VB] [Module ℚ VB] [FiniteDimensional ℚ VB]
    (HX : RationalHodgeStructure VX) (HZ : RationalHodgeStructure VZ) (HB : RationalHodgeStructure VB)
    (r : ℕ)
    (decEquiv : (VX × (Fin (r - 1) → VZ)) ≃ₗ[ℚ] VB)
    (decX : VX →ₗ[ℚ] VB) (decZ : Fin (r - 1) → VZ →ₗ[ℚ] VB)
    (eG : Subobject.underlying.obj (Offline.hodgeGroup (VX × (Fin (r - 1) → VZ))
        (prodRationalHodgeStructure HX
          (piRationalHodgeStructure (fun l : Fin (r - 1) =>
            tateTwist HZ (-(((l : ℕ) : ℤ) + 1)))))).1 ≅
      Subobject.underlying.obj (Offline.hodgeGroup VB HB).1)
    (χX : Subobject.underlying.obj (Offline.hodgeGroup VB HB).1 ⟶
      Subobject.underlying.obj (Offline.hodgeGroup VX HX).1)
    (χZ : Subobject.underlying.obj (Offline.hodgeGroup VB HB).1 ⟶
      Subobject.underlying.obj (Offline.hodgeGroup VZ HZ).1)
    (hdecXhyp : ∀ η : ℂ ⊗[ℚ] VX, decX.baseChange ℂ η =
      decEquiv.toLinearMap.baseChange ℂ ((LinearMap.inl ℚ VX (Fin (r - 1) → VZ)).baseChange ℂ η))
    (hdecZhyp : ∀ (l : Fin (r - 1)) (η : ℂ ⊗[ℚ] VZ), (decZ l).baseChange ℂ η =
      decEquiv.toLinearMap.baseChange ℂ
        (((LinearMap.inr ℚ VX (Fin (r - 1) → VZ)).comp
          (LinearMap.single ℚ (fun _ : Fin (r - 1) => VZ) l)).baseChange ℂ η))
    (hBwdEqHyp : ∀ pT : (Spec (CommRingCat.of ℂ)).asOver (Spec (CommRingCat.of ℚ)) ⟶
        (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).obj
          (Subobject.underlying.obj (Offline.hodgeGroup VB HB).1),
      (decEquiv.toLinearMap.baseChange ℂ).comp
          (((Algebra.TensorProduct.basis ℂ (Module.finBasis ℚ (VX × (Fin (r - 1) → VZ)))).toGL.symm
            ((TauCeti.GeneralLinear.schemePointsMulEquiv
              (Module.finrank ℚ (VX × (Fin (r - 1) → VZ))) ℂ)
              (pT ≫ (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map eG.inv ≫
                (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map
                  (Subobject.arrow (Offline.hodgeGroup (VX × (Fin (r - 1) → VZ))
                    (prodRationalHodgeStructure HX (piRationalHodgeStructure (fun l : Fin (r - 1) => tateTwist HZ (-(((l : ℕ) : ℤ) + 1)))))).1)))).toLinearMap) =
        (((Algebra.TensorProduct.basis ℂ (Module.finBasis ℚ VB)).toGL.symm
            ((TauCeti.GeneralLinear.schemePointsMulEquiv (Module.finrank ℚ VB) ℂ)
              (pT ≫ (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map
                (Subobject.arrow (Offline.hodgeGroup VB HB).1)))).toLinearMap).comp
          (decEquiv.toLinearMap.baseChange ℂ))
    (hCommXHyp : ∀ pT : (Spec (CommRingCat.of ℂ)).asOver (Spec (CommRingCat.of ℚ)) ⟶
        (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).obj
          (Subobject.underlying.obj (Offline.hodgeGroup VB HB).1),
      (((Algebra.TensorProduct.basis ℂ (Module.finBasis ℚ (VX × (Fin (r - 1) → VZ)))).toGL.symm
          ((TauCeti.GeneralLinear.schemePointsMulEquiv
            (Module.finrank ℚ (VX × (Fin (r - 1) → VZ))) ℂ)
            (pT ≫ (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map eG.inv ≫
              (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map
                (Subobject.arrow (Offline.hodgeGroup (VX × (Fin (r - 1) → VZ)) (prodRationalHodgeStructure HX (piRationalHodgeStructure (fun l : Fin (r - 1) => tateTwist HZ (-(((l : ℕ) : ℤ) + 1)))))).1)))).toLinearMap).comp
          ((LinearMap.inl ℚ VX (Fin (r - 1) → VZ)).baseChange ℂ) =
        ((LinearMap.inl ℚ VX (Fin (r - 1) → VZ)).baseChange ℂ).comp
          (((Algebra.TensorProduct.basis ℂ (Module.finBasis ℚ VX)).toGL.symm
            ((TauCeti.GeneralLinear.schemePointsMulEquiv (Module.finrank ℚ VX) ℂ)
              (pT ≫ (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map χX ≫
                (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map
                  (Subobject.arrow (Offline.hodgeGroup VX HX).1)))).toLinearMap))
    (hCommZHyp : ∀ (l : Fin (r - 1))
      (pT : (Spec (CommRingCat.of ℂ)).asOver (Spec (CommRingCat.of ℚ)) ⟶
        (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).obj
          (Subobject.underlying.obj (Offline.hodgeGroup VB HB).1)),
      (((Algebra.TensorProduct.basis ℂ (Module.finBasis ℚ (VX × (Fin (r - 1) → VZ)))).toGL.symm
          ((TauCeti.GeneralLinear.schemePointsMulEquiv
            (Module.finrank ℚ (VX × (Fin (r - 1) → VZ))) ℂ)
            (pT ≫ (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map eG.inv ≫
              (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map
                (Subobject.arrow (Offline.hodgeGroup (VX × (Fin (r - 1) → VZ)) (prodRationalHodgeStructure HX (piRationalHodgeStructure (fun l : Fin (r - 1) => tateTwist HZ (-(((l : ℕ) : ℤ) + 1)))))).1)))).toLinearMap).comp
          (((LinearMap.inr ℚ VX (Fin (r - 1) → VZ)).comp
            (LinearMap.single ℚ (fun _ : Fin (r - 1) => VZ) l)).baseChange ℂ) =
        (((LinearMap.inr ℚ VX (Fin (r - 1) → VZ)).comp
            (LinearMap.single ℚ (fun _ : Fin (r - 1) => VZ) l)).baseChange ℂ).comp
          (((Algebra.TensorProduct.basis ℂ (Module.finBasis ℚ VZ)).toGL.symm
            ((TauCeti.GeneralLinear.schemePointsMulEquiv (Module.finrank ℚ VZ) ℂ)
              (pT ≫ (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map χZ ≫
                (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map
                  (Subobject.arrow (Offline.hodgeGroup VZ HZ).1)))).toLinearMap)) :
    ∀ g : (Spec (CommRingCat.of ℂ)).asOver (Spec (CommRingCat.of ℚ)) ⟶
        (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).obj
          (Subobject.underlying.obj (Offline.hodgeGroup VB HB).1),
      (hodgeGroupComplexPointActionHom VB HB g).toLinearMap.comp (decX.baseChange ℂ) =
        (decX.baseChange ℂ).comp
          (hodgeGroupComplexPointActionHom VX HX
            (g ≫ (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map χX)).toLinearMap ∧
      ∀ l : Fin (r - 1),
        (hodgeGroupComplexPointActionHom VB HB g).toLinearMap.comp ((decZ l).baseChange ℂ) =
          ((decZ l).baseChange ℂ).comp
            (hodgeGroupComplexPointActionHom VZ HZ
              (g ≫ (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map χZ)).toLinearMap := by
  intro g
  let inclX : VX →ₗ[ℚ] (VX × (Fin (r - 1) → VZ)) := LinearMap.inl ℚ VX (Fin (r - 1) → VZ)
  have hgB : ∀ (H : Type) [AddCommGroup H] [Module ℚ H] [FiniteDimensional ℚ H]
      (D : RationalHodgeStructure H)
      (p : (Spec (CommRingCat.of ℂ)).asOver (Spec (CommRingCat.of ℚ)) ⟶
        (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).obj
          (Subobject.underlying.obj (Offline.hodgeGroup H D).1)),
      (hodgeGroupComplexPointActionHom H D p) =
        (Algebra.TensorProduct.basis ℂ (Module.finBasis ℚ H)).toGL.symm
          ((TauCeti.GeneralLinear.schemePointsMulEquiv (Module.finrank ℚ H) ℂ)
            (p ≫ (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map
              (Subobject.arrow (Offline.hodgeGroup H D).1))) :=
    fun H _ _ _ D p => rfl
  refine ⟨?_, ?_⟩
  ·
    have hCommX := hCommXHyp g
    have hBwdℂ := hBwdEqHyp g
    have hdecX := hdecXhyp
    show (hodgeGroupComplexPointActionHom VB HB g).toLinearMap ∘ₗ decX.baseChange ℂ =
      decX.baseChange ℂ ∘ₗ
        (hodgeGroupComplexPointActionHom VX HX
          (g ≫ (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map χX)).toLinearMap
    simp only [hgB]
    apply LinearMap.ext
    intro η
    have hb := LinearMap.congr_fun hBwdℂ (inclX.baseChange ℂ η)
    have hc := LinearMap.congr_fun hCommX η
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at hb
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at hc
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    have h1 := congrArg
      (fun pt : (Spec (CommRingCat.of ℂ)).asOver (Spec (CommRingCat.of ℚ)) ⟶
          (TauCeti.GeneralLinear.groupScheme ℚ
            (Module.finrank ℚ (VX × (Fin (r - 1) → VZ)))).X =>
        (((Algebra.TensorProduct.basis ℂ
            (Module.finBasis ℚ (VX × (Fin (r - 1) → VZ)))).toGL.symm
          ((TauCeti.GeneralLinear.schemePointsMulEquiv
            (Module.finrank ℚ (VX × (Fin (r - 1) → VZ))) ℂ) pt)) (inclX.baseChange ℂ η)))
      (Category.assoc (f := g)
        (g := (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map eG.inv)
        (h := (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map
          (Subobject.arrow (Offline.hodgeGroup (VX × (Fin (r - 1) → VZ)) (prodRationalHodgeStructure HX (piRationalHodgeStructure (fun l : Fin (r - 1) => tateTwist HZ (-(((l : ℕ) : ℤ) + 1)))))).1)))
    have h2 := congrArg
      (fun pt : (Spec (CommRingCat.of ℂ)).asOver (Spec (CommRingCat.of ℚ)) ⟶
          (TauCeti.GeneralLinear.groupScheme ℚ (Module.finrank ℚ VX)).X =>
        (((Algebra.TensorProduct.basis ℂ (Module.finBasis ℚ VX)).toGL.symm
          ((TauCeti.GeneralLinear.schemePointsMulEquiv (Module.finrank ℚ VX) ℂ) pt)) η))
      (Category.assoc (f := g)
        (g := (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map χX)
        (h := (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map
          (Subobject.arrow (Offline.hodgeGroup VX HX).1)))
    rw [hdecX η]
    exact hb.symm.trans ((congrArg (decEquiv.toLinearMap.baseChange ℂ) (h1.trans hc)).trans
      ((hdecX _).symm.trans (congrArg (decX.baseChange ℂ) h2.symm)))
  · intro l
    have hCommZ := hCommZHyp l g
    have hBwdℂ := hBwdEqHyp g
    have hdecZ : ∀ η : ℂ ⊗[ℚ] VZ, (decZ l).baseChange ℂ η =
        decEquiv.toLinearMap.baseChange ℂ
          (((LinearMap.inr ℚ VX (Fin (r - 1) → VZ)).comp
            (LinearMap.single ℚ (fun _ : Fin (r - 1) => VZ) l)).baseChange ℂ η) := hdecZhyp l
    show (hodgeGroupComplexPointActionHom VB HB g).toLinearMap ∘ₗ (decZ l).baseChange ℂ =
      (decZ l).baseChange ℂ ∘ₗ
        (hodgeGroupComplexPointActionHom VZ HZ
          (g ≫ (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map χZ)).toLinearMap
    simp only [hgB]
    apply LinearMap.ext
    intro η
    have hb := LinearMap.congr_fun hBwdℂ
      ((((LinearMap.inr ℚ VX (Fin (r - 1) → VZ)).comp
        (LinearMap.single ℚ (fun _ : Fin (r - 1) => VZ) l)).baseChange ℂ η))
    have hc := LinearMap.congr_fun hCommZ η
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at hb
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at hc
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    have h1 := congrArg
      (fun pt : (Spec (CommRingCat.of ℂ)).asOver (Spec (CommRingCat.of ℚ)) ⟶
          (TauCeti.GeneralLinear.groupScheme ℚ
            (Module.finrank ℚ (VX × (Fin (r - 1) → VZ)))).X =>
        (((Algebra.TensorProduct.basis ℂ
            (Module.finBasis ℚ (VX × (Fin (r - 1) → VZ)))).toGL.symm
          ((TauCeti.GeneralLinear.schemePointsMulEquiv
            (Module.finrank ℚ (VX × (Fin (r - 1) → VZ))) ℂ) pt))
          ((((LinearMap.inr ℚ VX (Fin (r - 1) → VZ)).comp
            (LinearMap.single ℚ (fun _ : Fin (r - 1) => VZ) l)).baseChange ℂ η))))
      (Category.assoc (f := g)
        (g := (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map eG.inv)
        (h := (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map
          (Subobject.arrow (Offline.hodgeGroup (VX × (Fin (r - 1) → VZ)) (prodRationalHodgeStructure HX (piRationalHodgeStructure (fun l : Fin (r - 1) => tateTwist HZ (-(((l : ℕ) : ℤ) + 1)))))).1)))
    have h2 := congrArg
      (fun pt : (Spec (CommRingCat.of ℂ)).asOver (Spec (CommRingCat.of ℚ)) ⟶
          (TauCeti.GeneralLinear.groupScheme ℚ (Module.finrank ℚ VZ)).X =>
        (((Algebra.TensorProduct.basis ℂ (Module.finBasis ℚ VZ)).toGL.symm
          ((TauCeti.GeneralLinear.schemePointsMulEquiv (Module.finrank ℚ VZ) ℂ) pt)) η))
      (Category.assoc (f := g)
        (g := (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map χZ)
        (h := (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map
          (Subobject.arrow (Offline.hodgeGroup VZ HZ).1)))
    rw [hdecZ η]
    exact hb.symm.trans ((congrArg (decEquiv.toLinearMap.baseChange ℂ) (h1.trans hc)).trans
      ((hdecZ _).symm.trans (congrArg ((decZ l).baseChange ℂ) h2.symm)))

private theorem blowupHodgeActionPullGysAux {VX VZ VB : Type} [AddCommGroup VX] [Module ℚ VX]
    [FiniteDimensional ℚ VX] [AddCommGroup VZ] [Module ℚ VZ] [FiniteDimensional ℚ VZ]
    [AddCommGroup VB] [Module ℚ VB] [FiniteDimensional ℚ VB]
    (HX : RationalHodgeStructure VX) (HZ : RationalHodgeStructure VZ) (HB : RationalHodgeStructure VB)
    (r : ℕ) (hr : 2 ≤ r)
    (pull : VX →ₗ[ℚ] VZ) (gys : VZ →ₗ[ℚ] VX)
        (eG : Subobject.underlying.obj (Offline.hodgeGroup (VX × (Fin (r - 1) → VZ))
        (prodRationalHodgeStructure HX
          (piRationalHodgeStructure (fun l : Fin (r - 1) =>
            tateTwist HZ (-(((l : ℕ) : ℤ) + 1)))))).1 ≅
      Subobject.underlying.obj (Offline.hodgeGroup VB HB).1)    (χX : Subobject.underlying.obj (Offline.hodgeGroup VB HB).1 ⟶
      Subobject.underlying.obj (Offline.hodgeGroup VX HX).1)    (χZ : Subobject.underlying.obj (Offline.hodgeGroup VB HB).1 ⟶
      Subobject.underlying.obj (Offline.hodgeGroup VZ HZ).1)    (hpullmem : ∀ pq : ℤ × ℤ, (HX.piece pq).map (pull.baseChange ℂ) ≤ HZ.piece pq)
    (hgysmem : ∀ pq : ℤ × ℤ, (HZ.piece pq).map (gys.baseChange ℂ) ≤
      HX.piece (pq.1 + (r : ℤ), pq.2 + (r : ℤ)))
    (hXincl : ∀ pq : ℤ × ℤ, (HX.piece pq).map
      ((LinearMap.inl ℚ VX (Fin (r - 1) → VZ)).baseChange ℂ) ≤
      (prodRationalHodgeStructure HX (piRationalHodgeStructure (fun l : Fin (r - 1) => tateTwist HZ (-(((l : ℕ) : ℤ) + 1))))).piece pq)
    (hXproj : ∀ pq : ℤ × ℤ, ((prodRationalHodgeStructure HX (piRationalHodgeStructure (fun l : Fin (r - 1) => tateTwist HZ (-(((l : ℕ) : ℤ) + 1))))).piece pq).map
      ((LinearMap.fst ℚ VX (Fin (r - 1) → VZ)).baseChange ℂ) ≤ HX.piece pq)
    (hXsplit : (LinearMap.fst ℚ VX (Fin (r - 1) → VZ)).comp
      (LinearMap.inl ℚ VX (Fin (r - 1) → VZ)) = LinearMap.id)
        (hCommXHyp : ∀ pT : (Spec (CommRingCat.of ℂ)).asOver (Spec (CommRingCat.of ℚ)) ⟶
        (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).obj
          (Subobject.underlying.obj (Offline.hodgeGroup VB HB).1),
      (((Algebra.TensorProduct.basis ℂ (Module.finBasis ℚ (VX × (Fin (r - 1) → VZ)))).toGL.symm
          ((TauCeti.GeneralLinear.schemePointsMulEquiv
            (Module.finrank ℚ (VX × (Fin (r - 1) → VZ))) ℂ)
            (pT ≫ (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map eG.inv ≫
              (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map
                (Subobject.arrow (Offline.hodgeGroup (VX × (Fin (r - 1) → VZ)) (prodRationalHodgeStructure HX (piRationalHodgeStructure (fun l : Fin (r - 1) => tateTwist HZ (-(((l : ℕ) : ℤ) + 1)))))).1)))).toLinearMap).comp
          ((LinearMap.inl ℚ VX (Fin (r - 1) → VZ)).baseChange ℂ) =
        ((LinearMap.inl ℚ VX (Fin (r - 1) → VZ)).baseChange ℂ).comp
          (((Algebra.TensorProduct.basis ℂ (Module.finBasis ℚ VX)).toGL.symm
            ((TauCeti.GeneralLinear.schemePointsMulEquiv (Module.finrank ℚ VX) ℂ)
              (pT ≫ (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map χX ≫
                (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map
                  (Subobject.arrow (Offline.hodgeGroup VX HX).1)))).toLinearMap))    (hCommZHyp : ∀ (l : Fin (r - 1))
      (pT : (Spec (CommRingCat.of ℂ)).asOver (Spec (CommRingCat.of ℚ)) ⟶
        (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).obj
          (Subobject.underlying.obj (Offline.hodgeGroup VB HB).1)),
      (((Algebra.TensorProduct.basis ℂ (Module.finBasis ℚ (VX × (Fin (r - 1) → VZ)))).toGL.symm
          ((TauCeti.GeneralLinear.schemePointsMulEquiv
            (Module.finrank ℚ (VX × (Fin (r - 1) → VZ))) ℂ)
            (pT ≫ (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map eG.inv ≫
              (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map
                (Subobject.arrow (Offline.hodgeGroup (VX × (Fin (r - 1) → VZ)) (prodRationalHodgeStructure HX (piRationalHodgeStructure (fun l : Fin (r - 1) => tateTwist HZ (-(((l : ℕ) : ℤ) + 1)))))).1)))).toLinearMap).comp
          (((LinearMap.inr ℚ VX (Fin (r - 1) → VZ)).comp
            (LinearMap.single ℚ (fun _ : Fin (r - 1) => VZ) l)).baseChange ℂ) =
        (((LinearMap.inr ℚ VX (Fin (r - 1) → VZ)).comp
            (LinearMap.single ℚ (fun _ : Fin (r - 1) => VZ) l)).baseChange ℂ).comp
          (((Algebra.TensorProduct.basis ℂ (Module.finBasis ℚ VZ)).toGL.symm
            ((TauCeti.GeneralLinear.schemePointsMulEquiv (Module.finrank ℚ VZ) ℂ)
              (pT ≫ (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map χZ ≫
                (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map
                  (Subobject.arrow (Offline.hodgeGroup VZ HZ).1)))).toLinearMap)) :
    ∀ g : (Spec (CommRingCat.of ℂ)).asOver (Spec (CommRingCat.of ℚ)) ⟶
        (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).obj
          (Subobject.underlying.obj (Offline.hodgeGroup VB HB).1),
      (pull.baseChange ℂ).comp
          (hodgeGroupComplexPointActionHom VX HX
            (g ≫ (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map χX)).toLinearMap =
        (hodgeGroupComplexPointActionHom VZ HZ
          (g ≫ (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map χZ)).toLinearMap.comp
          (pull.baseChange ℂ) ∧
      (gys.baseChange ℂ).comp
          (hodgeGroupComplexPointActionHom VZ HZ
            (g ≫ (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map χZ)).toLinearMap =
        (hodgeGroupComplexPointActionHom VX HX
          (g ≫ (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map χX)).toLinearMap.comp
          (gys.baseChange ℂ) := by
  intro g
  let inclX : VX →ₗ[ℚ] (VX × (Fin (r - 1) → VZ)) := LinearMap.inl ℚ VX (Fin (r - 1) → VZ)
  let projX : (VX × (Fin (r - 1) → VZ)) →ₗ[ℚ] VX := LinearMap.fst ℚ VX (Fin (r - 1) → VZ)
  have haE := fun v => blowupHodgeActionActionHomEq (prodRationalHodgeStructure HX (piRationalHodgeStructure (fun l : Fin (r - 1) => tateTwist HZ (-(((l : ℕ) : ℤ) + 1))))) eG.inv g v
  have haX := fun v => blowupHodgeActionActionHomEq HX χX g v
  have haZ := fun v => blowupHodgeActionActionHomEq HZ χZ g v
  let l0 : Fin (r - 1) := ⟨0, by omega⟩
  have hl0v : (l0 : ℕ) = 0 := rfl
  let inclZ0 : VZ →ₗ[ℚ] (VX × (Fin (r - 1) → VZ)) :=
    (LinearMap.inr ℚ VX (Fin (r - 1) → VZ)).comp
      (LinearMap.single ℚ (fun _ : Fin (r - 1) => VZ) l0)
  let projZ0 : (VX × (Fin (r - 1) → VZ)) →ₗ[ℚ] VZ :=
    (LinearMap.proj (R := ℚ) (φ := fun _ : Fin (r - 1) => VZ) l0).comp
      (LinearMap.snd ℚ VX (Fin (r - 1) → VZ))
  have hprojZ0inclZ0 : projZ0.comp inclZ0 = LinearMap.id := by
    ext x; simp [projZ0, inclZ0]
  have hinclZ0 : ∀ pq : ℤ × ℤ, (HZ.piece pq).map (inclZ0.baseChange ℂ) ≤
      (prodRationalHodgeStructure HX (piRationalHodgeStructure (fun l : Fin (r - 1) => tateTwist HZ (-(((l : ℕ) : ℤ) + 1))))).piece (pq.1 + 1, pq.2 + 1) := by
    intro pq
    have h := blowupHodgeActionInclZPiece HX HZ r hr l0 pq
    have hidx : (pq.1 + ((l0 : ℕ) : ℤ) + 1, pq.2 + ((l0 : ℕ) : ℤ) + 1) =
        (pq.1 + 1, pq.2 + 1) := by
      ext <;> simp [hl0v]
    rw [hidx] at h
    exact h
  have hprojZ0 : ∀ pq : ℤ × ℤ, ((prodRationalHodgeStructure HX (piRationalHodgeStructure (fun l : Fin (r - 1) => tateTwist HZ (-(((l : ℕ) : ℤ) + 1))))).piece pq).map (projZ0.baseChange ℂ) ≤
      HZ.piece (pq.1 - 1, pq.2 - 1) := by
    intro pq
    have h := blowupHodgeActionProjZPiece HX HZ r hr l0 pq
    have hidx : (pq.1 + -(((l0 : ℕ) : ℤ) + 1), pq.2 + -(((l0 : ℕ) : ℤ) + 1)) =
        (pq.1 - 1, pq.2 - 1) := by
      ext <;> simp only [hl0v, Nat.cast_zero, zero_add, sub_eq_add_neg]
    rw [hidx] at h
    exact h
  refine ⟨?_, ?_⟩
  ·
    have hCommX := hCommXHyp g
    have hCommZ := hCommZHyp l0 g
    let pullE0 : (VX × (Fin (r - 1) → VZ)) →ₗ[ℚ] (VX × (Fin (r - 1) → VZ)) :=
      inclZ0.comp (pull.comp projX)
    have hpullEpiece : ∀ p q : ℤ, ((prodRationalHodgeStructure HX (piRationalHodgeStructure (fun l : Fin (r - 1) => tateTwist HZ (-(((l : ℕ) : ℤ) + 1))))).piece (p, q)).map (pullE0.baseChange ℂ) ≤
        (prodRationalHodgeStructure HX (piRationalHodgeStructure (fun l : Fin (r - 1) => tateTwist HZ (-(((l : ℕ) : ℤ) + 1))))).piece (p + 1, q + 1) := by
      intro p q ξ hξ
      obtain ⟨η, hη, rfl⟩ := hξ
      have h1 := hXproj (p, q) ⟨η, hη, rfl⟩
      have h2 := hpullmem (p, q) ⟨projX.baseChange ℂ η, h1, rfl⟩
      have h3 := hinclZ0 (p, q) ⟨pull.baseChange ℂ (projX.baseChange ℂ η), h2, rfl⟩
      have hpe : pullE0.baseChange ℂ η =
          inclZ0.baseChange ℂ (pull.baseChange ℂ (projX.baseChange ℂ η)) := by
        simp [pullE0, LinearMap.baseChange_comp, LinearMap.comp_apply]
      rw [hpe]; exact h3
    show (pull.baseChange ℂ).comp
        (hodgeGroupComplexPointActionHom VX HX
          (g ≫ (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map χX)).toLinearMap =
      (hodgeGroupComplexPointActionHom VZ HZ
        (g ≫ (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map χZ)).toLinearMap.comp
        (pull.baseChange ℂ)
    apply LinearMap.ext
    intro α
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, haX, haZ]
    have hcommE := (c_morphisms_equivariant (VX × (Fin (r - 1) → VZ)) (prodRationalHodgeStructure HX (piRationalHodgeStructure (fun l : Fin (r - 1) => tateTwist HZ (-(((l : ℕ) : ℤ) + 1))))) 1 pullE0
      hpullEpiece).1
      (g ≫ (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map eG.inv)
      (inclX.baseChange ℂ α)
    have hcommE := (congrArg (pullE0.baseChange ℂ) (haE (inclX.baseChange ℂ α))).symm.trans
      (hcommE.trans (haE (pullE0.baseChange ℂ (inclX.baseChange ℂ α))))
    have hbX := LinearMap.congr_fun hCommX α
    have hbZ := LinearMap.congr_fun hCommZ (pull.baseChange ℂ α)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at hbX hbZ
    rw [hbX] at hcommE
    have hpe : ∀ w : ℂ ⊗[ℚ] (VX × (Fin (r - 1) → VZ)), pullE0.baseChange ℂ w =
        inclZ0.baseChange ℂ (pull.baseChange ℂ (projX.baseChange ℂ w)) := by
      intro w; simp [pullE0, LinearMap.baseChange_comp, LinearMap.comp_apply]
    rw [hpe, hpe] at hcommE
    have hpx : ∀ w : ℂ ⊗[ℚ] VX, projX.baseChange ℂ (inclX.baseChange ℂ w) = w := by
      intro w
      rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, hXsplit]
      simp
    rw [hpx, hpx] at hcommE
    rw [hbZ] at hcommE
    have hfin := congrArg (projZ0.baseChange ℂ) hcommE
    have hpz : ∀ w : ℂ ⊗[ℚ] VZ, projZ0.baseChange ℂ (inclZ0.baseChange ℂ w) = w := by
      intro w
      rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, hprojZ0inclZ0]
      simp
    rw [hpz, hpz] at hfin
    exact hfin
  ·
    have hCommX := hCommXHyp g
    have hCommZ := hCommZHyp l0 g
    let gysE0 : (VX × (Fin (r - 1) → VZ)) →ₗ[ℚ] (VX × (Fin (r - 1) → VZ)) :=
      inclX.comp (gys.comp projZ0)
    have hgysEpiece : ∀ p q : ℤ, ((prodRationalHodgeStructure HX (piRationalHodgeStructure (fun l : Fin (r - 1) => tateTwist HZ (-(((l : ℕ) : ℤ) + 1))))).piece (p, q)).map (gysE0.baseChange ℂ) ≤
        (prodRationalHodgeStructure HX (piRationalHodgeStructure (fun l : Fin (r - 1) => tateTwist HZ (-(((l : ℕ) : ℤ) + 1))))).piece (p + ((r : ℤ) - 1), q + ((r : ℤ) - 1)) := by
      intro p q ξ hξ
      obtain ⟨η, hη, rfl⟩ := hξ
      have h1 := hprojZ0 (p, q) ⟨η, hη, rfl⟩
      have h2 := hgysmem (p - 1, q - 1) ⟨projZ0.baseChange ℂ η, h1, rfl⟩
      have h3 := hXincl (p - 1 + (r : ℤ), q - 1 + (r : ℤ))
        ⟨gys.baseChange ℂ (projZ0.baseChange ℂ η), h2, rfl⟩
      have hge : gysE0.baseChange ℂ η =
          inclX.baseChange ℂ (gys.baseChange ℂ (projZ0.baseChange ℂ η)) := by
        simp [gysE0, LinearMap.baseChange_comp, LinearMap.comp_apply]
      rw [hge]
      have hidx : (p + ((r : ℤ) - 1), q + ((r : ℤ) - 1)) =
          (p - 1 + (r : ℤ), q - 1 + (r : ℤ)) := by
        ext <;> omega
      rw [hidx]; exact h3
    show (gys.baseChange ℂ).comp
        (hodgeGroupComplexPointActionHom VZ HZ
          (g ≫ (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map χZ)).toLinearMap =
      (hodgeGroupComplexPointActionHom VX HX
        (g ≫ (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map χX)).toLinearMap.comp
        (gys.baseChange ℂ)
    apply LinearMap.ext
    intro β
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, haZ, haX]
    have hcommE := (c_morphisms_equivariant (VX × (Fin (r - 1) → VZ)) (prodRationalHodgeStructure HX (piRationalHodgeStructure (fun l : Fin (r - 1) => tateTwist HZ (-(((l : ℕ) : ℤ) + 1))))) ((r : ℤ) - 1)
      gysE0 hgysEpiece).1
      (g ≫ (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map eG.inv)
      (inclZ0.baseChange ℂ β)
    have hcommE := (congrArg (gysE0.baseChange ℂ) (haE (inclZ0.baseChange ℂ β))).symm.trans
      (hcommE.trans (haE (gysE0.baseChange ℂ (inclZ0.baseChange ℂ β))))
    have hbZ := LinearMap.congr_fun hCommZ β
    have hbX := LinearMap.congr_fun hCommX (gys.baseChange ℂ β)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at hbZ hbX
    rw [hbZ] at hcommE
    have hge : ∀ w : ℂ ⊗[ℚ] (VX × (Fin (r - 1) → VZ)), gysE0.baseChange ℂ w =
        inclX.baseChange ℂ (gys.baseChange ℂ (projZ0.baseChange ℂ w)) := by
      intro w; simp [gysE0, LinearMap.baseChange_comp, LinearMap.comp_apply]
    rw [hge, hge] at hcommE
    have hpz : ∀ w : ℂ ⊗[ℚ] VZ, projZ0.baseChange ℂ (inclZ0.baseChange ℂ w) = w := by
      intro w
      rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, hprojZ0inclZ0]
      simp
    rw [hpz, hpz] at hcommE
    rw [hbX] at hcommE
    have hfin := congrArg (projX.baseChange ℂ) hcommE
    have hpx : ∀ w : ℂ ⊗[ℚ] VX, projX.baseChange ℂ (inclX.baseChange ℂ w) = w := by
      intro w
      rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, hXsplit]
      simp
    rw [hpx, hpx] at hfin
    exact hfin


private theorem blowupHodgeActionPreservesAux (d : ℕ) (Y : Over (Spec (CommRingCat.of ℂ)))
    [IsIntegral Y.left] [Smooth Y.hom] [SmoothOfRelativeDimension d Y.hom]
    [AlgebraicGeometry.IsProjective Y.hom] [ConnectedSpace Y.left]
    [FiniteDimensional ℚ (⨁ k : ℕ, (Cohomology ℚ (TopCat.of (ComplexPoint Y)) k : Type))]
    (pt : (Spec (CommRingCat.of ℂ)).asOver (Spec (CommRingCat.of ℚ)) ⟶
      (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).obj
        (Subobject.underlying.obj
          (Offline.hodgeGroup (⨁ k : ℕ, (Cohomology ℚ (TopCat.of (ComplexPoint Y)) k : Type))
            (smoothProjectiveBettiHodgeStructure Y)).1)) :
    let D := smoothProjectiveBettiHodgeStructure Y
    let V := ⨁ k : ℕ, (Cohomology ℚ (TopCat.of (ComplexPoint Y)) k : Type)
  let cupDeg (T : TopCat.{0}) (p q : ℕ) :
      Cohomology ℚ T p →ₗ[ℚ] Cohomology ℚ T q →ₗ[ℚ] Cohomology ℚ T (p + q) :=
    { toFun := fun a =>
        { toFun := fun b => rationalCohomologyCupOnHC T p q a b
          map_add' := fun b₁ b₂ => (rationalCohomologyTauCetiEquiv T (p + q)).injective <| by
            simp [rationalCohomologyTauCetiEquiv_cup]
          map_smul' := fun c b => (rationalCohomologyTauCetiEquiv T (p + q)).injective <| by
            simp [rationalCohomologyTauCetiEquiv_cup] }
      map_add' := fun a₁ a₂ => LinearMap.ext fun b =>
        (rationalCohomologyTauCetiEquiv T (p + q)).injective <| by
          simp [rationalCohomologyTauCetiEquiv_cup]
      map_smul' := fun c a => LinearMap.ext fun b =>
        (rationalCohomologyTauCetiEquiv T (p + q)).injective <| by
          simp [rationalCohomologyTauCetiEquiv_cup] }
  let cup : LinearMap.BilinMap ℚ V V :=
    let T := TopCat.of (ComplexPoint Y)
    DirectSum.toModule ℚ ℕ (V →ₗ[ℚ] V) fun p =>
      LinearMap.flip (DirectSum.toModule ℚ ℕ (Cohomology ℚ T p →ₗ[ℚ] V) fun q =>
        LinearMap.flip ((cupDeg T p q).compr₂
          (DirectSum.lof ℚ ℕ (fun k => Cohomology ℚ T k) (p + q))))
  let pairing : LinearMap.BilinForm ℚ V :=
    cup.compr₂ (rationalIntegration d Y)
  let a := hodgeGroupComplexPointActionHom V D pt
    let T := TopCat.of (ComplexPoint Y)
    let Fix := Offline.hodgeGroupComplexFixedSubspace V D
    let u0 : Cohomology ℚ T 0 :=
      (((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) 0).mapIso
        (bettiHcCochainIso ℚ T).symm).toLinearEquiv.symm
        (TopCat.singularCohomologyZeroOne (k := ℚ) T))
    let unit : V := DirectSum.lof ℚ ℕ (fun k => Cohomology ℚ T k) 0 u0
    let cupC := LinearMap.BilinMap.baseChange ℂ cup
    let B := pairing.baseChange ℂ
    (∀ k : ℕ, let incl := DirectSum.lof ℚ ℕ (fun j => Cohomology ℚ T j) k
      (LinearMap.range (incl.baseChange ℂ)).map a.toLinearMap =
        LinearMap.range (incl.baseChange ℂ)) ∧
    (∀ x y, a (cupC x y) = cupC (a x) (a y)) ∧
    (∀ x y, B (a x) (a y) = B x y) ∧
    ((1 : ℂ) ⊗ₜ[ℚ] unit ∈ Fix ∧ a ((1 : ℂ) ⊗ₜ[ℚ] unit) = (1 : ℂ) ⊗ₜ[ℚ] unit) ∧
    ((∀ x : V, (1 : ℂ) ⊗ₜ[ℚ] x ∈ Fix ↔ (1 : ℂ) ⊗ₜ[ℚ] x ∈ ⨆ p : ℤ, D.piece (p, p)) ∧
      ∀ y : ℂ ⊗[ℚ] V, y ∈ Fix → a y = y) :=
  by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro k
    exact blowupHodgeActionDeg Y pt k
  · exact (blowupHodgeActionCupPairing d Y pt).1
  · exact (blowupHodgeActionCupPairing d Y pt).2
  · exact (blowupHodgeActionUnitFix Y pt).1
  · exact (blowupHodgeActionUnitFix Y pt).2

/-- Blowup Hodge action: `dec` is a rational Hodge isomorphism, the Hodge group of the
blowup acts through rational algebraic homomorphisms `G → Hod_X` and `G → Hod_Z` as
`gX ⊕ gZ^{⊕(r-1)}` with one `gZ` on every center copy, preserving cohomological degree and
parity, the actual graded rational cup product and full cup-trace Poincaré pairing, fixing
units and all complexified rational Hodge classes, and making `ι*` and the graded oriented
Gysin pushforward `ι_*` equivariant between the `X` and `Z` representations. -/
@[blueprint "ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action"]
theorem blowupHodgeAction :
    let YX : Over (Spec (CommRingCat.of ℂ)) := Over.mk fX
    let YZ : Over (Spec (CommRingCat.of ℂ)) := Over.mk (I.subschemeι ≫ fX)
    let YB : Over (Spec (CommRingCat.of ℂ)) := Over.mk (I.blowUpπ ≫ fX)
    letI : Smooth YX.hom := SmoothOfRelativeDimension.smooth (n := n) (f := fX)
    letI : AlgebraicGeometry.IsProjective YX.hom := by dsimp [YX]; infer_instance
    letI : Smooth YZ.hom := SmoothOfRelativeDimension.smooth (n := n - r) (f := I.subschemeι ≫ fX)
    letI : AlgebraicGeometry.IsProjective YZ.hom := closedSubscheme_isProjective ℂ fX I.subschemeι
    letI : SmoothOfRelativeDimension n YB.hom := smoothOfRelativeDimension_blowUpπ_comp fX n r I hrn
    letI : Smooth YB.hom := SmoothOfRelativeDimension.smooth (n := n) (f := YB.hom)
    letI : AlgebraicGeometry.IsProjective YB.hom := (blowup_projectivity (X := YX) I).2
    letI : SmoothOfRelativeDimension n YX.hom := inferInstanceAs (SmoothOfRelativeDimension n fX)
    letI : SmoothOfRelativeDimension (n - r) YZ.hom :=
      inferInstanceAs (SmoothOfRelativeDimension (n - r) (I.subschemeι ≫ fX))
    letI : ConnectedSpace YX.left := inferInstanceAs (ConnectedSpace X)
    letI : ConnectedSpace YZ.left := inferInstanceAs (ConnectedSpace I.subscheme)
    letI : IsIntegral YB.left := by
      have hproper : ¬ IsIso I.subschemeι := by
        intro hi
        let := hi
        have hd := IsHomeomorph.topologicalKrullDim_eq I.subschemeι I.subschemeι.homeomorph.isHomeomorph
        have hx : topologicalKrullDim X = (n : WithBot ℕ∞) :=
          TauCeti.AlgebraicGeometry.topologicalKrullDim_eq_of_smoothOfRelativeDimension fX
        have hz : topologicalKrullDim I.subscheme = ((n - r : ℕ) : WithBot ℕ∞) :=
          TauCeti.AlgebraicGeometry.topologicalKrullDim_eq_of_smoothOfRelativeDimension
            (I.subschemeι ≫ fX)
        rw [hx, hz] at hd
        have : n - r = n := by exact_mod_cast hd
        omega
      let : Smooth fX := SmoothOfRelativeDimension.smooth n fX
      let : Smooth (I.subschemeι ≫ fX) := SmoothOfRelativeDimension.smooth (n - r) _
      change IsIntegral I.blowUp
      simpa [HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup] using
        HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.blowup_steps.blowup_integral
          X fX I hproper
    let HX := smoothProjectiveBettiHodgeStructure YX
    let HZ := smoothProjectiveBettiHodgeStructure YZ
    let HB := smoothProjectiveBettiHodgeStructure YB
    let V (Y : Over (Spec (CommRingCat.of ℂ))) :=
      ⨁ k : ℕ, (Cohomology ℚ (TopCat.of (ComplexPoint Y)) k : Type)
    let VB := V YB
    let VX := V YX
    let VZ := V YZ
    letI : FiniteDimensional ℚ VB := (componentwiseBettiHodgeFacts YB).1
    letI : FiniteDimensional ℚ VX := (componentwiseBettiHodgeFacts YX).1
    letI : FiniteDimensional ℚ VZ := (componentwiseBettiHodgeFacts YZ).1
    let dec := blowupDecompositionMap fX n r I hr hrn
    let decX := dec ∘ₗ LinearMap.inl ℚ _ _
    let decZ (l : Fin (r - 1)) := dec ∘ₗ LinearMap.inr ℚ _ _ ∘ₗ LinearMap.single ℚ _ l
    let ρB := hodgeGroupComplexPointActionHom VB HB
    let GB := Subobject.underlying.obj (Offline.hodgeGroup VB HB).1
    let GX := Subobject.underlying.obj (Offline.hodgeGroup VX HX).1
    let GZ := Subobject.underlying.obj (Offline.hodgeGroup VZ HZ).1
    let P := (Spec (CommRingCat.of ℂ)).asOver (Spec (CommRingCat.of ℚ))
    let cupDeg (T : TopCat.{0}) (p q : ℕ) :
        Cohomology ℚ T p →ₗ[ℚ] Cohomology ℚ T q →ₗ[ℚ] Cohomology ℚ T (p + q) :=
      { toFun := fun a =>
          { toFun := fun b => rationalCohomologyCupOnHC T p q a b
            map_add' := fun b₁ b₂ => (rationalCohomologyTauCetiEquiv T (p + q)).injective <| by
              simp [rationalCohomologyTauCetiEquiv_cup]
            map_smul' := fun c b => (rationalCohomologyTauCetiEquiv T (p + q)).injective <| by
              simp [rationalCohomologyTauCetiEquiv_cup] }
        map_add' := fun a₁ a₂ => LinearMap.ext fun b =>
          (rationalCohomologyTauCetiEquiv T (p + q)).injective <| by
            simp [rationalCohomologyTauCetiEquiv_cup]
        map_smul' := fun c a => LinearMap.ext fun b =>
          (rationalCohomologyTauCetiEquiv T (p + q)).injective <| by
            simp [rationalCohomologyTauCetiEquiv_cup] }
    let cup (Y : Over (Spec (CommRingCat.of ℂ))) : LinearMap.BilinMap ℚ (V Y) (V Y) :=
      let T := TopCat.of (ComplexPoint Y)
      DirectSum.toModule ℚ ℕ (V Y →ₗ[ℚ] V Y) fun p =>
        LinearMap.flip (DirectSum.toModule ℚ ℕ (Cohomology ℚ T p →ₗ[ℚ] V Y) fun q =>
          LinearMap.flip ((cupDeg T p q).compr₂
            (DirectSum.lof ℚ ℕ (fun k => Cohomology ℚ T k) (p + q))))
    let pairing (Y : Over (Spec (CommRingCat.of ℂ))) (d : ℕ)
        [SmoothOfRelativeDimension d Y.hom] [AlgebraicGeometry.IsProjective Y.hom]
        [ConnectedSpace Y.left] :
        LinearMap.BilinForm ℚ (V Y) :=
      (cup Y).compr₂ (rationalIntegration d Y)
    let preserves (Y : Over (Spec (CommRingCat.of ℂ))) (d : ℕ)
        [Smooth Y.hom] [SmoothOfRelativeDimension d Y.hom]
        [AlgebraicGeometry.IsProjective Y.hom] [ConnectedSpace Y.left]
        [FiniteDimensional ℚ (V Y)] (D : RationalHodgeStructure (V Y))
        (a : (ℂ ⊗[ℚ] V Y) ≃ₗ[ℂ] (ℂ ⊗[ℚ] V Y)) : Prop :=
      let T := TopCat.of (ComplexPoint Y)
      let Fix := Offline.hodgeGroupComplexFixedSubspace (V Y) D
      let u0 : Cohomology ℚ T 0 :=
        (((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) 0).mapIso
          (bettiHcCochainIso ℚ T).symm).toLinearEquiv.symm
          (TopCat.singularCohomologyZeroOne (k := ℚ) T))
      let unit : V Y := DirectSum.lof ℚ ℕ (fun k => Cohomology ℚ T k) 0 u0
      let cupC := LinearMap.BilinMap.baseChange ℂ (cup Y)
      let B := (pairing Y d).baseChange ℂ
      (∀ k : ℕ, let incl := DirectSum.lof ℚ ℕ (fun j => Cohomology ℚ T j) k
        (LinearMap.range (incl.baseChange ℂ)).map a.toLinearMap =
          LinearMap.range (incl.baseChange ℂ)) ∧
      (∀ x y, a (cupC x y) = cupC (a x) (a y)) ∧
      (∀ x y, B (a x) (a y) = B x y) ∧
      ((1 : ℂ) ⊗ₜ[ℚ] unit ∈ Fix ∧ a ((1 : ℂ) ⊗ₜ[ℚ] unit) = (1 : ℂ) ⊗ₜ[ℚ] unit) ∧
      ((∀ x : V Y, (1 : ℂ) ⊗ₜ[ℚ] x ∈ Fix ↔ (1 : ℂ) ⊗ₜ[ℚ] x ∈ ⨆ p : ℤ, D.piece (p, p)) ∧
        ∀ y : ℂ ⊗[ℚ] V Y, y ∈ Fix → a y = y)
    let TX : TopCat := TopCat.of (ComplexPoint YX)
    let TZ : TopCat := TopCat.of (ComplexPoint YZ)
    let iotaTop : TZ ⟶ TX := TopCat.ofHom (Point.continuousMap (Over.homMk I.subschemeι rfl))
    let pull : VX →ₗ[ℚ] VZ := DirectSum.lmap fun k => cohomologyMap ℚ k iotaTop
    let nX : ℕ := 2 * n
    let nZ : ℕ := 2 * (n - r)
    letI : ChartedSpace (Fin nX → ℝ) (ComplexPoint YX) :=
      complexChartRealCharts n (ComplexPoint YX)
    letI : ChartedSpace (Fin nZ → ℝ) (ComplexPoint YZ) :=
      complexChartRealCharts (n - r) (ComplexPoint YZ)
    let oX := complexChartTauOrientationData n (ComplexPoint YX)
    let oZ := complexChartTauOrientationData (n - r) (ComplexPoint YZ)
    let gysinDeg (k : ℕ) : Cohomology ℚ TZ k →ₗ[ℚ] Cohomology ℚ TX (k + 2 * r) :=
      complexOrientedGysinPushforwardNat ℚ nZ nX (ComplexPoint YZ) (ComplexPoint YX)
        oZ oX iotaTop k (k + 2 * r) (by dsimp [nX, nZ]; omega)
    let gys : VZ →ₗ[ℚ] VX :=
      DirectSum.toModule ℚ ℕ VX fun k =>
        (DirectSum.lof ℚ ℕ (fun j => Cohomology ℚ TX j) (k + 2 * r)).comp (gysinDeg k)
    Function.Bijective dec ∧
      (∀ (pq : ℤ × ℤ) (ξ : ℂ ⊗[ℚ] (VX × (Fin (r - 1) → VZ))),
        (LinearMap.fst ℚ VX _).baseChange ℂ ξ ∈ HX.piece pq →
        (∀ l, (LinearMap.proj l ∘ₗ LinearMap.snd ℚ VX _).baseChange ℂ ξ ∈
          (tateTwist HZ (-(l.val : ℤ) - 1)).piece pq) →
        dec.baseChange ℂ ξ ∈ HB.piece pq) ∧
      (∃ (χX : GB ⟶ GX) (χZ : GB ⟶ GZ),
        (∀ pq : ℤ × ℤ, (HX.piece pq).map (pull.baseChange ℂ) ≤ HZ.piece pq) ∧
        (∀ pq : ℤ × ℤ, (HZ.piece pq).map (gys.baseChange ℂ) ≤
          HX.piece (pq.1 + (r : ℤ), pq.2 + (r : ℤ))) ∧
        ∀ g : P ⟶ (Grp.forget _).obj GB,
          let gB := ρB g
          let gX := hodgeGroupComplexPointActionHom VX HX (g ≫ (Grp.forget _).map χX)
          let gZ := hodgeGroupComplexPointActionHom VZ HZ (g ≫ (Grp.forget _).map χZ)
          (gB.toLinearMap.comp (decX.baseChange ℂ) = (decX.baseChange ℂ).comp gX.toLinearMap) ∧
          (∀ l : Fin (r - 1), gB.toLinearMap.comp ((decZ l).baseChange ℂ) =
            ((decZ l).baseChange ℂ).comp gZ.toLinearMap) ∧
          preserves YB n HB gB ∧ preserves YX n HX gX ∧ preserves YZ (n - r) HZ gZ ∧
          ((pull.baseChange ℂ).comp gX.toLinearMap = gZ.toLinearMap.comp (pull.baseChange ℂ)) ∧
          ((gys.baseChange ℂ).comp gZ.toLinearMap = gX.toLinearMap.comp (gys.baseChange ℂ))) := by
  intro YX YZ YB HX HZ HB V VB VX VZ dec decX decZ ρB GB GX GZ P cupDeg cup pairing preserves
    TX TZ iotaTop pull nX nZ oX oZ gysinDeg gys
  have hcodim : topologicalKrullDim X = topologicalKrullDim I.subscheme + r := by
    have hx : topologicalKrullDim X = (n : WithBot ℕ∞) :=
      TauCeti.AlgebraicGeometry.topologicalKrullDim_eq_of_smoothOfRelativeDimension fX
    have hz : topologicalKrullDim I.subscheme = ((n - r : ℕ) : WithBot ℕ∞) :=
      TauCeti.AlgebraicGeometry.topologicalKrullDim_eq_of_smoothOfRelativeDimension
        (I.subschemeι ≫ fX)
    rw [hx, hz]
    exact_mod_cast (Nat.sub_add_cancel hrn).symm
  have hdec := blowupHodgeStructureIsomorphism fX n r I hr hrn hcodim
  refine ⟨hdec.1, hdec.2, ?_⟩
  -- Instances needed by Betti / prod / pi / Gysin helpers in the proof body.
  letI : SmoothOfRelativeDimension n YX.hom := inferInstanceAs (SmoothOfRelativeDimension n fX)
  letI : SmoothOfRelativeDimension (n - r) YZ.hom :=
    inferInstanceAs (SmoothOfRelativeDimension (n - r) (I.subschemeι ≫ fX))
  letI : SmoothOfRelativeDimension n YB.hom := smoothOfRelativeDimension_blowUpπ_comp fX n r I hrn
  letI : Smooth YX.hom := SmoothOfRelativeDimension.smooth (n := n) (f := fX)
  letI : Smooth YZ.hom := SmoothOfRelativeDimension.smooth (n := n - r) (f := I.subschemeι ≫ fX)
  letI : Smooth YB.hom := SmoothOfRelativeDimension.smooth (n := n) (f := YB.hom)
  letI : AlgebraicGeometry.IsProjective YX.hom := by dsimp [YX]; infer_instance
  letI : AlgebraicGeometry.IsProjective YZ.hom :=
    closedSubscheme_isProjective ℂ fX I.subschemeι
  letI : AlgebraicGeometry.IsProjective YB.hom := (blowup_projectivity (X := YX) I).2
  letI : IsIntegral YX.left := inferInstanceAs (IsIntegral X)
  letI : IsIntegral YZ.left := inferInstanceAs (IsIntegral I.subscheme)
  letI : IsIntegral YB.left := by
    have hproper : ¬ IsIso I.subschemeι := by
      intro hi
      let := hi
      have hd := IsHomeomorph.topologicalKrullDim_eq I.subschemeι I.subschemeι.homeomorph.isHomeomorph
      have hx : topologicalKrullDim X = (n : WithBot ℕ∞) :=
        TauCeti.AlgebraicGeometry.topologicalKrullDim_eq_of_smoothOfRelativeDimension fX
      have hz : topologicalKrullDim I.subscheme = ((n - r : ℕ) : WithBot ℕ∞) :=
        TauCeti.AlgebraicGeometry.topologicalKrullDim_eq_of_smoothOfRelativeDimension
          (I.subschemeι ≫ fX)
      rw [hx, hz] at hd
      have : n - r = n := by exact_mod_cast hd
      omega
    let : Smooth fX := SmoothOfRelativeDimension.smooth n fX
    let : Smooth (I.subschemeι ≫ fX) := SmoothOfRelativeDimension.smooth (n - r) _
    change IsIntegral I.blowUp
    simpa [HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup] using
      HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.blowup_steps.blowup_integral
        X fX I hproper
  letI : ConnectedSpace YX.left := inferInstanceAs (ConnectedSpace X)
  letI : ConnectedSpace YZ.left := inferInstanceAs (ConnectedSpace I.subscheme)
  have hFDX : FiniteDimensional ℚ VX := (componentwiseBettiHodgeFacts YX).1
  have hFDZ : FiniteDimensional ℚ VZ := (componentwiseBettiHodgeFacts YZ).1
  have hFDB : FiniteDimensional ℚ VB := (componentwiseBettiHodgeFacts YB).1
  letI := hFDX
  letI := hFDZ
  letI := hFDB
  -- Direct-sum Hodge structure on the blowup domain of `dec` (twist indexing as in `dec_hodge_quotient`).
  let DE := prodRationalHodgeStructure HX
    (piRationalHodgeStructure (fun l : Fin (r - 1) =>
      tateTwist HZ (-(((l : ℕ) : ℤ) + 1))))
  let decEquiv : (VX × (Fin (r - 1) → VZ)) ≃ₗ[ℚ] VB :=
    LinearEquiv.ofBijective dec hdec.1
  let inclX : VX →ₗ[ℚ] (VX × (Fin (r - 1) → VZ)) := LinearMap.inl ℚ VX _
  let projX : (VX × (Fin (r - 1) → VZ)) →ₗ[ℚ] VX := LinearMap.fst ℚ VX _
  have hXsplit : projX.comp inclX = LinearMap.id := by ext; simp [inclX, projX]
  have hXinj : Function.Injective inclX := LinearMap.inl_injective
  have hXsurj : Function.Surjective projX := LinearMap.fst_surjective
  -- Transport identities between `prodRight`/`piRight` and base-changed projections.
  have hinl_prod : ∀ η : ℂ ⊗[ℚ] VX,
      TensorProduct.prodRight ℚ ℂ ℂ VX (Fin (r - 1) → VZ)
          ((LinearMap.inl ℚ VX (Fin (r - 1) → VZ)).baseChange ℂ η) = (η, 0) := by
    intro η
    induction η using TensorProduct.inductionOn with
    | tmul c a => simp [TensorProduct.prodRight_tmul]
    | add x y hx hy => simp [map_add, hx, hy]
  -- One-way piece map from `blowupHodgeStructureIsomorphism`, upgraded to equality.
  have hdec_le : ∀ pq : ℤ × ℤ,
      (DE.piece pq).map (decEquiv.toLinearMap.baseChange ℂ) ≤ HB.piece pq := by
    intro pq ξ hξ
    obtain ⟨η, hη, rfl⟩ := hξ
    have hy' := (prodPiRationalHodgeStructure_piece_mem HX
      (fun l : Fin (r - 1) => tateTwist HZ (-(((l : ℕ) : ℤ) + 1))) pq η).1 hη
    have hfst : (LinearMap.fst ℚ VX (Fin (r - 1) → VZ)).baseChange ℂ η ∈ HX.piece pq := by
      rw [← Stacks.Cube.prodRight_fst η]
      exact hy'.1
    have hexc : ∀ l : Fin (r - 1),
        (LinearMap.proj l ∘ₗ LinearMap.snd ℚ VX (Fin (r - 1) → VZ)).baseChange ℂ η ∈
          (tateTwist HZ (-(l.val : ℤ) - 1)).piece pq := by
      intro l
      have htwist : (-(l.val : ℤ) - 1) = -(((l : ℕ) : ℤ) + 1) := by ring
      rw [htwist, LinearMap.baseChange_comp, LinearMap.comp_apply, ← Stacks.Cube.prodRight_snd η, ← blowupHodgeActionPiRightProj]
      exact hy'.2 l
    -- `decEquiv` is `ofBijective dec`, so its base-changed action is `dec.baseChange`.
    have hEq : (decEquiv : VX × (Fin (r - 1) → VZ) →ₗ[ℚ] VB) = dec :=
      LinearMap.ext fun x => by simp [decEquiv, LinearEquiv.ofBijective_apply]
    rw [show decEquiv.toLinearMap.baseChange ℂ η = dec.baseChange ℂ η by
      simp only [← hEq]]
    exact hdec.2 pq η hfst hexc
  have hpieces : ∀ pq : ℤ × ℤ,
      (DE.piece pq).map (decEquiv.toLinearMap.baseChange ℂ) = HB.piece pq :=
    rationalHodgePiece_map_eq_of_bijective DE HB decEquiv hdec_le
  have hXincl : ∀ pq : ℤ × ℤ, (HX.piece pq).map (inclX.baseChange ℂ) ≤ DE.piece pq := by
    intro pq ξ hξ
    obtain ⟨η, hη, rfl⟩ := hξ
    rw [prodPiRationalHodgeStructure_piece_mem HX
      (fun l : Fin (r - 1) => tateTwist HZ (-(((l : ℕ) : ℤ) + 1))) pq]
    rw [hinl_prod η]
    exact ⟨hη, fun l => by simp⟩
  have hXproj : ∀ pq : ℤ × ℤ, (DE.piece pq).map (projX.baseChange ℂ) ≤ HX.piece pq := by
    intro pq ξ hξ
    obtain ⟨η, hη, rfl⟩ := hξ
    rw [← Stacks.Cube.prodRight_fst η]
    exact ((prodPiRationalHodgeStructure_piece_mem HX
      (fun l : Fin (r - 1) => tateTwist HZ (-(((l : ℕ) : ℤ) + 1))) pq η).mp hη).1
  -- Restriction morphisms from `dec_hodge_quotient`.
  have hquot :=
    dec_hodge_quotient (r := r) hr HX HZ HB decEquiv hpieces inclX projX
      hXsplit hXinj hXsurj hXincl hXproj
  -- Unpack unique `χX`, `χZ` from the quotient package.
  obtain ⟨_hWeight, ⟨_hCircleCont, _hHodgeEq⟩, heGuniq, hAll, _hTwistSame⟩ := hquot
  obtain ⟨eG, heG, _⟩ := heGuniq
  have hpack := hAll eG heG
  obtain ⟨_hInv, _hFwdEq, hBwdEq, hφXuniq, hCenter, hφZuniq⟩ := hpack
  obtain ⟨χX, ⟨_hSurjX, hBlockX⟩, _⟩ := hφXuniq
  obtain ⟨χZ, ⟨_hSurjZ, hBlockZ⟩, _⟩ := hφZuniq
  have hpullmem := fun pq => blowupHodgeActionPullPiece fX n r I hr hrn pq
  have hgysmem := fun pq => blowupHodgeActionGysinPiece fX n r I hr hrn pq
  refine ⟨χX, χZ, hpullmem, hgysmem, ?pointwise⟩
  · intro g
    -- Local names matching the existential's `let` bindings.
    let gB := ρB g
    let gX := hodgeGroupComplexPointActionHom VX HX (g ≫ (Grp.forget _).map χX)
    let gZ := hodgeGroupComplexPointActionHom VZ HZ (g ≫ (Grp.forget _).map χZ)
    -- Quotient package at the complex point `g` of `GB = GT`.
    have hBlockXℂ := hBlockX ℂ g
    have hBwdℂ := hBwdEq ℂ g
    have hBlockZℂ (l : Fin (r - 1)) := hBlockZ l ℂ g
    have hcoeDec : (decEquiv : VX × (Fin (r - 1) → VZ) →ₗ[ℚ] VB) = dec :=
      LinearMap.ext fun x => by simp [decEquiv, LinearEquiv.ofBijective_apply]
    have hdecXmain : ∀ η : ℂ ⊗[ℚ] VX, decX.baseChange ℂ η =
        decEquiv.toLinearMap.baseChange ℂ (inclX.baseChange ℂ η) := by
      intro η
      show (dec ∘ₗ LinearMap.inl ℚ VX (Fin (r - 1) → VZ)).baseChange ℂ η =
        decEquiv.toLinearMap.baseChange ℂ ((LinearMap.inl ℚ VX (Fin (r - 1) → VZ)).baseChange ℂ η)
      rw [LinearMap.baseChange_comp, LinearMap.comp_apply, ← hcoeDec]
    have hdecZmain : ∀ (l : Fin (r - 1)) (η : ℂ ⊗[ℚ] VZ), (decZ l).baseChange ℂ η =
        decEquiv.toLinearMap.baseChange ℂ
          (((LinearMap.inr ℚ VX (Fin (r - 1) → VZ)).comp
            (LinearMap.single ℚ (fun _ : Fin (r - 1) => VZ) l)).baseChange ℂ η) := by
      intro l η
      show (dec ∘ₗ LinearMap.inr ℚ VX (Fin (r - 1) → VZ) ∘ₗ
          LinearMap.single ℚ (fun _ : Fin (r - 1) => VZ) l).baseChange ℂ η =
        decEquiv.toLinearMap.baseChange ℂ
          (((LinearMap.inr ℚ VX (Fin (r - 1) → VZ)).comp
            (LinearMap.single ℚ (fun _ : Fin (r - 1) => VZ) l)).baseChange ℂ η)
      rw [LinearMap.baseChange_comp, LinearMap.baseChange_comp, LinearMap.comp_apply,
        LinearMap.comp_apply, ← hcoeDec]
    have hblocks := fun g => blowupHodgeActionBlocksAux HX HZ HB r decEquiv decX decZ eG χX χZ
      hdecXmain hdecZmain (fun pT => hBwdEq ℂ pT) (fun pT => (hBlockX ℂ pT).2.1)
      (fun l pT => (hBlockZ l ℂ pT).2.1) g
    have hpullgys := fun g => blowupHodgeActionPullGysAux HX HZ HB r hr pull gys eG χX χZ
      hpullmem hgysmem hXincl hXproj hXsplit (fun pT => (hBlockX ℂ pT).2.1)
      (fun l pT => (hBlockZ l ℂ pT).2.1) g
    refine ⟨?blockX, ?blockZ, ?presB, ?presX, ?presZ, ?pullEq, ?gysEq⟩
    · exact (hblocks g).1
    · exact (hblocks g).2
    · -- `preserves YB n` via the preserves pack.
      letI : FiniteDimensional ℚ (⨁ k : ℕ, (Cohomology ℚ (TopCat.of (ComplexPoint YB)) k : Type)) :=
        (componentwiseBettiHodgeFacts YB).1
      exact blowupHodgeActionPreservesAux n YB g
    · -- `preserves YX n` via the preserves pack.
      letI : FiniteDimensional ℚ (⨁ k : ℕ, (Cohomology ℚ (TopCat.of (ComplexPoint YX)) k : Type)) :=
        (componentwiseBettiHodgeFacts YX).1
      exact blowupHodgeActionPreservesAux n YX (g ≫ (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map χX)
    · -- `preserves YZ (n - r)` via the preserves pack.
      letI : FiniteDimensional ℚ (⨁ k : ℕ, (Cohomology ℚ (TopCat.of (ComplexPoint YZ)) k : Type)) :=
        (componentwiseBettiHodgeFacts YZ).1
      exact blowupHodgeActionPreservesAux (n - r) YZ (g ≫ (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map χZ)
    · exact (hpullgys g).1
    · exact (hpullgys g).2

end

end HodgeAtoms
