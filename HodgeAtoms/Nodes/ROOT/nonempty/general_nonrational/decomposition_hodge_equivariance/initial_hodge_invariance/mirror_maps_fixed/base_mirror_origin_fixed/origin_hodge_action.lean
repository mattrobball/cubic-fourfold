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
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.initial_hodge_invariance.mirror_maps_fixed.base_mirror_origin_fixed.origin_ring_action
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.initial_hodge_invariance.mirror_maps_fixed.base_mirror_origin_fixed.origin_gysin_compare
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.initial_hodge_invariance.mirror_maps_fixed.center_hodge_ring_action

public noncomputable section

open AlgebraicGeometry CategoryTheory AlgebraicTopology.Singular
open HodgeAtoms.TwistInvariance
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj DirectSum TensorProduct
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots

namespace HodgeAtoms

set_option cleanup.letToHave false

local notation "Torus" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)

/-- The Hodge group acts on both rings by algebra automorphisms, compatibly with the ambient and
the exceptional summands and with the Gysin map. -/
theorem baseHodgeActionAlgEquiv
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (n r : ℕ) [SmoothOfRelativeDimension n X.over.hom]
    [SmoothOfRelativeDimension (n - r) (I.subschemeι ≫ X.over.hom)]
    (hr : 2 ≤ r) (hrn : r ≤ n)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z)) :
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
    let YB := Over.mk (I.blowUpπ ≫ X.over.hom)
    letI : IsProjective X.over.hom := X.projective
    letI : SmoothOfRelativeDimension n YB.hom :=
      smoothOfRelativeDimension_blowUpπ_comp X.over.hom n r I hrn
    letI : Smooth YB.hom := SmoothOfRelativeDimension.smooth (n := n) (f := YB.hom)
    letI : IsProjective YB.hom := cn.2.2.2.2.2.2.2.2.2.2.2.1
    let HB := smoothProjectiveBettiHodgeStructure YB
    let VB := ⨁ d : ℕ, (Cohomology ℚ (TopCat.of (ComplexPoint YB)) d : Type)
    letI : FiniteDimensional ℚ VB := (componentwiseBettiHodgeFacts YB).1
    let dec := blowupDecompositionMap X.over.hom n r I hr hrn
    let decX := dec ∘ₗ LinearMap.inl ℚ _ _
    let embedX (v : HX) :=
      decX.baseChange ℂ ((eulerBettiComparison X).symm
        ((complexBettiToTauCeti (TopCat.of (ComplexPoint X.over))).symm v))
    let TC := TopCat.of (ComplexPoint cn.1.over)
    let TZ := TopCat.of (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom)))
    let VC := ⨁ d : ℕ, (Cohomology ℚ TC d : Type)
    let VZ := ⨁ d : ℕ, (Cohomology ℚ TZ d : Type)
    let isoZ : TZ ⟶ TC := TopCat.ofHom (Point.continuousMap cn.2.1.inv)
    let pullZ : VC →ₗ[ℚ] VZ := DirectSum.lmap fun d => cohomologyMap ℚ d isoZ
    let decZ (l : Fin (r - 1)) :=
      dec ∘ₗ LinearMap.inr ℚ _ _ ∘ₗ LinearMap.single ℚ _ l ∘ₗ pullZ
    let embedZ (l : Fin (r - 1)) (v : HC) :=
      (decZ l).baseChange ℂ ((eulerBettiComparison cn.1).symm ((complexBettiToTauCeti TC).symm v))
    ∀ pt : ((Spec (CommRingCat.of ℂ)).asOver (Spec (CommRingCat.of ℚ)) ⟶
        ((Grp.forget₂Mon (Over (Spec (CommRingCat.of ℚ)))).obj
          (Subobject.underlying.obj (Offline.hodgeGroup VB HB).1)).X),
      ∃ (σX : HX ≃ₐ[ℂ] HX) (σZ : HC ≃ₐ[ℂ] HC),
        (∀ v : HX, hodgeGroupComplexPointActionHom VB HB pt (embedX v) = embedX (σX v)) ∧
        (∀ v : HC, σX (gysOrd v) = gysOrd (σZ v)) ∧
        (∀ i : Fin r,
          σZ (algebraicBundleChernClass cn.1.over r cn.2.2.2.2.2.2.1 ℂ
              (i.succ.cast (congrArg (· + 1) (Module.finrank_fin_fun ℂ).symm))) =
            algebraicBundleChernClass cn.1.over r cn.2.2.2.2.2.2.1 ℂ
              (i.succ.cast (congrArg (· + 1) (Module.finrank_fin_fun ℂ).symm))) ∧
        ∀ (l : Fin (r - 1)) (v : HC),
          hodgeGroupComplexPointActionHom VB HB pt (embedZ l v) = embedZ l (σZ v) := by
  intro cn iotaTop
  let : SmoothOfRelativeDimension (n - r) cn.1.over.hom := by
    change SmoothOfRelativeDimension (n - r) (I.subschemeι ≫ X.over.hom)
    infer_instance
  let := complexChartRealCharts n (ComplexPoint X.over)
  let := complexChartRealCharts (n - r) (ComplexPoint cn.1.over)
  intro oX oZ HX HC gysOrd YB
  let : IsProjective X.over.hom := X.projective
  let : SmoothOfRelativeDimension n YB.hom :=
    smoothOfRelativeDimension_blowUpπ_comp X.over.hom n r I hrn
  let : Smooth YB.hom := SmoothOfRelativeDimension.smooth (n := n) (f := YB.hom)
  let : IsProjective YB.hom := cn.2.2.2.2.2.2.2.2.2.2.2.1
  intro HB VB
  let : FiniteDimensional ℚ VB := (componentwiseBettiHodgeFacts YB).1
  intro dec decX embedX _ _ _ _ _ _ _ embedZ pt
  obtain ⟨σC, hCemb, hCch⟩ := centerHodgeActionAlgEquiv X I n r hr hrn codimension pt
  have hact := blowupHodgeAction X.over.hom n r I hr hrn
  obtain ⟨hbij, -, χX, χZ, -, -, hpt⟩ := hact
  obtain ⟨hDecX, hDecZ, -, hPresX, hPresZ, -, hGys⟩ := hpt pt
  let YZ := Over.mk (I.subschemeι ≫ X.over.hom)
  let : IsProjective YZ.hom := closedSubscheme_isProjective ℂ X.over.hom I.subschemeι
  let : Smooth YZ.hom :=
    SmoothOfRelativeDimension.smooth (n := n - r) (f := I.subschemeι ≫ X.over.hom)
  let TX := TopCat.of (ComplexPoint X.over)
  let TC := TopCat.of (ComplexPoint cn.1.over)
  let VX := ⨁ d : ℕ, (Cohomology ℚ TX d : Type)
  let VC := ⨁ d : ℕ, (Cohomology ℚ TC d : Type)
  let compareX : (ℂ ⊗[ℚ] VX) ≃ₗ[ℂ] HX := (eulerBettiComparison X).trans (complexBettiToTauCeti TX)
  let compareZ : (ℂ ⊗[ℚ] VC) ≃ₗ[ℂ] HC := (eulerBettiComparison cn.1).trans (complexBettiToTauCeti TC)
  let : FiniteDimensional ℚ VX := (componentwiseBettiHodgeFacts X.over).1
  let VZ := ⨁ d : ℕ, (Cohomology ℚ (TopCat.of (ComplexPoint YZ)) d : Type)
  let : FiniteDimensional ℚ VZ := (componentwiseBettiHodgeFacts YZ).1
  let gX : (ℂ ⊗[ℚ] VX) ≃ₗ[ℂ] (ℂ ⊗[ℚ] VX) :=
    hodgeGroupComplexPointActionHom VX (smoothProjectiveBettiHodgeStructure X.over)
      (pt ≫ (Grp.forget _).map χX)
  let gZ0 : (ℂ ⊗[ℚ] VZ) ≃ₗ[ℂ] (ℂ ⊗[ℚ] VZ) :=
    hodgeGroupComplexPointActionHom VZ (smoothProjectiveBettiHodgeStructure YZ)
      (pt ≫ (Grp.forget _).map χZ)
  let gZ : (ℂ ⊗[ℚ] VC) ≃ₗ[ℂ] (ℂ ⊗[ℚ] VC) := gZ0
  obtain ⟨σX, hσX0⟩ := baseCohomologyActionAlgEquiv X gX hPresX.2.1 hPresX.2.2.2.1.2
  obtain ⟨σZ, hσZ0⟩ := baseCohomologyActionAlgEquiv cn.1 gZ hPresZ.2.1 hPresZ.2.2.2.1.2
  have hσX : ∀ v, σX (compareX v) = compareX (gX v) := hσX0
  have hσZ : ∀ v, σZ (compareZ v) = compareZ (gZ v) := hσZ0
  refine ⟨σX, σZ, ?_, ?_, ?_⟩
  · intro v
    have h2 : compareX.symm (σX v) = gX (compareX.symm v) := by
      rw [LinearEquiv.symm_apply_eq, ← hσX, LinearEquiv.apply_symm_apply]
    exact (LinearMap.congr_fun hDecX (compareX.symm v)).trans
      (congrArg (decX.baseChange ℂ) h2.symm)
  · intro v
    let inc : TC ⟶ TX := TopCat.ofHom (Point.continuousMap (Over.homMk I.subschemeι rfl : YZ ⟶ X.over))
    have hi : iotaTop = inc := by
      change TopCat.ofHom (Point.continuousMap (𝟙 YZ ≫ (Over.homMk I.subschemeι rfl : YZ ⟶ X.over))) = _
      rw [Category.id_comp]
      rfl
    let gysQ (j : TC ⟶ TX) : VC →ₗ[ℚ] VX :=
      DirectSum.toModule ℚ ℕ VX fun k =>
        (DirectSum.lof ℚ ℕ (fun j => Cohomology ℚ TX j) (k + 2 * r)).comp
          (complexOrientedGysinPushforwardNat ℚ (2 * (n - r)) (2 * n)
            (ComplexPoint cn.1.over) (ComplexPoint X.over) oZ oX j k (k + 2 * r) (by omega))
    have hcomm : ∀ w, (gysQ iotaTop).baseChange ℂ (gZ w) = gX ((gysQ iotaTop).baseChange ℂ w) := by
      rw [hi]
      exact fun w => LinearMap.congr_fun hGys w
    have hcmp : ∀ w, compareX ((gysQ iotaTop).baseChange ℂ w) = gysOrd (compareZ w) :=
      baseHodgeGysin_compare X I n r hr hrn codimension
    obtain ⟨w, rfl⟩ := compareZ.surjective v
    rw [← hcmp, hσX, ← hcomm, hcmp, hσZ]
  · let isoZ : TopCat.of (ComplexPoint YZ) ⟶ TC := TopCat.ofHom (Point.continuousMap cn.2.1.inv)
    let pullZ : VC →ₗ[ℚ] VC := DirectSum.lmap fun d => cohomologyMap ℚ d isoZ
    have hisoZ : isoZ = 𝟙 TC := (masterCenterNormalData_inducedTopCat_id X I r hr codimension).1
    have hpullZ : ∀ v : VC, pullZ v = v := by
      intro v
      refine DirectSum.induction_on v ?_ ?_ ?_
      · simp only [map_zero]
      · intro d x
        change DirectSum.lmap (fun k => cohomologyMap ℚ k isoZ)
          (DirectSum.lof ℚ ℕ (fun k => Cohomology ℚ TC k) d x) =
          DirectSum.lof ℚ ℕ (fun k => Cohomology ℚ TC k) d x
        rw [DirectSum.lmap_lof, hisoZ]
        exact congrArg (DirectSum.lof ℚ ℕ (fun k => Cohomology ℚ TC k) d)
          (LinearMap.congr_fun (AlgebraicTopology.Singular.cohomologyMap_id ℚ TC d) x)
      · intro v₁ v₂ h₁ h₂
        simp only [map_add, h₁, h₂]
    let l0 : Fin (r - 1) := ⟨0, by omega⟩
    let D1 : VZ →ₗ[ℚ] VB := dec ∘ₗ LinearMap.inr ℚ _ _ ∘ₗ
      LinearMap.single ℚ (fun _ : Fin (r - 1) => VZ) l0
    let D0 : VC →ₗ[ℚ] VB := D1
    have hD0 : Function.Injective D0 := by
      intro x y hxy
      exact Pi.single_injective l0
        (LinearMap.inr_injective (hbij.1 hxy))
    have hD0C : Function.Injective (D0.baseChange ℂ) :=
      Module.Flat.lTensor_preserves_injective_linearMap (M := ℂ) D0 hD0
    have hpre : D0 ∘ₗ pullZ = D0 := LinearMap.ext fun v => congrArg D0 (hpullZ v)
    have hσ : ∀ v, σC v = σZ v := by
      intro v
      have h1 : hodgeGroupComplexPointActionHom VB HB pt
          ((D0 ∘ₗ pullZ).baseChange ℂ (compareZ.symm v)) =
          (D0 ∘ₗ pullZ).baseChange ℂ (compareZ.symm (σC v)) := hCemb l0 v
      rw [hpre] at h1
      have h3 := hD0C ((LinearMap.congr_fun (hDecZ l0) (compareZ.symm v)).symm.trans h1)
      have h4 : gZ (compareZ.symm v) = compareZ.symm (σC v) := h3
      calc σC v = compareZ (gZ (compareZ.symm v)) := by rw [h4, LinearEquiv.apply_symm_apply]
        _ = σZ v := by rw [← hσZ, LinearEquiv.apply_symm_apply]
    refine ⟨fun i => ?_, fun l v => ?_⟩
    · rw [← hσ]
      exact hCch i
    · rw [← hσ]
      exact hCemb l v

end HodgeAtoms
