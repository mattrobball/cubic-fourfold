module
public meta import HodgeAtoms.Blueprint.Attr
public import SymplecticGeometry.AlgebraicTopology.Cohomology.IntegralKronecker
public import HodgeAtoms.Nodes.def.thom_class
public import HodgeAtoms.Nodes.def.concept.smooth_exponential_sequence_and_transition_class
public import HodgeAtoms.Nodes.def.concept.smooth_tautological_line_bundle_cpn
public import TauCeti.AlgebraicTopology.Cohomology.Kronecker
public import TauCeti.Topology.VectorBundle.EulerClass
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.integral_homology_and_kronecker_pairing_public.homologyComparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.integral_complex_fundamental_class_public.chartLocalClass
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.sheaf_singular_comparison.comparison_public.singularToConstantSheafCohomology_bijective
import HodgeAtoms.Nodes.«def».thom_class.tau_ceti_bridge
import HodgeAtoms.Nodes.«def».thom_class.exists_isOrientedThomClass_euler_eq
import HodgeAtoms.Nodes.«def».thom_class.oriented_local_generator
import HodgeAtoms.Nodes.«def».thom_class.oriented_local_generator.api
import HodgeAtoms.Nodes.«def».thom_class.oriented_local_generator_public.orientedLocalGenerator.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.normalized_curve_degree.effective_divisor_chern_degree.pairing.c1_neg_euler_oriented_real
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.normalized_curve_degree.effective_divisor_chern_degree.pairing.standard_complex_orientation_sign
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.resolution_independence.proper_birational_fundamental_class.proper_degree_integral_projection
import HodgeAtoms.Nodes.«def».relative_homology_tau_ceti_comparison.integral_ulift_naturality
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.integral_complex_fundamental_class_public.chartLocalClass.api
import TauCeti.Topology.VectorBundle.Orientation.Complex.FiberwiseEquiv
import TauCeti.Topology.VectorBundle.Orientation.EulerClass
import TauCeti.Topology.VectorBundle.Orientation.ThomClass
import TauCeti.AlgebraicTopology.Cohomology.FundamentalClass
import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Chart
import TauCeti.AlgebraicTopology.Singular.LocalHomology.Basic
import TauCeti.AlgebraicTopology.Singular.LocalHomology.FundamentalClass
import SymplecticGeometry.Topology.VectorBundle.Orientation.Complex.Tensor
import SymplecticGeometry.Geometry.Manifold.Projectivization.HyperplaneClass
import SymplecticGeometry.Geometry.Manifold.Projectivization.Tautological
import SymplecticGeometry.Geometry.Manifold.Complex.HomologicalOrientation
import SymplecticGeometry.AlgebraicTopology.Cohomology.FundamentalClass
import SymplecticGeometry.AlgebraicTopology.Cohomology.IntegralCohomologyULift
import SymplecticGeometry.Geometry.Manifold.Complex.Orientation
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.Orientation.Smooth
import Mathlib.Topology.VectorBundle.Hom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.normalized_curve_degree.effective_divisor_chern_degree.pairing.standard_complex_orientation_sign.api
import TauCeti.Geometry.Manifold.ModelTransport.Diffeomorph
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.resolution_independence.proper_birational_fundamental_class.proper_degree_formula.relative_local_degree_sign_sum.local_diffeo_local_degree.positive_local_generator.real_integral_local_degree_sign.neighborhood_excision_bijective
import TauCeti.Geometry.Manifold.Complex.FundamentalClass
import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Smooth
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.hypersurface_gysin_class.zero_locus_class.exponential_sequence_c1_singular_comparison.smooth_exponential_boundary_is_euler_class.hyperplane_line_positive_normalization.smooth_holomorphic_boundary_of_gauge
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.hypersurface_gysin_class.zero_locus_class.exponential_sequence_c1_singular_comparison.smooth_exponential_boundary_is_euler_class.hyperplane_line_positive_normalization.projective_line_twist_exponential_degree
import HodgeAtoms.Nodes.«def».concept.smooth_tautological_line_bundle_cpn.api
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.sheaf_singular_comparison.integral_first_chern_class.api
public section
open Bundle CategoryTheory TauCeti Module AlgebraicTopology AlgebraicTopology.Singular
open HodgeAtoms.SheafSingular
open scoped Manifold ContDiff Topology
noncomputable section

attribute [-instance] AlgebraicGeometry.ComplexProjectiveSpace.instTopologicalSpace
attribute [-instance] AlgebraicGeometry.ComplexProjectiveSpace.instCompactSpace
attribute [local instance 10000] NormedSpace.complexToReal

section HyperplaneLinePositiveNormalizationChildren

variable (instCS : ChartedSpace (Fin 2 → ℝ) (Projectivization ℂ (Fin 2 → ℂ)))
    (E : Projectivization ℂ (Fin 2 → ℂ) → Type)
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
    [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace ℂ E)]
    [∀ x, FiniteDimensional ℝ (E x)]
    [FiberBundle ℂ E] [VectorBundle ℂ ℂ E] [VectorBundle ℝ ℂ E]
    (hline : ∀ x, Module.finrank ℂ (E x) = 1)


/-- An orientation of `E` whose fibres read by every complex frame as the standard
complex orientation is the reindexed canonical complex orientation. -/
private theorem hyperplaneLinePositive_orientation_eq_complex :
    ∀ (o : HodgeAtoms.OrientedRealVectorBundle (Projectivization ℂ (Fin 2 → ℂ)) ℂ E
        (Fin (finrank ℝ ℂ)))
      (_ho : ∀ (p : Projectivization ℂ (Fin 2 → ℂ)) (e : E p ≃ₗ[ℂ] ℂ),
        Orientation.map (Fin (finrank ℝ ℂ)) (e.restrictScalars ℝ)
          (o.toVectorBundleOrientation p) =
            Complex.basisOneI.orientation.reindex ℝ ℂ
              (finCongr Complex.finrank_real_complex.symm)),
      o.toVectorBundleOrientation =
        ((TauCeti.VectorBundleOrientation.complex ℂ E).reindex
          (finCongr (by simp : 2 * Module.finrank ℂ ℂ = 1 + 1))).reindex
          (finCongr Complex.finrank_real_complex.symm) := by
  intro o ho
  obtain ⟨_, oc, hoc, hocframe⟩ := HodgeAtoms.complexLineBundleOrientedRealBridge E
  rw [← hoc]
  ext p
  let e : E p ≃ₗ[ℂ] ℂ :=
    (trivializationAt ℂ E p).linearEquivAt ℂ p (FiberBundle.mem_baseSet_trivializationAt' p)
  have h1 := ho p e
  have h2 := hocframe p e
  have hsymm : e.symm.restrictScalars ℝ = (e.restrictScalars ℝ).symm := by
    ext v
    rfl
  calc o.toVectorBundleOrientation p
      = Orientation.map (Fin (finrank ℝ ℂ)) (e.symm.restrictScalars ℝ)
          (Orientation.map (Fin (finrank ℝ ℂ)) (e.restrictScalars ℝ)
            (o.toVectorBundleOrientation p)) := by
        rw [hsymm]
        simpa using (Orientation.map_map_symm (e.restrictScalars ℝ).symm
          (o.toVectorBundleOrientation p)).symm
    _ = Orientation.map (Fin (finrank ℝ ℂ)) (e.symm.restrictScalars ℝ)
          (Orientation.map (Fin (finrank ℝ ℂ)) (e.restrictScalars ℝ)
            (oc.toVectorBundleOrientation p)) := by rw [h1, h2]
    _ = oc.toVectorBundleOrientation p := by
        rw [hsymm]
        simpa using Orientation.map_map_symm (e.restrictScalars ℝ).symm
          (oc.toVectorBundleOrientation p)

/-- The fibrewise identification of the dual tautological line with `𝒪(1)`: a functional
on the line `p` goes to its value on the representative normalised in the preferred
chart, and a scalar goes to the functional reading the preferred coordinate. -/
private def hyperplaneLinePositiveDualEquiv (p : Projectivization ℂ (Fin 2 → ℂ)) :
    (↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin 2 → ℂ)) ℂ p) ≃L[ℂ] ℂ where
  toFun ψ := ψ ⟨Projectivization.normalizedRep
    (LinearMap.proj ((Projectivization.twistCore (𝕜 := ℂ) (n := 1) (-1)).indexAt p)) p,
    Projectivization.normalizedRep_mem_submodule _ _⟩
  invFun a := a • ((ContinuousLinearMap.proj
    ((Projectivization.twistCore (𝕜 := ℂ) (n := 1) (-1)).indexAt p)).comp
    p.submodule.subtypeL)
  map_add' _ _ := by rfl
  map_smul' _ _ := by rfl
  left_inv ψ := by
    ext w
    have hx : p ∈ Projectivization.linearProjectionDomain
        (LinearMap.proj ((Projectivization.twistCore (𝕜 := ℂ) (n := 1) (-1)).indexAt p)) :=
      (Projectivization.affineOpen_eq_linearProjectionDomain _).subset
        (Projectivization.mem_affineOpen_twistCore_indexAt (-1) p)
    have hw : w =
        ((LinearMap.proj ((Projectivization.twistCore (𝕜 := ℂ) (n := 1) (-1)).indexAt p)) w.1) •
          ⟨Projectivization.normalizedRep
            (LinearMap.proj ((Projectivization.twistCore (𝕜 := ℂ) (n := 1) (-1)).indexAt p)) p,
            Projectivization.normalizedRep_mem_submodule _ _⟩ :=
      Subtype.ext (Projectivization.apply_smul_normalizedRep hx w.2).symm
    simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
      Submodule.subtypeL_apply, ContinuousLinearMap.coe_coe, LinearMap.proj_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul]
    conv_rhs => rw [hw]
    rw [map_smul, smul_eq_mul]
    simp only [ContinuousLinearMap.proj_apply, LinearMap.proj_apply, mul_comm]
  right_inv a := by
    have hx : p ∈ Projectivization.linearProjectionDomain
        (LinearMap.proj ((Projectivization.twistCore (𝕜 := ℂ) (n := 1) (-1)).indexAt p)) :=
      (Projectivization.affineOpen_eq_linearProjectionDomain _).subset
        (Projectivization.mem_affineOpen_twistCore_indexAt (-1) p)
    have h1 : Projectivization.normalizedRep
        (LinearMap.proj ((Projectivization.twistCore (𝕜 := ℂ) (n := 1) (-1)).indexAt p)) p
        ((Projectivization.twistCore (𝕜 := ℂ) (n := 1) (-1)).indexAt p) = 1 :=
      Projectivization.apply_normalizedRep hx
    simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
      Submodule.subtypeL_apply, ContinuousLinearMap.coe_coe, LinearMap.proj_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul]
    rw [h1, mul_one]
  continuous_toFun := by
    exact (ContinuousLinearMap.apply ℂ ℂ _).continuous
  continuous_invFun := by
    exact continuous_id.smul continuous_const

/-- The identification of the dual tautological line with `𝒪(1)` is continuous on
total spaces. -/
private theorem hyperplaneLinePositiveDualEquiv_continuous :
    letI := (HodgeAtoms.TautologicalLineBundleCPn.smoothTautologicalLineBundleCPn 1
      le_rfl).2.totalSpaceTopology
    Continuous fun z : TotalSpace (ℂ →L[ℂ] ℂ)
        (fun p : Projectivization ℂ (Fin 2 → ℂ) =>
          ↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin 2 → ℂ)) ℂ p) =>
      (⟨z.proj, hyperplaneLinePositiveDualEquiv z.proj z.snd⟩ :
        TotalSpace ℂ (Projectivization.twistCore (𝕜 := ℂ) (n := 1) 1).Fiber) := by
  apply (HodgeAtoms.TautologicalLineBundleCPn.smoothTautologicalLineBundleCPn_snd_continuous_from_iff
    1 le_rfl _).mpr
  let V := (HodgeAtoms.TautologicalLineBundleCPn.smoothTautologicalLineBundleCPn 1 le_rfl).1
  letI := V.1.totalSpaceTopology
  letI := V.1.toFiberBundle
  letI := V.1.toVectorBundle
  let D := fun p : Projectivization ℂ (Fin 2 → ℂ) =>
    ↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin 2 → ℂ)) ℂ p
  let b := (TotalSpace.proj : TotalSpace (ℂ →L[ℂ] ℂ) D → Projectivization ℂ (Fin 2 → ℂ))
  have hb : Continuous b := FiberBundle.continuous_proj _ _
  refine continuous_iff_continuousAt.mpr fun z₀ => ?_
  rw [FiberBundle.continuousAt_totalSpace]
  refine ⟨hb.continuousAt, ?_⟩
  let i := (Projectivization.twistCore (𝕜 := ℂ) (n := 1) 1).indexAt (b z₀)
  let v (p : Projectivization ℂ (Fin 2 → ℂ)) : ↥p.submodule :=
    ⟨Projectivization.normalizedRep (LinearMap.proj i) p,
      Projectivization.normalizedRep_mem_submodule _ _⟩
  have hmem : b z₀ ∈ Projectivization.affineOpen i :=
    Projectivization.mem_affineOpen_twistCore_indexAt 1 _
  have hv : ContinuousOn (fun p => (⟨p, v p⟩ :
      TotalSpace ℂ (fun q : Projectivization ℂ (Fin 2 → ℂ) => ↥q.submodule)))
      (Projectivization.affineOpen i) := by
    rw [continuousOn_iff_continuous_domRestrict]
    apply V.2.2.2.2.2.continuous_iff.mpr
    have hr : ContinuousOn (Projectivization.normalizedRep
        (LinearMap.proj i : (Fin 2 → ℂ) →ₗ[ℂ] ℂ)) (Projectivization.affineOpen i) := by
      rw [Projectivization.affineOpen_eq_linearProjectionDomain]
      exact Projectivization.continuousOn_normalizedRep (continuous_apply i)
    exact (Bundle.Trivial.homeomorphProd (Projectivization ℂ (Fin 2 → ℂ))
      (Fin 2 → ℂ)).symm.continuous.comp (continuous_subtypeVal.prodMk hr.domRestrict)
  have hz := (hv.continuousAt ((Projectivization.isOpen_affineOpen i).mem_nhds hmem)).comp
    (x := z₀) hb.continuousAt
  have heval := ContinuousAt.clm_bundle_apply (𝕜 := ℂ) (b := b)
    (E₁ := fun q : Projectivization ℂ (Fin 2 → ℂ) => ↥q.submodule)
    (E₂ := Bundle.Trivial (Projectivization ℂ (Fin 2 → ℂ)) ℂ)
    (F₁ := ℂ) (F₂ := ℂ) (ϕ := fun z => z.snd) (v := fun z => v (b z))
    continuousAt_id hz
  rw [FiberBundle.continuousAt_totalSpace] at heval
  have he : ContinuousAt (fun z => (z.snd (v (b z)) : ℂ)) z₀ := heval.2
  refine he.congr (.of_forall fun z => ?_)
  let j := (Projectivization.twistCore (𝕜 := ℂ) (n := 1) (-1)).indexAt (b z)
  have hj : (b z).rep j ≠ 0 := Projectivization.rep_indexAt_twistCore_ne_zero (-1) _
  have heq : v (b z) = (Projectivization.twistTransition 1 j i (b z)) •
      (⟨Projectivization.normalizedRep (LinearMap.proj j) (b z),
        Projectivization.normalizedRep_mem_submodule _ _⟩ : ↥(b z).submodule) := by
    apply Subtype.ext
    simp only [v, Submodule.coe_smul_of_tower, Projectivization.normalizedRep_def,
      LinearMap.proj_apply, Projectivization.twistTransition_def, zpow_one, smul_smul]
    rw [div_mul_eq_mul_div, mul_inv_cancel₀ hj, one_div]
  change (z.snd (v (b z)) : ℂ) =
    ((trivializationAt ℂ (Projectivization.twistCore (𝕜 := ℂ) (n := 1) 1).Fiber (b z₀))
      ⟨b z, hyperplaneLinePositiveDualEquiv (b z) z.snd⟩).2
  have hj' : (Projectivization.twistCore (𝕜 := ℂ) (n := 1) 1).indexAt (b z) = j := by
    simp only [j, Projectivization.twistCore_indexAt]
  rw [heq, map_smul, Projectivization.twistCore_trivializationAt_apply_snd, hj']
  rfl

attribute [-instance] CategoryTheory.Linear.preadditiveIntLinear in
/-- The fundamental class of the complex-manifold orientation of
`ℙ ℂ (Fin 2 → ℂ)`, transported to integral homology, restricts in every
holomorphic chart to the negative of the positive chart local class. -/
private theorem hyperplaneLinePositive_fundamental_projection :
    ∀ (x : Projectivization ℂ (Fin 2 → ℂ))
      (ψ : OpenPartialHomeomorph (Projectivization ℂ (Fin 2 → ℂ)) (Fin 1 → ℂ)),
      ψ ∈ IsManifold.maximalAtlas 𝓘(ℂ, Fin 1 → ℂ) ω
          (Projectivization ℂ (Fin 2 → ℂ)) → ∀ hx : x ∈ ψ.source,
        (relativeHomologyProjection ℤ (pointComplementPair x) 2).hom
            ((TauCeti.uliftIntHomologyIso (TopCat.of (Projectivization ℂ (Fin 2 → ℂ))) 2).hom
              ((SymplecticGeometry.complexManifoldHomologicalOrientation (Fin 1 → ℂ)
                (Projectivization ℂ (Fin 2 → ℂ)) (Module.finrank_fin_fun ℂ)).fundamentalClass
                (SymplecticGeometry.finrank_real_of_finrank_complex_eq_add_one
                  (Module.finrank_fin_fun ℂ)))) =
          -HodgeAtoms.chartLocalClass 1 ψ x hx := by
  intro x ψ hψ hx
  let e1 : (Fin 1 → ℂ) ≃L[ℂ] ℂ := ContinuousLinearEquiv.funUnique (Fin 1) ℂ ℂ
  let e1R : (Fin 1 → ℂ) ≃L[ℝ] ℂ :=
    { toLinearEquiv := e1.toLinearEquiv.restrictScalars ℝ
      continuous_toFun := e1.continuous_toFun
      continuous_invFun := e1.continuous_invFun }
  letI : ChartedSpace ℂ (Projectivization ℂ (Fin 2 → ℂ)) :=
    e1.toHomeomorph.chartedSpaceComp _
  let Φ : (Fin 1 → ℂ) ≃ₘ[ℂ] ℂ := e1.toDiffeomorph
  have : IsManifold 𝓘(ℂ, ℂ) ∞ (Projectivization ℂ (Fin 2 → ℂ)) :=
    Φ.isManifold_chartedSpaceComp _
  have : IsManifold 𝓘(ℂ, ℂ) 1 (Projectivization ℂ (Fin 2 → ℂ)) :=
    (Φ.isManifold_chartedSpaceComp _).of_le (by simp)
  set oM := SymplecticGeometry.complexManifoldHomologicalOrientation (Fin 1 → ℂ)
    (Projectivization ℂ (Fin 2 → ℂ)) (Module.finrank_fin_fun ℂ) with hoMdef
  have hproj : ∀ γ : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (Projectivization ℂ (Fin 2 → ℂ))),
      (relativeHomologyProjection ℤ (pointComplementPair x) 2).hom
          ((TauCeti.uliftIntHomologyIso (TopCat.of (Projectivization ℂ (Fin 2 → ℂ))) 2).hom γ) =
        (HodgeAtoms.relativeHomologyULiftIntegralIso (pointComplementPair x) 2).hom
          (((pointComplementPair x).singularHomologyπ (ModuleCat.of ℤ (ULift.{0} ℤ)) 2).hom γ) :=
    fun γ => ConcreteCategory.congr_hom
      (proper_degree_integral_projection (pointComplementPair x) 2) γ
  have hpx := hproj (oM.fundamentalClass
    (SymplecticGeometry.finrank_real_of_finrank_complex_eq_add_one (Module.finrank_fin_fun ℂ)))
  have hπfund : ((pointComplementPair x).singularHomologyπ (ModuleCat.of ℤ (ULift.{0} ℤ)) 2).hom
        (oM.fundamentalClass
          (SymplecticGeometry.finrank_real_of_finrank_complex_eq_add_one (Module.finrank_fin_fun ℂ))) =
      (oM x).val :=
    by
      rw [← TauCeti.singularHomologyToLocalHomology_eq_singularHomologyπ,
        TauCeti.HomologicalOrientation.singularHomologyToLocalHomology_fundamentalClass]
  have hgoal0 : (relativeHomologyProjection ℤ (pointComplementPair x) 2).hom
        ((TauCeti.uliftIntHomologyIso (TopCat.of (Projectivization ℂ (Fin 2 → ℂ))) 2).hom
          (oM.fundamentalClass
            (SymplecticGeometry.finrank_real_of_finrank_complex_eq_add_one (Module.finrank_fin_fun ℂ)))) =
      (HodgeAtoms.relativeHomologyULiftIntegralIso (pointComplementPair x) 2).hom (oM x).val := by
    rw [hpx, hπfund]
  let ψC : OpenPartialHomeomorph (Projectivization ℂ (Fin 2 → ℂ)) ℂ :=
    ψ.trans e1.toHomeomorph.toOpenPartialHomeomorph
  have hxC : x ∈ ψC.source := by simpa [ψC] using hx
  have hψC_mem : ψC ∈ IsManifold.maximalAtlas 𝓘(ℂ, ℂ) 1
      (Projectivization ℂ (Fin 2 → ℂ)) := by
    have hψ_inf : ψ ∈ IsManifold.maximalAtlas 𝓘(ℂ, Fin 1 → ℂ) ∞
        (Projectivization ℂ (Fin 2 → ℂ)) :=
      IsManifold.maximalAtlas_subset_of_le le_top hψ
    have hmem_inf : ψC ∈ IsManifold.maximalAtlas 𝓘(ℂ, ℂ) ∞
        (Projectivization ℂ (Fin 2 → ℂ)) := by
      intro c hc
      rw [e1.toHomeomorph.atlas_chartedSpaceComp] at hc
      rcases hc with ⟨φ₀, hφ₀, rfl⟩
      obtain ⟨h1, h2⟩ := hψ_inf φ₀ hφ₀
      constructor
      · have h := Φ.symm_trans_trans_mem_contDiffGroupoid h1
        rwa [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
          OpenPartialHomeomorph.trans_assoc, ← OpenPartialHomeomorph.trans_assoc ψ.symm]
      · have h := Φ.symm_trans_trans_mem_contDiffGroupoid h2
        rwa [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
          OpenPartialHomeomorph.trans_assoc, ← OpenPartialHomeomorph.trans_assoc φ₀.symm]
    exact IsManifold.maximalAtlas_subset_of_le (by simp) hmem_inf
  have hoMx : oM x = ψC.localOrientationOfOrientedChart hxC Complex.orientation
      Complex.finrank_real_complex := by
    have hoeq : oM x =
        TauCeti.complexHomologicalOrientation (Projectivization ℂ (Fin 2 → ℂ)) x := by
      have hM : oM x = (chartAt ℂ x).localOrientationOfOrientedChart (mem_chart_source ℂ x)
          Complex.orientation Complex.finrank_real_complex := by
        have hstep := TauCeti.localOrientationOfManifoldOrientation_eq_localOrientationOfOrientedChart_transHomeomorph
          (SymplecticGeometry.complexManifoldOrientationOfFinrank (Fin 1 → ℂ)
            (Projectivization ℂ (Fin 2 → ℂ)) (Module.finrank_fin_fun ℂ))
          (SymplecticGeometry.finrank_real_of_finrank_complex_eq_add_one
            (Module.finrank_fin_fun ℂ))
          x rfl e1R Complex.finrank_real_complex
        have hL : e1R.toHomeomorph = e1.toHomeomorph := by
          ext y
          rfl
        have hI : (𝓘(ℝ, Fin 1 → ℂ)).toHomeomorph = Homeomorph.refl (Fin 1 → ℂ) := rfl
        have hchart : (chartAt (Fin 1 → ℂ) x).transHomeomorph
            ((𝓘(ℝ, Fin 1 → ℂ)).toHomeomorph.trans e1R.toHomeomorph) =
            chartAt ℂ x := by
          rw [Homeomorph.chartAt_chartedSpaceComp, hL, hI,
            ← OpenPartialHomeomorph.transHomeomorph_transHomeomorph]
          have hrefl : (chartAt (Fin 1 → ℂ) x).transHomeomorph (Homeomorph.refl (Fin 1 → ℂ)) =
              chartAt (Fin 1 → ℂ) x := by
            rw [OpenPartialHomeomorph.transHomeomorph_eq_trans]
            exact (chartAt (Fin 1 → ℂ) x).trans_refl
          rw [hrefl]
          exact OpenPartialHomeomorph.transHomeomorph_eq_trans _ _
        have horient : Orientation.map (Fin (2 * 0 + 1 + 1)) e1R.toLinearEquiv
            ((SymplecticGeometry.complexManifoldOrientationOfFinrank (Fin 1 → ℂ)
              (Projectivization ℂ (Fin 2 → ℂ)) (Module.finrank_fin_fun ℂ)).orientationAt x) =
            Complex.orientation := by
          have he : e1R = e1.restrictScalars' ℝ := by
            ext v
            rw [ContinuousLinearEquiv.coe_restrictScalars']
            rfl
          rw [he]
          exact (SymplecticGeometry.map_orientationAt_complexManifoldOrientationOfFinrank
            (Module.finrank_fin_fun ℂ) (finrank_self ℂ) e1 x).trans
              TauCeti.reindex_complexOrientation_complex
        rw [hoMdef, SymplecticGeometry.complexManifoldHomologicalOrientation_def,
          TauCeti.Manifold.Orientation.toHomologicalOrientation_apply, hstep]
        have hcongr : ∀ {φ₁ φ₂ : OpenPartialHomeomorph (Projectivization ℂ (Fin 2 → ℂ)) ℂ}
            (hφ : φ₁ = φ₂) {y : Projectivization ℂ (Fin 2 → ℂ)}
            (hy₁ : y ∈ φ₁.source) (hy₂ : y ∈ φ₂.source)
            {ω₁ ω₂ : Orientation ℝ ℂ (Fin (1 + 1))} (hω : ω₁ = ω₂)
            (hF : finrank ℝ ℂ = 1 + 1),
            φ₁.localOrientationOfOrientedChart hy₁ ω₁ hF =
              φ₂.localOrientationOfOrientedChart hy₂ ω₂ hF := by
          intro φ₁ φ₂ hφ y hy₁ hy₂ ω₁ ω₂ hω hF
          subst hφ hω
          rfl
        exact hcongr hchart _ _ horient _
      rw [hM]
      exact (TauCeti.complexHomologicalOrientation_apply x).symm
    rw [hoeq]
    exact TauCeti.complexHomologicalOrientation_apply_of_mem_maximalAtlas hψC_mem hxC
  rw [hgoal0, hoMx]
  let Z : ModuleCat.{0} ℤ := ModuleCat.of ℤ (ULift.{0} ℤ)
  let inclSrc : neighborhoodPointComplementPair ψ.source x ⟶ pointComplementPair x :=
    neighborhoodPointComplementPairMap ψ.source x
  let gFun : C(ψC.source, ℂ) :=
    (ContinuousMap.ofClass (ContinuousLinearEquiv.refl ℝ ℂ).toContinuousLinearMap).comp
      ((⟨fun y : ℂ => y - ψC x, by fun_prop⟩ : C(ℂ, ℂ)).comp ψC.sourceRestrict)
  have hgPre : gFun ⁻¹' {0} ⊆ {⟨x, hxC⟩} := by
    rintro ⟨y, hy⟩ h0
    have hy0 : ψC y - ψC x = 0 := by
      simpa [gFun, Set.mem_preimage, Set.mem_singleton_iff] using h0
    exact Subtype.ext (ψC.injOn hy hxC (sub_eq_zero.mp hy0))
  have hsrc_eq : ψC.source = ψ.source := by
    ext y; simp [ψC]
  let gPair : neighborhoodPointComplementPair ψ.source x ⟶
      TopPair.ofSubset ({0}ᶜ : Set (TopCat.of ℂ)) :=
    TopPair.ofSubsetHom
      (TopCat.ofHom ⟨fun y => gFun ⟨y.1, hsrc_eq.symm ▸ y.2⟩,
        gFun.continuous.comp (continuous_subtypeVal.subtype_mk _)⟩)
      (fun y hy h0 => hy (congrArg Subtype.val (hgPre h0)))
  let chartPair : neighborhoodPointComplementPair ψ.source x ⟶
      neighborhoodPointComplementPair ψ.target (ψ x) :=
    TopPair.ofSubsetHom
      (TopCat.ofHom ⟨fun y => ⟨ψ y.1, ψ.map_source y.2⟩,
        (ψ.continuousOn.comp_continuous continuous_subtypeVal fun y => y.2).subtype_mk _⟩)
      (fun y hy h => hy (ψ.injOn y.2 hx h))
  let invChartPair : neighborhoodPointComplementPair ψ.target (ψ x) ⟶
      neighborhoodPointComplementPair ψ.source x :=
    TopPair.ofSubsetHom
      (TopCat.ofHom ⟨fun v => ⟨ψ.symm v.1, ψ.map_target v.2⟩,
        (ψ.continuousOn_symm.comp_continuous continuous_subtypeVal fun v => v.2).subtype_mk _⟩)
      (fun v hv h => hv (ψ.symm.injOn v.2 (ψ.map_source hx)
        (h.trans (ψ.left_inv hx).symm)))
  have hchart_inv : invChartPair ≫ chartPair = 𝟙 _ := by
    apply MorphismProperty.Arrow.Hom.ext
    · ext v; exact Subtype.ext (Subtype.ext (ψ.right_inv v.1.2))
    · ext v; exact Subtype.ext (ψ.right_inv v.2)
  have hchart_inv' : chartPair ≫ invChartPair = 𝟙 _ := by
    apply MorphismProperty.Arrow.Hom.ext
    · ext y; exact Subtype.ext (Subtype.ext (ψ.left_inv y.1.2))
    · ext y; exact Subtype.ext (ψ.left_inv y.2)
  let τ := translationPointComplementPairMap (Fin 1 → ℂ) (ψ x)
  let τInv : pointComplementPair (ψ x) ⟶ puncturedPair ℂ 1 :=
    TopPair.ofSubsetHom
      (TopCat.ofHom ⟨fun w => w - ψ x, by fun_prop⟩)
      (fun w hw h => hw (sub_eq_zero.mp h))
  have hτ_inv : τ ≫ τInv = 𝟙 _ := by
    apply MorphismProperty.Arrow.Hom.ext
    · ext w; exact Subtype.ext (add_sub_cancel_right (G := Fin 1 → ℂ) w.1 (ψ x))
    · ext w; exact add_sub_cancel_right (G := Fin 1 → ℂ) w (ψ x)
  have hτ_inv' : τInv ≫ τ = 𝟙 _ := by
    apply MorphismProperty.Arrow.Hom.ext
    · ext w; exact Subtype.ext (sub_add_cancel (G := Fin 1 → ℂ) w.1 (ψ x))
    · ext w; exact sub_add_cancel (G := Fin 1 → ℂ) w (ψ x)
  have hgPair_fac :
      gPair = chartPair ≫ neighborhoodPointComplementPairMap ψ.target (ψ x) ≫
        τInv ≫ (HodgeAtoms.puncturedOneToComplexPair ℂ) := by
    rw [HodgeAtoms.puncturedOneToComplexPair_def]
    apply MorphismProperty.Arrow.Hom.ext
    · ext y
      apply Subtype.ext
      change (ContinuousLinearEquiv.refl ℝ ℂ)
        (ψC.sourceRestrict ⟨y.1.1, hsrc_eq.symm ▸ y.1.2⟩ - ψC x) = (ψ y.1.1 - ψ x) 0
      rw [OpenPartialHomeomorph.sourceRestrict_apply]
      rfl
    · ext y
      change (ContinuousLinearEquiv.refl ℝ ℂ)
        (ψC.sourceRestrict ⟨y.1, hsrc_eq.symm ▸ y.2⟩ - ψC x) = (ψ y.1 - ψ x) 0
      rw [OpenPartialHomeomorph.sourceRestrict_apply]
      rfl
  have hExcTgt : Function.Bijective
      (relativeHomologyMap ℤ 2 (neighborhoodPointComplementPairMap ψ.target (ψ x))) :=
    neighborhood_excision_bijective ψ.target (ψ x) ψ.open_target (ψ.map_source hx) 2
  let e1PairInv : TopPair.ofSubset ({0}ᶜ : Set (TopCat.of ℂ)) ⟶ puncturedPair ℂ 1 :=
    TopPair.ofSubsetHom
      (TopCat.ofHom ⟨fun z _ => z, by fun_prop⟩)
      (fun z hz h => hz (congrFun h 0))
  have he1_inv : (HodgeAtoms.puncturedOneToComplexPair ℂ) ≫ e1PairInv = 𝟙 _ := by
    rw [HodgeAtoms.puncturedOneToComplexPair_def]
    apply MorphismProperty.Arrow.Hom.ext
    · ext v; apply Subtype.ext; funext i; fin_cases i; rfl
    · ext v; funext i; fin_cases i; rfl
  have hgPair_inj : Function.Injective (relativeHomologyMap ℤ 2 gPair) := by
    rw [hgPair_fac, relativeHomologyMap_comp, relativeHomologyMap_comp, relativeHomologyMap_comp]
    have h1 : Function.Injective (relativeHomologyMap ℤ 2 (HodgeAtoms.puncturedOneToComplexPair ℂ)) := by
      intro a b hab
      have h := congrArg (relativeHomologyMap ℤ 2 e1PairInv) hab
      rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← relativeHomologyMap_comp, he1_inv,
        relativeHomologyMap_id] at h
      exact h
    have h2 : Function.Injective (relativeHomologyMap ℤ 2 τInv) := by
      intro a b hab
      have h := congrArg (relativeHomologyMap ℤ 2 τ) hab
      rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← relativeHomologyMap_comp, hτ_inv',
        relativeHomologyMap_id] at h
      exact h
    have h3 : Function.Injective (relativeHomologyMap ℤ 2 chartPair) := by
      intro a b hab
      have h := congrArg (relativeHomologyMap ℤ 2 invChartPair) hab
      rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← relativeHomologyMap_comp, hchart_inv',
        relativeHomologyMap_id] at h
      exact h
    exact h1.comp (h2.comp (hExcTgt.1.comp h3))
  let srcIso : TopPair.ofSubset ({⟨x, hxC⟩}ᶜ : Set (TopCat.of ψC.source)) ⟶
      neighborhoodPointComplementPair ψ.source x :=
    TopPair.ofSubsetHom
      (TopCat.ofHom ⟨fun y => ⟨y.1, hsrc_eq ▸ y.2⟩, continuous_subtypeVal.subtype_mk _⟩)
      (fun y hy h => hy (Subtype.ext h))
  let uSrc0 := ((ψC.open_source.isOpenEmbedding_subtypeVal.localOrientationEquiv ⟨x, hxC⟩ 2).symm
    (ψC.localOrientationOfOrientedChart hxC Complex.orientation Complex.finrank_real_complex)).val
  let uSrc : ((neighborhoodPointComplementPair ψ.source x).singularHomology Z 2 : ModuleCat.{0} ℤ) :=
    (TopPair.singularHomologyMap srcIso Z 2).hom uSrc0
  have huSrc_exc :
      relativeHomologyMap ℤ 2 inclSrc
          ((HodgeAtoms.relativeHomologyULiftIntegralIso (neighborhoodPointComplementPair ψ.source x) 2).hom uSrc) =
        (HodgeAtoms.relativeHomologyULiftIntegralIso (pointComplementPair x) 2).hom
          (ψC.localOrientationOfOrientedChart hxC Complex.orientation Complex.finrank_real_complex).val := by
    rw [← HodgeAtoms.relativeHomologyULiftIntegralIso_naturality inclSrc uSrc]
    congr 1
    dsimp only [uSrc]
    rw [← ConcreteCategory.comp_apply, ← TopPair.singularHomologyMap_comp]
    have hmap_eq : TopPair.singularHomologyMap (srcIso ≫ inclSrc) Z 2 =
        (localHomologyIsoOfIsOpenEmbedding Z ψC.open_source.isOpenEmbedding_subtypeVal
          ⟨x, hxC⟩ 2).hom := by
      rw [localHomologyIsoOfIsOpenEmbedding_hom, localHomologyMap_def]
      congr 1
      apply TopPair.hom_ext_of_fst
      ext y
      rw [TopPair.ofSubsetMap_fst]
      rfl
    rw [hmap_eq]
    have h1 : (localHomologyIsoOfIsOpenEmbedding Z ψC.open_source.isOpenEmbedding_subtypeVal
        ⟨x, hxC⟩ 2).hom.hom
          ((localHomologyIsoOfIsOpenEmbedding Z ψC.open_source.isOpenEmbedding_subtypeVal
            ⟨x, hxC⟩ 2).inv.hom
            (ψC.localOrientationOfOrientedChart hxC Complex.orientation
              Complex.finrank_real_complex).val) =
        (ψC.localOrientationOfOrientedChart hxC Complex.orientation
          Complex.finrank_real_complex).val :=
      ConcreteCategory.congr_hom
        (localHomologyIsoOfIsOpenEmbedding Z ψC.open_source.isOpenEmbedding_subtypeVal
          ⟨x, hxC⟩ 2).inv_hom_id _
    have hu : uSrc0 = (localHomologyIsoOfIsOpenEmbedding Z ψC.open_source.isOpenEmbedding_subtypeVal
        ⟨x, hxC⟩ 2).inv.hom
        (ψC.localOrientationOfOrientedChart hxC Complex.orientation
          Complex.finrank_real_complex).val := by
      simp [uSrc0]
      rfl
    rw [hu]
    exact h1
  let vTgt := Function.invFun
    (relativeHomologyMap ℤ 2 (neighborhoodPointComplementPairMap ψ.target (ψ x)))
    (relativeHomologyMap ℤ 2 τ (standardComplexLocalClass ℤ 1))
  let vSrc := relativeHomologyMap ℤ 2 invChartPair vTgt
  have hvSrc_exc : relativeHomologyMap ℤ 2 inclSrc vSrc = HodgeAtoms.chartLocalClass 1 ψ x hx := by
    dsimp only [vSrc]
    rw [← LinearMap.comp_apply, ← relativeHomologyMap_comp]
    exact (HodgeAtoms.chartLocalClass_eq_map_of_inverse 1 ψ x hx ψ.target (ψ x)
      rfl rfl (invChartPair ≫ inclSrc) (fun _ => rfl)).symm
  rw [← huSrc_exc, ← hvSrc_exc, ← map_neg]
  congr 1
  apply hgPair_inj
  rw [map_neg]
  have hLHS_g :
      relativeHomologyMap ℤ 2 gPair
          ((HodgeAtoms.relativeHomologyULiftIntegralIso (neighborhoodPointComplementPair ψ.source x) 2).hom uSrc) =
        (HodgeAtoms.relativeHomologyULiftIntegralIso (TopPair.ofSubset ({0}ᶜ : Set (TopCat.of ℂ))) 2).hom
          (Complex.orientation.localOrientation Complex.finrank_real_complex).val := by
    rw [← HodgeAtoms.relativeHomologyULiftIntegralIso_naturality gPair uSrc]
    congr 1
    dsimp only [uSrc]
    rw [← ConcreteCategory.comp_apply, ← TopPair.singularHomologyMap_comp]
    have hloc := OpenPartialHomeomorph.localHomologyMap_chart_localOrientationOfOrientedChart
      ψC hxC (ContinuousLinearEquiv.refl ℝ ℂ) Complex.orientation
      Complex.finrank_real_complex Complex.finrank_real_complex hgPre
    have hmapid : Complex.orientation.map (Fin 2)
        (ContinuousLinearEquiv.refl ℝ ℂ).toLinearEquiv = Complex.orientation := by
      have hrefl : (ContinuousLinearEquiv.refl ℝ ℂ).toLinearEquiv = LinearEquiv.refl ℝ ℂ := by
        ext z; simp
      rw [hrefl, Orientation.map_refl, Equiv.refl_apply]
    rw [hmapid] at hloc
    change (localHomologyMap Z gFun hgPre 2).hom uSrc0 = _ at hloc
    rw [localHomologyMap_def] at hloc
    have hpair_eq : srcIso ≫ gPair =
        TopPair.ofSubsetMap (X := TopCat.of ψC.source) (Y := TopCat.of ℂ)
          (B := ({⟨x, hxC⟩} : Set ψC.source)ᶜ) (B' := ({0} : Set ℂ)ᶜ)
          (TopCat.ofHom gFun)
          ((Set.mapsTo_preimage _ _).mono_left (Set.compl_subset_compl.2 hgPre)) := by
      apply TopPair.hom_ext_of_fst
      ext y
      rw [TopPair.ofSubsetMap_fst]
      rfl
    rw [hpair_eq]
    exact hloc
  have hRHS_g :
      relativeHomologyMap ℤ 2 gPair vSrc =
        relativeHomologyMap ℤ 2 (HodgeAtoms.puncturedOneToComplexPair ℂ) (standardComplexLocalClass ℤ 1) := by
    rw [hgPair_fac, relativeHomologyMap_comp, relativeHomologyMap_comp, relativeHomologyMap_comp]
    simp only [LinearMap.comp_apply]
    have hc1 : relativeHomologyMap ℤ 2 chartPair vSrc = vTgt := by
      dsimp only [vSrc]
      rw [← LinearMap.comp_apply, ← relativeHomologyMap_comp, hchart_inv, relativeHomologyMap_id]
      rfl
    have hc2 : relativeHomologyMap ℤ 2 (neighborhoodPointComplementPairMap ψ.target (ψ x)) vTgt =
        relativeHomologyMap ℤ 2 τ (standardComplexLocalClass ℤ 1) :=
      Function.rightInverse_invFun hExcTgt.2 _
    rw [hc1, hc2]
    congr 1
    rw [← LinearMap.comp_apply, ← relativeHomologyMap_comp, hτ_inv, relativeHomologyMap_id]
    rfl
  rw [hLHS_g, hRHS_g, HodgeAtoms.complexOrientation_localOrientation_eq_neg_standardComplexLocalClass]

attribute [-instance] CategoryTheory.Linear.preadditiveIntLinear in
/-- The local orientation of `ℙ ℂ (Fin 2 → ℂ)` for its complex-manifold
homological orientation, transported to integral relative homology, is the
negative of the positive chart local class. -/
private theorem hyperplaneLinePositive_local_eq_neg :
    ∀ x : Projectivization ℂ (Fin 2 → ℂ),
      (HodgeAtoms.relativeHomologyULiftIntegralIso
          (AlgebraicTopology.Singular.pointComplementPair x) 2).hom
          ((SymplecticGeometry.complexManifoldHomologicalOrientation (Fin 1 → ℂ)
            (Projectivization ℂ (Fin 2 → ℂ)) (Module.finrank_fin_fun ℂ)) x).val =
        -HodgeAtoms.chartLocalClass 1 (chartAt (Fin 1 → ℂ) x) x (mem_chart_source _ x) := by
  intro x
  have hH := hyperplaneLinePositive_fundamental_projection x (chartAt (Fin 1 → ℂ) x)
    (IsManifold.chart_mem_maximalAtlas x) (mem_chart_source _ x)
  have hproj : ∀ γ : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (Projectivization ℂ (Fin 2 → ℂ))),
      (relativeHomologyProjection ℤ (pointComplementPair x) 2).hom
          ((TauCeti.uliftIntHomologyIso (TopCat.of (Projectivization ℂ (Fin 2 → ℂ))) 2).hom γ) =
        (HodgeAtoms.relativeHomologyULiftIntegralIso (pointComplementPair x) 2).hom
          (((pointComplementPair x).singularHomologyπ (ModuleCat.of ℤ (ULift.{0} ℤ)) 2).hom γ) :=
    fun γ => ConcreteCategory.congr_hom
      (proper_degree_integral_projection (pointComplementPair x) 2) γ
  have hpx := hproj ((SymplecticGeometry.complexManifoldHomologicalOrientation (Fin 1 → ℂ)
      (Projectivization ℂ (Fin 2 → ℂ)) (Module.finrank_fin_fun ℂ)).fundamentalClass
    (SymplecticGeometry.finrank_real_of_finrank_complex_eq_add_one (Module.finrank_fin_fun ℂ)))
  have hπfund : ((pointComplementPair x).singularHomologyπ (ModuleCat.of ℤ (ULift.{0} ℤ)) 2).hom
        ((SymplecticGeometry.complexManifoldHomologicalOrientation (Fin 1 → ℂ)
          (Projectivization ℂ (Fin 2 → ℂ)) (Module.finrank_fin_fun ℂ)).fundamentalClass
          (SymplecticGeometry.finrank_real_of_finrank_complex_eq_add_one (Module.finrank_fin_fun ℂ))) =
      ((SymplecticGeometry.complexManifoldHomologicalOrientation (Fin 1 → ℂ)
        (Projectivization ℂ (Fin 2 → ℂ)) (Module.finrank_fin_fun ℂ)) x).val :=
    by
      rw [← TauCeti.singularHomologyToLocalHomology_eq_singularHomologyπ,
        TauCeti.HomologicalOrientation.singularHomologyToLocalHomology_fundamentalClass]
  calc (HodgeAtoms.relativeHomologyULiftIntegralIso (pointComplementPair x) 2).hom
        ((SymplecticGeometry.complexManifoldHomologicalOrientation (Fin 1 → ℂ)
          (Projectivization ℂ (Fin 2 → ℂ)) (Module.finrank_fin_fun ℂ)) x).val
      = (HodgeAtoms.relativeHomologyULiftIntegralIso (pointComplementPair x) 2).hom
          (((pointComplementPair x).singularHomologyπ (ModuleCat.of ℤ (ULift.{0} ℤ)) 2).hom
            ((SymplecticGeometry.complexManifoldHomologicalOrientation (Fin 1 → ℂ)
              (Projectivization ℂ (Fin 2 → ℂ)) (Module.finrank_fin_fun ℂ)).fundamentalClass
              (SymplecticGeometry.finrank_real_of_finrank_complex_eq_add_one
                (Module.finrank_fin_fun ℂ)))) :=
        congrArg _ hπfund.symm
    _ = (relativeHomologyProjection ℤ (pointComplementPair x) 2).hom
          ((TauCeti.uliftIntHomologyIso (TopCat.of (Projectivization ℂ (Fin 2 → ℂ))) 2).hom
            ((SymplecticGeometry.complexManifoldHomologicalOrientation (Fin 1 → ℂ)
              (Projectivization ℂ (Fin 2 → ℂ)) (Module.finrank_fin_fun ℂ)).fundamentalClass
              (SymplecticGeometry.finrank_real_of_finrank_complex_eq_add_one
                (Module.finrank_fin_fun ℂ)))) := hpx.symm
    _ = -HodgeAtoms.chartLocalClass 1 (chartAt (Fin 1 → ℂ) x) x (mem_chart_source _ x) := hH

attribute [-instance] CategoryTheory.Linear.preadditiveIntLinear in
/-- Let `c` be an integral degree-2 homology class on `ℙ ℂ (Fin 2 → ℂ)` pinned in
every holomorphic chart by the positive chart-local class: for every point `x`
and every holomorphic chart `ψ` in the maximal analytic atlas of the complex
manifold structure with `x ∈ ψ.source`, the image of `c` under the degree-2
relative homology projection to the local homology at `x` is
`HodgeAtoms.chartLocalClass 1 ψ x hx`. Then the fundamental class of the
complex-manifold orientation of `ℙ ℂ (Fin 2 → ℂ)`, transported to integral
homology, is the negative of `c`. -/
private theorem hyperplaneLinePositive_fundamental_eq_neg :
    ∀ (c : Homology ℤ (TopCat.of (Projectivization ℂ (Fin 2 → ℂ))) 2)
      (_hc : ∀ (x : Projectivization ℂ (Fin 2 → ℂ))
        (ψ : OpenPartialHomeomorph (Projectivization ℂ (Fin 2 → ℂ)) (Fin 1 → ℂ)),
        ψ ∈ IsManifold.maximalAtlas 𝓘(ℂ, Fin 1 → ℂ) ω
            (Projectivization ℂ (Fin 2 → ℂ)) → ∀ hx : x ∈ ψ.source,
          (relativeHomologyProjection ℤ (pointComplementPair x) 2).hom c =
            HodgeAtoms.chartLocalClass 1 ψ x hx),
      (TauCeti.uliftIntHomologyIso (TopCat.of (Projectivization ℂ (Fin 2 → ℂ))) 2).hom
          ((SymplecticGeometry.complexManifoldHomologicalOrientation (Fin 1 → ℂ)
            (Projectivization ℂ (Fin 2 → ℂ)) (Module.finrank_fin_fun ℂ)).fundamentalClass
            (SymplecticGeometry.finrank_real_of_finrank_complex_eq_add_one
              (Module.finrank_fin_fun ℂ))) =
        -c := by
  intro c hc
  set oM := SymplecticGeometry.complexManifoldHomologicalOrientation (Fin 1 → ℂ)
    (Projectivization ℂ (Fin 2 → ℂ)) (Module.finrank_fin_fun ℂ) with hoMdef
  set hn : Module.finrank ℝ (Fin 1 → ℂ) = 2 * 0 + 1 + 1 :=
    SymplecticGeometry.finrank_real_of_finrank_complex_eq_add_one
      (Module.finrank_fin_fun ℂ) with hndef
  suffices hγ : oM.fundamentalClass hn =
      (TauCeti.uliftIntHomologyIso (TopCat.of (Projectivization ℂ (Fin 2 → ℂ))) 2).inv (-c) by
    rw [hγ]
    exact (TauCeti.uliftIntHomologyIso (TopCat.of (Projectivization ℂ (Fin 2 → ℂ))) 2).inv_hom_id_apply (-c)
  let P : TopPair.{0} :=
    TopPair.ofSubset ((Set.univ : Set (TopCat.of (Projectivization ℂ (Fin 2 → ℂ))))ᶜ)
  let πu := P.singularHomologyπ (ModuleCat.of ℤ (ULift.{0} ℤ)) 2
  have hπinj : Function.Injective πu.hom := by
    haveI : IsEmpty P.snd := by
      simp only [P, Set.compl_univ]
      exact inferInstanceAs (IsEmpty (∅ : Set (Projectivization ℂ (Fin 2 → ℂ))))
    exact (asIso πu).toLinearEquiv.injective
  apply hπinj
  have hn2 : Module.finrank ℝ (Fin 1 → ℂ) = 2 := by
    simp [Module.finrank_pi_fintype, Complex.finrank_real_complex]
  apply TauCeti.localHomology_ext_of_isCompact (ModuleCat.of ℤ (ULift.{0} ℤ)) hn2 isCompact_univ
  intro x hx
  have hrestr : ∀ γ : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (Projectivization ℂ (Fin 2 → ℂ))),
      TauCeti.localHomologyRestriction (ModuleCat.of ℤ (ULift.{0} ℤ))
          (Set.singleton_subset_iff.2 hx) 2 (πu.hom γ) =
        ((pointComplementPair x).singularHomologyπ (ModuleCat.of ℤ (ULift.{0} ℤ)) 2).hom γ := by
    intro γ
    have h := ConcreteCategory.congr_hom
      (TauCeti.singularHomologyπ_localHomologyRestriction (ModuleCat.of ℤ (ULift.{0} ℤ))
        (Set.singleton_subset_iff.2 hx) 2) γ
    simp only [ConcreteCategory.comp_apply] at h
    exact h
  have hπfund : ((pointComplementPair x).singularHomologyπ (ModuleCat.of ℤ (ULift.{0} ℤ)) 2).hom
        (oM.fundamentalClass hn) = (oM x).val :=
    by
      rw [← TauCeti.singularHomologyToLocalHomology_eq_singularHomologyπ,
        TauCeti.HomologicalOrientation.singularHomologyToLocalHomology_fundamentalClass]
  calc TauCeti.localHomologyRestriction (ModuleCat.of ℤ (ULift.{0} ℤ))
        (Set.singleton_subset_iff.2 hx) 2 (πu.hom (oM.fundamentalClass hn))
      = ((pointComplementPair x).singularHomologyπ (ModuleCat.of ℤ (ULift.{0} ℤ)) 2).hom
          (oM.fundamentalClass hn) := hrestr _
    _ = (oM x).val := hπfund
    _ = ((pointComplementPair x).singularHomologyπ (ModuleCat.of ℤ (ULift.{0} ℤ)) 2).hom
          ((TauCeti.uliftIntHomologyIso (TopCat.of (Projectivization ℂ (Fin 2 → ℂ))) 2).inv (-c)) := by
        apply ConcreteCategory.injective_of_mono_of_preservesPullback
          (HodgeAtoms.relativeHomologyULiftIntegralIso (pointComplementPair x) 2).hom
        rw [hyperplaneLinePositive_local_eq_neg x]
        have h1 : (relativeHomologyProjection ℤ (pointComplementPair x) 2).hom (-c) =
            (HodgeAtoms.relativeHomologyULiftIntegralIso (pointComplementPair x) 2).hom
              (((pointComplementPair x).singularHomologyπ (ModuleCat.of ℤ (ULift.{0} ℤ)) 2).hom
                ((TauCeti.uliftIntHomologyIso (TopCat.of (Projectivization ℂ (Fin 2 → ℂ))) 2).inv (-c))) := by
          have h := ConcreteCategory.congr_hom
            (proper_degree_integral_projection (pointComplementPair x) 2)
            ((TauCeti.uliftIntHomologyIso (TopCat.of (Projectivization ℂ (Fin 2 → ℂ))) 2).inv (-c))
          calc (relativeHomologyProjection ℤ (pointComplementPair x) 2).hom (-c)
              = (relativeHomologyProjection ℤ (pointComplementPair x) 2).hom
                  (((TauCeti.uliftIntHomologyIso (TopCat.of (Projectivization ℂ (Fin 2 → ℂ))) 2).hom
                    ((TauCeti.uliftIntHomologyIso (TopCat.of (Projectivization ℂ (Fin 2 → ℂ))) 2).inv (-c)))) := by
                exact (congrArg _ ((TauCeti.uliftIntHomologyIso (TopCat.of (Projectivization ℂ (Fin 2 → ℂ))) 2).inv_hom_id_apply (-c))).symm
            _ = (HodgeAtoms.relativeHomologyULiftIntegralIso (pointComplementPair x) 2).hom
                  (((pointComplementPair x).singularHomologyπ (ModuleCat.of ℤ (ULift.{0} ℤ)) 2).hom
                    ((TauCeti.uliftIntHomologyIso (TopCat.of (Projectivization ℂ (Fin 2 → ℂ))) 2).inv (-c))) := h
        refine Eq.trans ?_ h1
        calc -HodgeAtoms.chartLocalClass 1 (chartAt (Fin 1 → ℂ) x) x (mem_chart_source _ x)
            = -((relativeHomologyProjection ℤ (pointComplementPair x) 2).hom c) := by
              rw [hc x (chartAt (Fin 1 → ℂ) x) (IsManifold.chart_mem_maximalAtlas x) (mem_chart_source _ x)]
          _ = (relativeHomologyProjection ℤ (pointComplementPair x) 2).hom (-c) :=
              (map_neg _ c).symm
    _ = TauCeti.localHomologyRestriction (ModuleCat.of ℤ (ULift.{0} ℤ))
          (Set.singleton_subset_iff.2 hx) 2
          (πu.hom ((TauCeti.uliftIntHomologyIso (TopCat.of (Projectivization ℂ (Fin 2 → ℂ))) 2).inv (-c))) :=
        (hrestr _).symm

/-- Against the chart-positive generator, the class with value one is the negative
of the library hyperplane class. -/
private theorem hyperplaneLinePositive_paired_eq_neg
    (c : Homology ℤ (TopCat.of (Projectivization ℂ (Fin 2 → ℂ))) 2)
    (hc : ∀ (x : Projectivization ℂ (Fin 2 → ℂ))
      (ψ : OpenPartialHomeomorph (Projectivization ℂ (Fin 2 → ℂ)) (Fin 1 → ℂ)),
      ψ ∈ IsManifold.maximalAtlas 𝓘(ℂ, Fin 1 → ℂ) ω
          (Projectivization ℂ (Fin 2 → ℂ)) → ∀ hx : x ∈ ψ.source,
        (relativeHomologyProjection ℤ (pointComplementPair x) 2).hom c =
          HodgeAtoms.chartLocalClass 1 ψ x hx)
    (η : (TopCat.of (Projectivization ℂ (Fin 2 → ℂ))).integralCohomology 2)
    (hη : (TopCat.of (Projectivization ℂ (Fin 2 → ℂ))).integralKronecker 2 η c = 1) :
    η = -Projectivization.hyperplaneClass (Fin 2 → ℂ) := by
  let X := TopCat.of (Projectivization ℂ (Fin 2 → ℂ))
  let F := singularHomologyFunctor (ModuleCat.{0} ℤ) 2
  let μ := (SymplecticGeometry.complexManifoldHomologicalOrientation (Fin 1 → ℂ)
    (Projectivization ℂ (Fin 2 → ℂ)) (Module.finrank_fin_fun ℂ)).fundamentalClass
      (SymplecticGeometry.finrank_real_of_finrank_complex_eq_add_one (Module.finrank_fin_fun ℂ))
  have hcoeff : ((F.map TauCeti.integralCoeffIso.inv).app X) c = -μ := by
    have hμ : ((F.map TauCeti.uliftIntIso.hom).app X) μ = -c := by
      rw [← TauCeti.uliftIntHomologyIso_hom X 2]
      exact hyperplaneLinePositive_fundamental_eq_neg c hc
    have hinv : (F.map TauCeti.uliftIntIso.hom).app X ≫
        (F.map TauCeti.uliftIntIso.inv).app X = 𝟙 _ :=
      ((F.mapIso TauCeti.uliftIntIso).app X).hom_inv_id
    have h : (F.map TauCeti.uliftIntIso.inv).app X
        ((F.map TauCeti.uliftIntIso.hom).app X μ) = μ :=
      ConcreteCategory.congr_hom hinv μ
    rw [hμ, map_neg] at h
    rw [TauCeti.integralCoeffIso_inv_eq_uliftIntIso_inv]
    exact neg_eq_iff_eq_neg.mp h
  have heval : X.singularKronecker ℤ 2
      (Projectivization.hyperplaneClass (Fin 2 → ℂ)) μ = 1 := by
    have h := Projectivization.complexManifoldEvalFundamentalClass_hyperplaneClass
    rw [SymplecticGeometry.complexManifoldEvalFundamentalClass_def,
      TauCeti.HomologicalOrientation.evalFundamentalClass_apply,
      TauCeti.HomologicalOrientation.mapFundamentalClass_id] at h
    exact h
  have hpair : X.integralKronecker 2 (Projectivization.hyperplaneClass (Fin 2 → ℂ)) c = -1 := by
    rw [TopCat.integralKronecker_eq_singularKronecker]
    exact (congrArg (X.singularKronecker ℤ 2 (Projectivization.hyperplaneClass (Fin 2 → ℂ)))
      hcoeff).trans ((map_neg _ _).trans (congrArg Neg.neg heval))
  obtain ⟨m, hm⟩ := Projectivization.exists_eq_zsmul_hyperplaneClass (n := 1)
    (Module.finrank_fin_fun ℂ : finrank ℂ (Fin 2 → ℂ) = 1 + 1) η
  rw [hm] at hη
  simp only [map_zsmul, LinearMap.smul_apply, zsmul_eq_mul, Int.cast_id] at hη
  rw [hpair] at hη
  have hm1 : m = -1 := by omega
  rw [hm, hm1]
  exact neg_one_zsmul _

/-- Read a continuous bundle isomorphism in the two canonical frames at each point. -/
private theorem lineBundleGaugeOfContinuousEquiv
    {M : Type} [TopologicalSpace M]
    (A : M → Type) [∀ x, AddCommGroup (A x)] [∀ x, Module ℂ (A x)]
    [∀ x, TopologicalSpace (A x)] [TopologicalSpace (TotalSpace ℂ A)]
    [FiberBundle ℂ A] [VectorBundle ℂ ℂ A]
    (L : M → Type) [∀ x, AddCommGroup (L x)] [∀ x, Module ℂ (L x)]
    [∀ x, TopologicalSpace (L x)] [TopologicalSpace (TotalSpace ℂ L)]
    [FiberBundle ℂ L] [VectorBundle ℂ ℂ L]
    (ψ : ∀ x, A x ≃ₗ[ℂ] L x)
    (hψ : Continuous (fun z : TotalSpace ℂ A =>
      (⟨z.proj, ψ z.proj z.snd⟩ : TotalSpace ℂ L))) :
    ∃ a : M → M → ℂ,
      (∀ i, ContinuousOn (a i)
        ((trivializationAt ℂ A i).baseSet ∩ (trivializationAt ℂ L i).baseSet)) ∧
      (∀ i x, x ∈ (trivializationAt ℂ A i).baseSet ∩
        (trivializationAt ℂ L i).baseSet → a i x ≠ 0) ∧
      ∀ i j x,
        x ∈ (trivializationAt ℂ A i).baseSet ∩ (trivializationAt ℂ L i).baseSet →
        x ∈ (trivializationAt ℂ A j).baseSet ∩ (trivializationAt ℂ L j).baseSet →
        (trivializationAt ℂ A i).coordChangeL ℂ (trivializationAt ℂ A j) x 1 * a j x =
          a i x * (trivializationAt ℂ L i).coordChangeL ℂ (trivializationAt ℂ L j) x 1 := by
  let s := trivializationAt ℂ A
  let t := trivializationAt ℂ L
  let a (i x : M) := (t i ⟨x, ψ x ((s i).symm x 1)⟩).2
  refine ⟨a, ?_, ?_, ?_⟩
  · intro i
    have h : ContinuousOn (fun x => (⟨x, (s i).symm x 1⟩ : TotalSpace ℂ A))
        ((s i).baseSet ∩ (t i).baseSet) :=
      (s i).continuousOn_symm.comp (continuous_id.prodMk (continuous_const (y := (1 : ℂ)))).continuousOn
        (fun _ hx => ⟨hx.1, Set.mem_univ _⟩)
    exact ((t i).continuousOn.comp (hψ.comp_continuousOn h)
      (fun _ hx => (t i).mem_source.mpr hx.2)).snd
  · intro i x hi
    let S := (s i).continuousLinearEquivAt ℂ x hi.1
    let T := (t i).continuousLinearEquivAt ℂ x hi.2
    exact T.toLinearEquiv.map_ne_zero_iff.mpr ((ψ x).map_ne_zero_iff.mpr
      (S.symm.toLinearEquiv.map_ne_zero_iff.mpr one_ne_zero))
  · intro i j x hi hj
    let S := (s i).continuousLinearEquivAt ℂ x hi.1
    let S' := (s j).continuousLinearEquivAt ℂ x hj.1
    let T := (t i).continuousLinearEquivAt ℂ x hi.2
    let T' := (t j).continuousLinearEquivAt ℂ x hj.2
    rw [(s i).coordChangeL_apply (s j) ⟨hi.1, hj.1⟩,
      (t i).coordChangeL_apply (t j) ⟨hi.2, hj.2⟩]
    change S' (S.symm 1) * T' (ψ x (S'.symm 1)) = T (ψ x (S.symm 1)) * T' (T.symm 1)
    rw [← smul_eq_mul, ← map_smul, ← map_smul, ← map_smul, smul_eq_mul, mul_one,
      S'.symm_apply_apply, ← smul_eq_mul, ← map_smul, ← map_smul, smul_eq_mul, mul_one,
      T.symm_apply_apply]

private theorem hyperplaneLinePositiveBoundaryPart :
    letI := instCS
    ∀ [IsManifold 𝓘(ℝ, Fin 2 → ℝ) ∞ (Projectivization ℂ (Fin 2 → ℂ))]
      [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ, Fin 2 → ℝ)],
    let data := (HodgeAtoms.smoothExponentialSequenceAndTransitionClass 2
      (Projectivization ℂ (Fin 2 → ℂ)) E hline).1
    let cmp := (AddEquiv.ofBijective
      (singularToConstantSheafCohomology 1 (Projectivization ℂ (Fin 2 → ℂ)) 2)
      (singularToConstantSheafCohomology_bijective 1 (Projectivization ℂ (Fin 2 → ℂ)) 2)).symm
    letI := (HodgeAtoms.TautologicalLineBundleCPn.smoothTautologicalLineBundleCPn 1
      le_rfl).2.totalSpaceTopology
    letI := (HodgeAtoms.TautologicalLineBundleCPn.smoothTautologicalLineBundleCPn 1
      le_rfl).2.toFiberBundle
    letI := (HodgeAtoms.TautologicalLineBundleCPn.smoothTautologicalLineBundleCPn 1
      le_rfl).2.toVectorBundle
    ∀ (φ : ∀ p : Projectivization ℂ (Fin 2 → ℂ), E p ≃ₗ[ℂ]
        (↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin 2 → ℂ)) ℂ p)),
      ContMDiff (𝓘(ℝ, Fin 2 → ℝ).prod 𝓘(ℝ, ℂ))
          (𝓘(ℝ, Fin 2 → ℝ).prod 𝓘(ℝ, ℂ →L[ℂ] ℂ)) ∞
          (fun z : TotalSpace ℂ E => (⟨z.1, φ z.1 z.2⟩ :
            TotalSpace (ℂ →L[ℂ] ℂ)
              (fun p : Projectivization ℂ (Fin 2 → ℂ) =>
                ↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin 2 → ℂ)) ℂ p))) →
        ContMDiff (𝓘(ℝ, Fin 2 → ℝ).prod 𝓘(ℝ, ℂ →L[ℂ] ℂ))
          (𝓘(ℝ, Fin 2 → ℝ).prod 𝓘(ℝ, ℂ)) ∞
          (fun z : TotalSpace (ℂ →L[ℂ] ℂ)
              (fun p : Projectivization ℂ (Fin 2 → ℂ) =>
                ↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin 2 → ℂ)) ℂ p) =>
            (⟨z.1, (φ z.1).symm z.2⟩ : TotalSpace ℂ E)) →
      ∀ (c : Homology ℤ (TopCat.of (Projectivization ℂ (Fin 2 → ℂ))) 2)
        (_hc : ∀ (x : Projectivization ℂ (Fin 2 → ℂ))
          (ψ : OpenPartialHomeomorph (Projectivization ℂ (Fin 2 → ℂ)) (Fin 1 → ℂ)),
          ψ ∈ IsManifold.maximalAtlas 𝓘(ℂ, Fin 1 → ℂ) ω
              (Projectivization ℂ (Fin 2 → ℂ)) → ∀ hx : x ∈ ψ.source,
            (relativeHomologyProjection ℤ (pointComplementPair x) 2).hom c =
              HodgeAtoms.chartLocalClass 1 ψ x hx)
        (η : Cohomology ℤ (TopCat.of (Projectivization ℂ (Fin 2 → ℂ))) 2)
        (_hη : ((TopCat.of (Projectivization ℂ (Fin 2 → ℂ))).integralKronecker 2
          (((TopCat.of (Projectivization ℂ (Fin 2 → ℂ))).integralCohomologyEquiv 2).symm
            ((HodgeAtoms.cochainModelComparison ℤ (TopCat.of (Projectivization ℂ (Fin 2 → ℂ))) 2).hom η)))
          (HodgeAtoms.IntegralKronecker.homologyComparison
            (TopCat.of (Projectivization ℂ (Fin 2 → ℂ))) 2
            ((HodgeAtoms.IntegralKronecker.homologyComparison
              (TopCat.of (Projectivization ℂ (Fin 2 → ℂ))) 2).symm c)) = 1),
        cmp (data.2.1 data.2.2) = η := by
  intro _ _ data cmp φ hφ _ c hc η hη
  letI := instCS
  let X := TopCat.of (Projectivization ℂ (Fin 2 → ℂ))
  let L := (Projectivization.twistCore (𝕜 := ℂ) (n := 1) 1).Fiber
  let ψ : ∀ x, E x ≃ₗ[ℂ] L x := fun x =>
    (φ x).trans (hyperplaneLinePositiveDualEquiv x).toLinearEquiv
  have hψ : Continuous (fun z : TotalSpace ℂ E =>
      (⟨z.proj, ψ z.proj z.snd⟩ : TotalSpace ℂ L)) := by
    letI := (HodgeAtoms.TautologicalLineBundleCPn.smoothTautologicalLineBundleCPn 1
      le_rfl).2.totalSpaceTopology
    letI := (HodgeAtoms.TautologicalLineBundleCPn.smoothTautologicalLineBundleCPn 1
      le_rfl).2.toFiberBundle
    exact hyperplaneLinePositiveDualEquiv_continuous.comp hφ.continuous
  obtain ⟨a, ha, hne, hchange⟩ := lineBundleGaugeOfContinuousEquiv E L ψ hψ
  have hδ := HodgeAtoms.smoothHolomorphicBoundaryOfGauge 2 1
    (Projectivization ℂ (Fin 2 → ℂ)) E hline L a ha hne hchange
  let ξ := HodgeAtoms.integralFirstChernClass 1 (Projectivization ℂ (Fin 2 → ℂ)) L
  have hξ : cmp (data.2.1 data.2.2) = ξ := by
    apply cmp.symm.injective
    rw [AddEquiv.symm_apply_apply]
    exact hδ.trans (HodgeAtoms.singularToConstantSheafCohomology_integralFirstChernClass
      (n := 1) (Projectivization ℂ (Fin 2 → ℂ)) L).symm
  let e := HodgeAtoms.cochainModelComparison ℤ X 2
  let t := (X.integralCohomologyEquiv 2).symm
  have hη' : X.integralKronecker 2 (t (e.hom η)) c = 1 := by
    rw [AddEquiv.apply_symm_apply] at hη
    exact hη
  have htarget := hyperplaneLinePositive_paired_eq_neg c hc _ hη'
  refine hξ.trans ?_
  suffices heq : t (e.hom ξ) = t (e.hom η) by
    exact (e.hom_inv_id_apply ξ).symm.trans
      ((congrArg (fun z => e.inv z) (t.injective heq)).trans (e.hom_inv_id_apply η))
  refine Eq.trans ?_ htarget.symm
  obtain ⟨m, hm⟩ := Projectivization.exists_eq_zsmul_hyperplaneClass (n := 1)
    (Module.finrank_fin_fun ℂ : finrank ℂ (Fin 2 → ℂ) = 1 + 1) (t (e.hom ξ))
  have hdeg : SymplecticGeometry.complexManifoldEvalFundamentalClass (Fin 1 → ℂ)
      (Projectivization ℂ (Fin 2 → ℂ)) (Module.finrank_fin_fun ℂ) (t (e.hom ξ)) = -1 :=
    HodgeAtoms.projectiveLineTwistExponentialDegree
  rw [hm, map_zsmul, Projectivization.complexManifoldEvalFundamentalClass_hyperplaneClass,
    zsmul_eq_mul, Int.cast_id, mul_one] at hdeg
  rw [hm, hdeg]
  exact neg_one_zsmul _

attribute [-instance] CategoryTheory.Linear.preadditiveIntLinear in
private theorem hyperplaneLinePositive_from_complex_euler
    (hEu :
      ((TopCat.of (Projectivization ℂ (Fin 2 → ℂ))).uliftIntegralCohomologyIso 2).hom
        (TauCeti.complexEulerClass (r := 0) ℂ E (finrank_self ℂ)) =
      Projectivization.hyperplaneClass (Fin 2 → ℂ))
    (c : Homology ℤ (TopCat.of (Projectivization ℂ (Fin 2 → ℂ))) 2)
    (hc : ∀ (x : Projectivization ℂ (Fin 2 → ℂ))
      (ψ : OpenPartialHomeomorph (Projectivization ℂ (Fin 2 → ℂ)) (Fin 1 → ℂ)),
      ψ ∈ IsManifold.maximalAtlas 𝓘(ℂ, Fin 1 → ℂ) ω
          (Projectivization ℂ (Fin 2 → ℂ)) → ∀ hx : x ∈ ψ.source,
        (relativeHomologyProjection ℤ (pointComplementPair x) 2).hom c =
          HodgeAtoms.chartLocalClass 1 ψ x hx)
    (η' : (TopCat.of (Projectivization ℂ (Fin 2 → ℂ))).singularCohomology
      (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) (finrank ℝ ℂ))
    (hη' : ((TopCat.of (Projectivization ℂ (Fin 2 → ℂ))).singularKronecker
      (R := ModuleCat.of ℤ ℤ) (M := ModuleCat.of ℤ ℤ) ℤ (finrank ℝ ℂ) η').hom
      (cast (by rw [Complex.finrank_real_complex]) c) = 1)
    (o : HodgeAtoms.OrientedRealVectorBundle (Projectivization ℂ (Fin 2 → ℂ)) ℂ E
      (Fin (finrank ℝ ℂ)))
    (ho : ∀ (p : Projectivization ℂ (Fin 2 → ℂ)) (e : E p ≃ₗ[ℂ] ℂ),
      Orientation.map (Fin (finrank ℝ ℂ)) (e.restrictScalars ℝ)
        (o.toVectorBundleOrientation p) =
        Complex.basisOneI.orientation.reindex ℝ ℂ
          (finCongr Complex.finrank_real_complex.symm))
    (u : (thomPair ℂ E).singularCohomology (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ)
      (finrank ℝ ℂ))
    (hu : HodgeAtoms.IsOrientedThomClass o u) :
    (TauCeti.eulerClass (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) ℂ E
      (finrank ℝ ℂ)).hom u = -η' := by
  let X := TopCat.of (Projectivization ℂ (Fin 2 → ℂ))
  let eFin : 2 * Module.finrank ℂ ℂ = 1 + 1 := by simp
  let p := (TauCeti.VectorBundleOrientation.complex ℂ E).reindex (finCongr eFin)
  have hoeq : o.toVectorBundleOrientation =
      p.reindex (finCongr Complex.finrank_real_complex.symm) :=
    hyperplaneLinePositive_orientation_eq_complex E o ho
  obtain ⟨u₀, hu₀, heuler₀⟩ :=
    HodgeAtoms.exists_isOrientedThomClass_euler_eq Complex.finrank_real_complex p o hoeq
  have huu : u = u₀ := by
    let b₀ : Projectivization ℂ (Fin 2 → ℂ) :=
      Projectivization.mk ℂ (1 : Fin 2 → ℂ) (fun h0 => by
        have : (1 : ℂ) = 0 := congrFun h0 (0 : Fin 2)
        exact one_ne_zero this)
    let w : Orientation ℝ ℂ (Fin (finrank ℝ ℂ)) :=
      Complex.basisOneI.orientation.reindex ℝ ℂ
        (finCongr Complex.finrank_real_complex.symm)
    exact (hu b₀ w).trans (hu₀ b₀ w).symm
  have hpEuler : p.eulerClass Complex.finrank_real_complex =
      TauCeti.complexEulerClass (r := 0) ℂ E (finrank_self ℂ) := by
    rw [TauCeti.complexEulerClass_def]
  rw [← huu] at heuler₀
  have hGapp :=
    heuler₀.trans (congrArg (X.integralCohomologyEquiv 2)
      ((congrArg ((X.uliftIntegralCohomologyIso 2).hom) hpEuler).trans hEu))
  have hpair {k : ℕ} (qk : finrank ℝ ℂ = k)
      (z : X.singularCohomology (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) (finrank ℝ ℂ))
      (d : Homology ℤ X k) :
      (X.singularKronecker (R := ModuleCat.of ℤ ℤ) (M := ModuleCat.of ℤ ℤ)
        ℤ k (qk ▸ z)).hom d =
        (X.singularKronecker (R := ModuleCat.of ℤ ℤ) (M := ModuleCat.of ℤ ℤ) ℤ
          (finrank ℝ ℂ) z).hom (cast (by rw [qk]) d) := by
    subst k
    rfl
  have hη2 :
      (X.singularKronecker (R := ModuleCat.of ℤ ℤ) (M := ModuleCat.of ℤ ℤ) ℤ 2
        (Complex.finrank_real_complex ▸ η')).hom c = 1 :=
    (hpair Complex.finrank_real_complex η' c).trans hη'
  let αη : X.integralCohomology 2 :=
    (X.integralCohomologyEquiv 2).symm (Complex.finrank_real_complex ▸ η')
  have hαηkron : X.integralKronecker 2 αη c = 1 :=
    (TopCat.integralKronecker_integralCohomologyEquiv_symm X 2
      (Complex.finrank_real_complex ▸ η') c).trans hη2
  have hαη : αη = -Projectivization.hyperplaneClass (Fin 2 → ℂ) :=
    hyperplaneLinePositive_paired_eq_neg c hc αη hαηkron
  have hη2eq : (Complex.finrank_real_complex ▸ η') =
      -X.integralCohomologyEquiv 2 (Projectivization.hyperplaneClass (Fin 2 → ℂ)) := by
    calc Complex.finrank_real_complex ▸ η'
        = X.integralCohomologyEquiv 2 αη :=
          ((X.integralCohomologyEquiv 2).apply_symm_apply _).symm
      _ = X.integralCohomologyEquiv 2 (-Projectivization.hyperplaneClass (Fin 2 → ℂ)) :=
          congrArg _ hαη
      _ = -X.integralCohomologyEquiv 2 (Projectivization.hyperplaneClass (Fin 2 → ℂ)) :=
          map_neg _ _
  have hboth := hGapp.trans (neg_eq_iff_eq_neg.mp hη2eq.symm)
  have cancel {k : ℕ} (qk : finrank ℝ ℂ = k)
      {x y : X.singularCohomology (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) (finrank ℝ ℂ)}
      (h : (qk ▸ x) = -(qk ▸ y)) : x = -y := by
    subst k
    exact h
  exact cancel Complex.finrank_real_complex hboth

private theorem hyperplaneLinePositiveEulerPart :
    letI := instCS
    ∀ [IsManifold 𝓘(ℝ, Fin 2 → ℝ) ∞ (Projectivization ℂ (Fin 2 → ℂ))]
      [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ, Fin 2 → ℝ)],
    letI := (HodgeAtoms.TautologicalLineBundleCPn.smoothTautologicalLineBundleCPn 1
      le_rfl).2.totalSpaceTopology
    letI := (HodgeAtoms.TautologicalLineBundleCPn.smoothTautologicalLineBundleCPn 1
      le_rfl).2.toFiberBundle
    letI := (HodgeAtoms.TautologicalLineBundleCPn.smoothTautologicalLineBundleCPn 1
      le_rfl).2.toVectorBundle
    ∀ (φ : ∀ p : Projectivization ℂ (Fin 2 → ℂ), E p ≃ₗ[ℂ]
        (↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin 2 → ℂ)) ℂ p)),
      ContMDiff (𝓘(ℝ, Fin 2 → ℝ).prod 𝓘(ℝ, ℂ))
          (𝓘(ℝ, Fin 2 → ℝ).prod 𝓘(ℝ, ℂ →L[ℂ] ℂ)) ∞
          (fun z : TotalSpace ℂ E => (⟨z.1, φ z.1 z.2⟩ :
            TotalSpace (ℂ →L[ℂ] ℂ)
              (fun p : Projectivization ℂ (Fin 2 → ℂ) =>
                ↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin 2 → ℂ)) ℂ p))) →
        ContMDiff (𝓘(ℝ, Fin 2 → ℝ).prod 𝓘(ℝ, ℂ →L[ℂ] ℂ))
          (𝓘(ℝ, Fin 2 → ℝ).prod 𝓘(ℝ, ℂ)) ∞
          (fun z : TotalSpace (ℂ →L[ℂ] ℂ)
              (fun p : Projectivization ℂ (Fin 2 → ℂ) =>
                ↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin 2 → ℂ)) ℂ p) =>
            (⟨z.1, (φ z.1).symm z.2⟩ : TotalSpace ℂ E)) →
      ∀ (c : Homology ℤ (TopCat.of (Projectivization ℂ (Fin 2 → ℂ))) 2)
        (_hc : ∀ (x : Projectivization ℂ (Fin 2 → ℂ))
          (ψ : OpenPartialHomeomorph (Projectivization ℂ (Fin 2 → ℂ)) (Fin 1 → ℂ)),
          ψ ∈ IsManifold.maximalAtlas 𝓘(ℂ, Fin 1 → ℂ) ω
              (Projectivization ℂ (Fin 2 → ℂ)) → ∀ hx : x ∈ ψ.source,
            (relativeHomologyProjection ℤ (pointComplementPair x) 2).hom c =
              HodgeAtoms.chartLocalClass 1 ψ x hx)
        (η' : (TopCat.of (Projectivization ℂ (Fin 2 → ℂ))).singularCohomology
          (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) (finrank ℝ ℂ))
        (_hη' : ((TopCat.of (Projectivization ℂ (Fin 2 → ℂ))).singularKronecker
          (R := ModuleCat.of ℤ ℤ) (M := ModuleCat.of ℤ ℤ) ℤ (finrank ℝ ℂ) η').hom
          (cast (by rw [Complex.finrank_real_complex]) c) = 1)
        (o : HodgeAtoms.OrientedRealVectorBundle (Projectivization ℂ (Fin 2 → ℂ)) ℂ E
          (Fin (finrank ℝ ℂ)))
        (_ho : ∀ (p : Projectivization ℂ (Fin 2 → ℂ)) (e : E p ≃ₗ[ℂ] ℂ),
          Orientation.map (Fin (finrank ℝ ℂ)) (e.restrictScalars ℝ) (o.toVectorBundleOrientation p) =
            Complex.basisOneI.orientation.reindex ℝ ℂ
              (finCongr Complex.finrank_real_complex.symm))
        (u : (thomPair ℂ E).singularCohomology (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ)
          (finrank ℝ ℂ))
        (hu : HodgeAtoms.IsOrientedThomClass o u),
        (TauCeti.eulerClass (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) ℂ E
          (finrank ℝ ℂ)).hom u = -η' := by
  intro _ _ φ hφ hφs c hc η' hη' o ho u hu
  letI := instCS
  let X := TopCat.of (Projectivization ℂ (Fin 2 → ℂ))
  let D := fun p : Projectivization ℂ (Fin 2 → ℂ) =>
    ↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin 2 → ℂ)) ℂ p
  let L := (Projectivization.twistCore (𝕜 := ℂ) (n := 1) 1).Fiber
  letI := (HodgeAtoms.TautologicalLineBundleCPn.smoothTautologicalLineBundleCPn 1
    le_rfl).2.totalSpaceTopology
  letI := (HodgeAtoms.TautologicalLineBundleCPn.smoothTautologicalLineBundleCPn 1
    le_rfl).2.toFiberBundle
  letI := (HodgeAtoms.TautologicalLineBundleCPn.smoothTautologicalLineBundleCPn 1
    le_rfl).2.toVectorBundle
  letI : FiberBundle ℂ L := VectorBundleCore.fiberBundle _
  letI : VectorBundle ℂ ℂ L := VectorBundleCore.vectorBundle _
  have hφcont (b : Projectivization ℂ (Fin 2 → ℂ)) : Continuous (φ b) :=
    ((FiberBundle.totalSpaceMk_isInducing (ℂ →L[ℂ] ℂ) D b).continuous_iff
        (f := ⇑(φ b))).mpr
      (hφ.continuous.comp (FiberBundle.continuous_totalSpaceMk ℂ E b))
  have hφscont (b : Projectivization ℂ (Fin 2 → ℂ)) : Continuous (φ b).symm :=
    ((FiberBundle.totalSpaceMk_isInducing ℂ E b).continuous_iff
        (f := ⇑(φ b).symm)).mpr
      (hφs.continuous.comp (FiberBundle.continuous_totalSpaceMk (ℂ →L[ℂ] ℂ) D b))
  let ψ : ∀ x, E x ≃ₗ[ℂ] L x := fun x =>
    (φ x).trans (hyperplaneLinePositiveDualEquiv x).toLinearEquiv
  let Ψ : ∀ b, E b ≃L[ℂ] L b := fun b =>
    ContinuousLinearEquiv.mk (ψ b)
      ((hyperplaneLinePositiveDualEquiv b).continuous.comp (hφcont b))
      ((hφscont b).comp (hyperplaneLinePositiveDualEquiv b).symm.continuous)
  have hΨ : Continuous (fun z : TotalSpace ℂ E =>
      (⟨z.proj, Ψ z.proj z.snd⟩ : TotalSpace ℂ L)) :=
    hyperplaneLinePositiveDualEquiv_continuous.comp hφ.continuous
  have hCE : TauCeti.complexEulerClass (r := 0) ℂ E (finrank_self ℂ) =
      TauCeti.complexEulerClass (r := 0) ℂ L (finrank_self ℂ) :=
    TauCeti.complexEulerClass_eq_of_fiberwise (r := 0)
      (B := Projectivization ℂ (Fin 2 → ℂ)) (F := ℂ) (E := L) (hF := finrank_self ℂ)
      (F' := ℂ) (E' := E) (hF' := finrank_self ℂ) (φ := Ψ) hΨ
  have hEu :
      ((TopCat.of (Projectivization ℂ (Fin 2 → ℂ))).uliftIntegralCohomologyIso 2).hom
        (TauCeti.complexEulerClass (r := 0) ℂ E (finrank_self ℂ)) =
      Projectivization.hyperplaneClass (Fin 2 → ℂ) :=
    (congrArg ((TopCat.of (Projectivization ℂ (Fin 2 → ℂ))).uliftIntegralCohomologyIso 2).hom
      hCE).trans (Projectivization.complexEulerClass_twistCore_one (n := 1))
  let Zm : ModuleCat.{0} ℤ := ModuleCat.of ℤ ℤ
  let eL : (Linear.preadditiveIntLinear : Linear ℤ (ModuleCat.{0} ℤ)) =
      ModuleCat.instLinear := Subsingleton.elim _ _
  let η'₂ := TopCat.singularCohomologyLinearCongr eL X Zm Zm (finrank ℝ ℂ) η'
  let u₂ := TopPair.singularCohomologyLinearCongr eL (thomPair ℂ E) Zm Zm (finrank ℝ ℂ) u
  have hη'' : ((@TopCat.singularKronecker (ModuleCat.{0} ℤ) _ _ _ Zm Zm X ℤ _
      ModuleCat.instLinear (finrank ℝ ℂ) η'₂).hom
      (cast (by rw [Complex.finrank_real_complex]) c)) = 1 := by
    have hk : @TopCat.singularKronecker (ModuleCat.{0} ℤ) _ _ _ Zm Zm X ℤ _
        ModuleCat.instLinear (finrank ℝ ℂ) η'₂ =
        @TopCat.singularKronecker (ModuleCat.{0} ℤ) _ _ _ Zm Zm X ℤ _
        Linear.preadditiveIntLinear (finrank ℝ ℂ) η' := by
      dsimp only [η'₂]
      rw [TopCat.singularCohomologyLinearCongr_apply]
      exact TopCat.singularKronecker_eqToHom Zm Zm Linear.preadditiveIntLinear
        ModuleCat.instLinear eL X (finrank ℝ ℂ) η'
    exact (ConcreteCategory.congr_hom hk _).trans hη'
  have hu₂ : HodgeAtoms.IsOrientedThomClass o u₂ := by
    have huEq : u₂ = u := by
      dsimp only [u₂]
      rw [TopPair.singularCohomologyLinearCongr_def, LinearEquiv.cast_apply]
      exact cast_eq _ u
    exact (congrArg (HodgeAtoms.IsOrientedThomClass o) huEq).mpr hu
  have heulerCongr :
      TopCat.singularCohomologyLinearCongr eL X Zm Zm (finrank ℝ ℂ)
        ((@TauCeti.eulerClass (ModuleCat.{0} ℤ) _ _ _ Zm ℤ _ Linear.preadditiveIntLinear
          Zm (Projectivization ℂ (Fin 2 → ℂ)) _ ℂ _ _ E _ _ _ _ _ _ (finrank ℝ ℂ)).hom u) =
      (@TauCeti.eulerClass (ModuleCat.{0} ℤ) _ _ _ Zm ℤ _ ModuleCat.instLinear
        Zm (Projectivization ℂ (Fin 2 → ℂ)) _ ℂ _ _ E _ _ _ _ _ _ (finrank ℝ ℂ)).hom u₂ := by
    have hdef1 := @TauCeti.eulerClass_def (ModuleCat.{0} ℤ) _ _ _ Zm ℤ _
      Linear.preadditiveIntLinear Zm (Projectivization ℂ (Fin 2 → ℂ)) _ ℂ _ _ E
      _ _ _ _ _ _ (finrank ℝ ℂ)
    have hdef2 := @TauCeti.eulerClass_def (ModuleCat.{0} ℤ) _ _ _ Zm ℤ _
      ModuleCat.instLinear Zm (Projectivization ℂ (Fin 2 → ℂ)) _ ℂ _ _ E
      _ _ _ _ _ _ (finrank ℝ ℂ)
    rw [hdef1, hdef2]
    have hmap := ConcreteCategory.congr_hom
      (TopCat.singularCohomologyMap_comp_eqToHom Zm Zm Linear.preadditiveIntLinear
        ModuleCat.instLinear eL (TauCeti.zeroSectionHom ℂ E) (finrank ℝ ℂ))
      ((@TopPair.singularCohomologyπ (ModuleCat.{0} ℤ) _ _ _ (thomPair ℂ E) Zm ℤ _
        Linear.preadditiveIntLinear Zm (finrank ℝ ℂ)).hom u)
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hmap
    have hπ := TopPair.singularCohomologyLinearCongr_singularCohomologyπ eL (thomPair ℂ E)
      Zm Zm (finrank ℝ ℂ) u
    rw [TopCat.singularCohomologyLinearCongr_apply] at hπ ⊢
    exact hmap.trans (congrArg _ hπ)
  have hfrom := hyperplaneLinePositive_from_complex_euler E hEu c hc η'₂ hη'' o ho u₂ hu₂
  exact (TopCat.singularCohomologyLinearCongr eL X Zm Zm (finrank ℝ ℂ)).injective
    (heulerCongr.trans (hfrom.trans (map_neg _ η').symm))

/-- Let `P = CP^1` with its complex orientation, `H = O_P(1)` the dual of the tautological line
bundle, and `η ∈ H^2_sing(P, Z)` the class with `<η, [P]> = +1`. Let
`δ_sm : H^1(P, A_P*) → H^2(P, Z_P)` be the boundary map for the smooth exponential sequence
`f ↦ exp(2πif)`, `[H]_sm` the transition class, and `cmp_P : H^2(P, Z_P) → H^2_sing(P, Z)` the
canonical comparison. Then `cmp_P(δ_sm([H]_sm)) = η` and `e(H_R) = -η'`, where `H_R` has its complex
orientation. Here `E` is a smooth complex line bundle on `P` presented with model fibre `ℂ`,
identified with the dual tautological bundle by the smooth bundle isomorphism `φ`, and its real
module structure is the underlying real structure of its complex one (`Module.complexToReal`);
`c` is the complex-oriented fundamental class (pinned in every holomorphic chart by
`chartLocalClass`); `η` and its counterpart `η'` in the Euler class's cohomology model are both
pinned by pairing to `+1` with `c`; `δ_sm` and `[H]_sm` are the boundary map and transition class
of `smoothExponentialSequenceAndTransitionClass`; `cmp_P` is the degree-two inverse of
`singularToConstantSheafCohomology`; `o` is the complex orientation of the underlying real
plane bundle (pinned fibrewise by the frame `(1, i)`), and `e(H_R)` is the image of the supplied
Thom class under the integral specialization of `TauCeti.eulerClass`. Its fibre generator
has opposite sign to the chart simplex. -/
@[blueprint "ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.hypersurface_gysin_class.zero_locus_class.exponential_sequence_c1_singular_comparison.smooth_exponential_boundary_is_euler_class.hyperplane_line_positive_normalization"]
theorem hyperplaneLinePositiveNormalization
    (instCS : ChartedSpace (Fin 2 → ℝ) (Projectivization ℂ (Fin 2 → ℂ)))
    (E : Projectivization ℂ (Fin 2 → ℂ) → Type)
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
    [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace ℂ E)]
    [∀ x, FiniteDimensional ℝ (E x)]
    [FiberBundle ℂ E] [VectorBundle ℂ ℂ E] [VectorBundle ℝ ℂ E]
    (hline : ∀ x, Module.finrank ℂ (E x) = 1) :
    letI := instCS
    ∀ [IsManifold 𝓘(ℝ, Fin 2 → ℝ) ∞ (Projectivization ℂ (Fin 2 → ℂ))]
      [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ, Fin 2 → ℝ)],
    let data := (HodgeAtoms.smoothExponentialSequenceAndTransitionClass 2
      (Projectivization ℂ (Fin 2 → ℂ)) E hline).1
    let cmp := (AddEquiv.ofBijective
      (singularToConstantSheafCohomology 1 (Projectivization ℂ (Fin 2 → ℂ)) 2)
      (singularToConstantSheafCohomology_bijective 1 (Projectivization ℂ (Fin 2 → ℂ)) 2)).symm
    letI := (HodgeAtoms.TautologicalLineBundleCPn.smoothTautologicalLineBundleCPn 1
      le_rfl).2.totalSpaceTopology
    letI := (HodgeAtoms.TautologicalLineBundleCPn.smoothTautologicalLineBundleCPn 1
      le_rfl).2.toFiberBundle
    letI := (HodgeAtoms.TautologicalLineBundleCPn.smoothTautologicalLineBundleCPn 1
      le_rfl).2.toVectorBundle
    ∀ (φ : ∀ p : Projectivization ℂ (Fin 2 → ℂ), E p ≃ₗ[ℂ]
        (↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin 2 → ℂ)) ℂ p)),
      ContMDiff (𝓘(ℝ, Fin 2 → ℝ).prod 𝓘(ℝ, ℂ))
          (𝓘(ℝ, Fin 2 → ℝ).prod 𝓘(ℝ, ℂ →L[ℂ] ℂ)) ∞
          (fun z : TotalSpace ℂ E => (⟨z.1, φ z.1 z.2⟩ :
            TotalSpace (ℂ →L[ℂ] ℂ)
              (fun p : Projectivization ℂ (Fin 2 → ℂ) =>
                ↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin 2 → ℂ)) ℂ p))) →
        ContMDiff (𝓘(ℝ, Fin 2 → ℝ).prod 𝓘(ℝ, ℂ →L[ℂ] ℂ))
          (𝓘(ℝ, Fin 2 → ℝ).prod 𝓘(ℝ, ℂ)) ∞
          (fun z : TotalSpace (ℂ →L[ℂ] ℂ)
              (fun p : Projectivization ℂ (Fin 2 → ℂ) =>
                ↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin 2 → ℂ)) ℂ p) =>
            (⟨z.1, (φ z.1).symm z.2⟩ : TotalSpace ℂ E)) →
      ∀ (c : Homology ℤ (TopCat.of (Projectivization ℂ (Fin 2 → ℂ))) (2 * 1))
        (_hc : ∀ (x : Projectivization ℂ (Fin 2 → ℂ))
          (ψ : OpenPartialHomeomorph (Projectivization ℂ (Fin 2 → ℂ)) (Fin 1 → ℂ)),
          ψ ∈ IsManifold.maximalAtlas 𝓘(ℂ, Fin 1 → ℂ) ω
              (Projectivization ℂ (Fin 2 → ℂ)) → ∀ hx : x ∈ ψ.source,
            (relativeHomologyProjection ℤ (pointComplementPair x) (2 * 1)).hom c =
              HodgeAtoms.chartLocalClass 1 ψ x hx)
        (η : Cohomology ℤ (TopCat.of (Projectivization ℂ (Fin 2 → ℂ))) 2)
        (_hη : ((TopCat.of (Projectivization ℂ (Fin 2 → ℂ))).integralKronecker 2
          (((TopCat.of (Projectivization ℂ (Fin 2 → ℂ))).integralCohomologyEquiv 2).symm
            ((HodgeAtoms.cochainModelComparison ℤ (TopCat.of (Projectivization ℂ (Fin 2 → ℂ))) 2).hom η)))
          (HodgeAtoms.IntegralKronecker.homologyComparison
            (TopCat.of (Projectivization ℂ (Fin 2 → ℂ))) 2
            ((HodgeAtoms.IntegralKronecker.homologyComparison
              (TopCat.of (Projectivization ℂ (Fin 2 → ℂ))) 2).symm c)) = 1)
        (η' : (TopCat.of (Projectivization ℂ (Fin 2 → ℂ))).singularCohomology
          (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) (finrank ℝ ℂ))
        (_hη' : ((TopCat.of (Projectivization ℂ (Fin 2 → ℂ))).singularKronecker
          (R := ModuleCat.of ℤ ℤ) (M := ModuleCat.of ℤ ℤ) ℤ (finrank ℝ ℂ) η').hom
          (cast (by rw [Complex.finrank_real_complex]) c) = 1)
        (o : HodgeAtoms.OrientedRealVectorBundle (Projectivization ℂ (Fin 2 → ℂ)) ℂ E
          (Fin (finrank ℝ ℂ)))
        (_ho : ∀ (p : Projectivization ℂ (Fin 2 → ℂ)) (e : E p ≃ₗ[ℂ] ℂ),
          Orientation.map (Fin (finrank ℝ ℂ)) (e.restrictScalars ℝ) (o.toVectorBundleOrientation p) =
            Complex.basisOneI.orientation.reindex ℝ ℂ
              (finCongr Complex.finrank_real_complex.symm))
        (u : (thomPair ℂ E).singularCohomology (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ)
          (finrank ℝ ℂ))
        (hu : HodgeAtoms.IsOrientedThomClass o u),
        cmp (data.2.1 data.2.2) = η ∧
      (TauCeti.eulerClass (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) ℂ E
            (finrank ℝ ℂ)).hom u = -η' := by
  repeat' intro
  constructor
  · apply hyperplaneLinePositiveBoundaryPart
    all_goals assumption
  · apply hyperplaneLinePositiveEulerPart
    all_goals assumption
