module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Invertible
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.normalized_curve_degree.effective_divisor_chern_degree.analytic_divisor_of_effective_cartier
public import TauCeti.AlgebraicGeometry.LineBundle.Dual
import TauCeti.Topology.VectorBundle.Orientation.SectionIndex.Holomorphic
import TauCeti.Topology.VectorBundle.Orientation.Complex.Basic
import TauCeti.Topology.VectorBundle.RestrictScalars
import TauCeti.Geometry.Manifold.ModelTransport.Diffeomorph
import HodgeConjecture.Definitions.AlgebraicTopology.Singular.Cohomology
import TauCeti.AlgebraicTopology.Singular.LocalHomology.FundamentalClass
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.algebraic_line_bundle_core_is_holomorphic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.normalized_curve_degree.effective_divisor_chern_degree.pairing.kronecker_ulift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.normalized_curve_degree.effective_divisor_chern_degree.pairing.curve_orientation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.normalized_curve_degree.effective_divisor_chern_degree.pairing.section_index
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.normalized_curve_degree.effective_divisor_chern_degree.pairing.c1_geometric_euler
import HodgeAtoms.Nodes.«def».geometric_line_euler_class.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.integral_complex_fundamental_class_public.integral_complex_fundamental_class
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison
public import Mathlib.Data.Finsupp.Interval
public import TauCeti.AlgebraicTopology.Cohomology.Kronecker

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped Manifold ContDiff

attribute [local instance 10000] NormedSpace.complexToReal

namespace HodgeAtoms

/-- The first Chern class of the analytified line bundle of an effective Cartier divisor,
paired with the complex-oriented fundamental class, evaluates to the degree of its analytic
divisor. -/
@[blueprint "effective_divisor_c1_pairing"]
theorem effectiveDivisorC1Pairing
    (C : Over (Spec ↧ℂ)) [SmoothOfRelativeDimension 1 C.hom]
    [IsProjective C.hom] [ConnectedSpace C.left]
    (I : C.left.IdealSheafData) (hI : I.IsEffectiveCartierIdeal) :
    letI : SecondCountableTopology (ComplexPoint C) :=
      generalAnalyticLineBundle_finite_type_second_countable C
    let hCartier : I.IsEffectiveCartier :=
      (I.isEffectiveCartier_iff).2 (fun x => by
        obtain ⟨U, hx, g, hg, hIg⟩ := hI x
        refine ⟨U, hx, g, ?_, hIg⟩
        rw [isSMulRegular_iff_right_eq_zero_of_smul]
        intro y hy
        exact (mem_nonZeroDivisors_iff.mp hg).1 y (by simpa [smul_eq_mul] using hy))
    let D := analyticDivisorOfEffectiveCartier C I hI
    let c : AlgebraicTopology.Singular.Homology ℤ (TopCat.of (ComplexPoint C)) 2 :=
      Classical.choose (ExistsUnique.exists (integral_complex_fundamental_class 1 C))
    let X := TopCat.of (ComplexPoint C)
    let a := algebraicLineBundleFirstChernClass C 1 (hCartier.toInvertibleSheaf.dual)
    let evaluation := (X.singularKronecker ℤ 2 ((cochainModelComparison ℤ X 2).hom a)).hom c
    evaluation = TauCeti.AlgebraicGeometry.WeilDivisor.degree D.val := by
  classical
  let _ : SecondCountableTopology (ComplexPoint C) :=
    generalAnalyticLineBundle_finite_type_second_countable C
  let hCartier : I.IsEffectiveCartier :=
    (I.isEffectiveCartier_iff).2 (fun x => by
      obtain ⟨U, hx, g, hg, hIg⟩ := hI x
      refine ⟨U, hx, g, ?_, hIg⟩
      rw [isSMulRegular_iff_right_eq_zero_of_smul]
      intro y hy
      exact (mem_nonZeroDivisors_iff.mp hg).1 y (by simpa [smul_eq_mul] using hy))
  let D := analyticDivisorOfEffectiveCartier C I hI
  let c : AlgebraicTopology.Singular.Homology ℤ (TopCat.of (ComplexPoint C)) 2 :=
    Classical.choose (ExistsUnique.exists (integral_complex_fundamental_class 1 C))
  let X := TopCat.of (ComplexPoint C)
  let L := hCartier.toInvertibleSheaf.dual
  let Z := generalAnalyticLineBundle C L
  let a := algebraicLineBundleFirstChernClass C 1 L
  let e1 : (Fin 1 → ℂ) ≃L[ℂ] ℂ := ContinuousLinearEquiv.funUnique (Fin 1) ℂ ℂ
  let _ : ChartedSpace ℂ (ComplexPoint C) := e1.toHomeomorph.chartedSpaceComp (ComplexPoint C)
  let _ : ∀ x : ComplexPoint C, Module ℝ (Z.Fiber x) := fun _ => inferInstanceAs (Module ℝ ℂ)
  let _ : ∀ x : ComplexPoint C, IsScalarTower ℝ ℂ (Z.Fiber x) :=
    fun _ => inferInstanceAs (IsScalarTower ℝ ℂ ℂ)
  let _ : VectorBundle ℝ ℂ Z.Fiber := VectorBundle.restrictScalars ℝ ℂ ℂ Z.Fiber
  let _ : Z.IsContMDiff 𝓘(ℂ, Fin 1 → ℂ) ω := (algebraicLineBundleCore_isHolomorphic C L).1 1
  let o : TauCeti.VectorBundleOrientation ℂ Z.Fiber (Fin (1 + 1)) :=
    (TauCeti.VectorBundleOrientation.complex ℂ Z.Fiber).reindex
      (finCongr (by simp : 2 * Module.finrank ℂ ℂ = 1 + 1))
  let orient : ComplexPoint C → Orientation ℝ ℂ (Fin (1 + 1)) :=
    fun _ => Complex.basisOneI.orientation
  let φ : ComplexPoint C → OpenPartialHomeomorph (ComplexPoint C) ℂ :=
    fun z => (ComplexPoint.localChart C 1 z).trans
      (e1.toHomeomorph.transOpenPartialHomeomorph (OpenPartialHomeomorph.refl ℂ))
  have hF : Module.finrank ℝ ℂ = 1 + 1 := Complex.finrank_real_complex
  obtain ⟨s, hs, hZ, e, heLin, hzφ, hze, ho, hA, hdeg⟩ :=
    effectiveDivisorSectionIndex C I hI
  obtain ⟨hM, hfundRaw⟩ := complexCurve_fundamentalClass_eq_neg_tauCeti C
  let _ : IsManifold (modelWithCornersSelf ℂ ℂ) 1 (ComplexPoint C) := hM
  let oM := TauCeti.complexHomologicalOrientation (ComplexPoint C)
  have hfund :
      (TauCeti.uliftIntHomologyIso X 2).hom (oM.fundamentalClass hF) = -c :=
    hfundRaw
  have hφ :
      ∀ z (hz : s z = 0),
        (CategoryTheory.ConcreteCategory.hom
          (TauCeti.localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ))
            (⟨fun x : (φ z).source ↦ φ z x - φ z z,
              (φ z).continuousOn.domRestrict.sub continuous_const⟩ : C((φ z).source, ℂ))
            (S := {⟨z, hzφ z hz⟩}) (T := {0})
            (by
              rintro x hx
              exact Subtype.ext ((φ z).injOn x.property (hzφ z hz) (sub_eq_zero.1 hx)))
            (1 + 1)))
          (((φ z).open_source.isOpenEmbedding_subtypeVal.localOrientationEquiv
            ⟨z, hzφ z hz⟩ (1 + 1)).symm (oM z)).val =
        ((orient z).localOrientation hF).val := by
    intro z hz
    have hφ_eq : φ z = (ComplexPoint.localChart C 1 z).trans
        e1.toHomeomorph.toOpenPartialHomeomorph := by
      ext x
      · rfl
      · rfl
      · simp [φ]
    have hψ_mem : ComplexPoint.localChart C 1 z ∈
        IsManifold.maximalAtlas 𝓘(ℂ, Fin 1 → ℂ) ∞ (ComplexPoint C) :=
      IsManifold.maximalAtlas_subset_of_le le_top
        (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ, Fin 1 → ℂ)) (n := ω) z)
    let Φ : (Fin 1 → ℂ) ≃ₘ[ℂ] ℂ := e1.toDiffeomorph
    have hφ_mem : φ z ∈ IsManifold.maximalAtlas 𝓘(ℂ, ℂ) 1 (ComplexPoint C) := by
      rw [hφ_eq]
      have hmem_inf : (ComplexPoint.localChart C 1 z).trans e1.toHomeomorph.toOpenPartialHomeomorph ∈
          IsManifold.maximalAtlas 𝓘(ℂ, ℂ) ∞ (ComplexPoint C) := by
        intro chart hchart
        rw [e1.toHomeomorph.atlas_chartedSpaceComp (ComplexPoint C)] at hchart
        rcases hchart with ⟨φ₀, hφ₀, rfl⟩
        obtain ⟨h1, h2⟩ := hψ_mem φ₀ hφ₀
        constructor
        · have h := Φ.symm_trans_trans_mem_contDiffGroupoid h1
          rwa [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
            OpenPartialHomeomorph.trans_assoc,
            ← OpenPartialHomeomorph.trans_assoc (ComplexPoint.localChart C 1 z).symm]
        · have h := Φ.symm_trans_trans_mem_contDiffGroupoid h2
          rwa [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
            OpenPartialHomeomorph.trans_assoc, ← OpenPartialHomeomorph.trans_assoc φ₀.symm]
      exact IsManifold.maximalAtlas_subset_of_le (WithTop.coe_le_coe.mpr le_top) hmem_inf
    have hoMz : oM z =
        (φ z).localOrientationOfOrientedChart (hzφ z hz) Complex.orientation hF :=
      TauCeti.complexHomologicalOrientation_apply_of_mem_maximalAtlas hφ_mem (hzφ z hz)
    rw [hoMz]
    let gFun : C((φ z).source, ℂ) :=
      (ContinuousMap.ofClass (ContinuousLinearEquiv.refl ℝ ℂ).toContinuousLinearMap).comp
        ((⟨fun y : ℂ => y - φ z z, by fun_prop⟩ : C(ℂ, ℂ)).comp (φ z).sourceRestrict)
    have hpre : gFun ⁻¹' {0} ⊆ {⟨z, hzφ z hz⟩} := by
      rintro ⟨x, hx⟩ h0
      have hy0 : φ z x - φ z z = 0 := by
        simpa [gFun, Set.mem_preimage, Set.mem_singleton_iff] using h0
      exact Subtype.ext ((φ z).injOn hx (hzφ z hz) (sub_eq_zero.1 hy0))
    have hloc := OpenPartialHomeomorph.localHomologyMap_chart_localOrientationOfOrientedChart
      (φ z) (hzφ z hz) (ContinuousLinearEquiv.refl ℝ ℂ) Complex.orientation hF hF hpre
    have hmapid : Complex.orientation.map (Fin (1 + 1))
        (ContinuousLinearEquiv.refl ℝ ℂ).toLinearEquiv = Complex.orientation := by
      have hrefl : (ContinuousLinearEquiv.refl ℝ ℂ).toLinearEquiv = LinearEquiv.refl ℝ ℂ := by
        ext w; simp
      rw [hrefl, Orientation.map_refl, Equiv.refl_apply]
    rw [hmapid] at hloc
    have hfunEq :
        (⟨fun x : (φ z).source ↦ φ z x - φ z z,
          (φ z).continuousOn.domRestrict.sub continuous_const⟩ : C((φ z).source, ℂ)) = gFun := by
      ext x
      simp [gFun, OpenPartialHomeomorph.sourceRestrict_apply]
      rfl
    have hcongr := TauCeti.localHomologyMap_congr (ModuleCat.of ℤ (ULift.{0} ℤ)) hfunEq
      (S := {⟨z, hzφ z hz⟩}) (T := {0})
      (by
        rintro x hx
        exact Subtype.ext ((φ z).injOn x.property (hzφ z hz) (sub_eq_zero.1 hx)))
      (1 + 1)
    rw [hcongr]
    exact hloc
  have h_euler :
      (cochainModelComparison ℤ X 2).hom a =
        -((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.up ℕ) 2).mapIso
          (singularCochainULiftIso ℤ X).1).hom (o.eulerClass hF) := by
    exact (complexLineBundleC1_eq_geometricEuler 1 (ComplexPoint C) Z.Fiber).trans
      (geometricLineEulerClass_eq_neg_tauCetiEuler (ComplexPoint C) Z.Fiber)
  have h_kron :
      (X.singularKronecker ℤ 2
        (((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.up ℕ) 2).mapIso
          (singularCochainULiftIso ℤ X).1).hom (o.eulerClass hF))).hom
        ((TauCeti.uliftIntHomologyIso X 2).hom (oM.fundamentalClass hF)) =
      ((oM.evalFundamentalClass hF (ModuleCat.of ℤ (ULift.{0} ℤ))
        (ContinuousMap.id (ComplexPoint C))) (o.eulerClass hF)).down := by
    rw [TauCeti.HomologicalOrientation.evalFundamentalClass_apply,
      TauCeti.HomologicalOrientation.mapFundamentalClass_id]
    exact singularKronecker_ulift X 2 (o.eulerClass hF) (oM.fundamentalClass hF)
  have h_eval :=
    TauCeti.VectorBundleOrientation.evalFundamentalClass_eulerClass_eq_sum_analyticOrderNatAt
      o hF oM hs φ e orient hzφ hZ hze ho hφ hA
  change (X.singularKronecker ℤ 2 ((cochainModelComparison ℤ X 2).hom a)).hom c =
    TauCeti.AlgebraicGeometry.WeilDivisor.degree D.val
  rw [h_euler]
  let z : AlgebraicTopology.Singular.Homology ℤ X 2 :=
    (TauCeti.uliftIntHomologyIso X 2).hom (oM.fundamentalClass hF)
  have hz : z = -c := hfund
  have hc : c = -z := by
    rw [hz, neg_neg]
  have hneg₁ :
      (X.singularKronecker ℤ 2
        (-((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.up ℕ) 2).mapIso
          (singularCochainULiftIso ℤ X).1).hom (o.eulerClass hF))).hom
        c =
      (X.singularKronecker ℤ 2
        (((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.up ℕ) 2).mapIso
          (singularCochainULiftIso ℤ X).1).hom (o.eulerClass hF))).hom
        ((TauCeti.uliftIntHomologyIso X 2).hom (oM.fundamentalClass hF)) := by
    set α :=
      ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.up ℕ) 2).mapIso
        (singularCochainULiftIso ℤ X).1).hom (o.eulerClass hF)
    rw [hc]
    have hlin := LinearMap.map_neg (X.singularKronecker ℤ 2) α
    have h1 : (X.singularKronecker ℤ 2 (-α)).hom (-z) =
        (-(X.singularKronecker ℤ 2 α)).hom (-z) :=
      congrArg (fun f => f.hom (-z)) hlin
    have h2 : (-(X.singularKronecker ℤ 2 α)).hom (-z) =
        (-((X.singularKronecker ℤ 2 α).hom)) (-z) :=
      congrArg (fun g => g (-z)) (ModuleCat.hom_neg ((X.singularKronecker ℤ 2) α))
    have h3 : (-((X.singularKronecker ℤ 2 α).hom)) (-z) =
        -((X.singularKronecker ℤ 2 α).hom (-z)) :=
      LinearMap.neg_apply _ _
    have h4 : (X.singularKronecker ℤ 2 α).hom (-z) =
        -((X.singularKronecker ℤ 2 α).hom z) :=
      LinearMap.map_neg _ _
    exact (h1.trans h2).trans (h3.trans ((congrArg Neg.neg h4).trans (neg_neg _)))
  rw [hneg₁, h_kron, h_eval, hdeg]

end HodgeAtoms
