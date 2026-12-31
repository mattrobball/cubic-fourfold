module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.concept.smooth_exponential_sequence_and_transition_class
public import HodgeAtoms.Nodes.def.concept.smooth_tautological_line_bundle_cpn
public import HodgeAtoms.Nodes.def.thom_class
public import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import TauCeti.Topology.Algebra.Projectivization
public import TauCeti.Topology.VectorBundle.EulerClass
public import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class.sheaf_singular_comparison
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.hypersurface_gysin_class.zero_locus_class.exponential_sequence_c1_singular_comparison.smooth_exponential_boundary_is_euler_class.hyperplane_line_positive_normalization
import HodgeAtoms.Nodes.«def».concept.smooth_tautological_line_bundle_cpn.api
import SymplecticGeometry.Geometry.Manifold.Algebra.SMul
import TauCeti.Topology.VectorBundle.RestrictScalars
import TauCeti.Geometry.Manifold.VectorBundle.RestrictScalars
import HodgeAtoms.Nodes.def.concept.smooth_tautological_line_bundle_cpn.child1
import HodgeAtoms.Nodes.def.concept.smooth_tautological_line_bundle_cpn.child3_normalized_rep_smooth
import Mathlib.Geometry.Manifold.VectorBundle.Hom
import TauCeti.CategoryTheory.Linear.Int
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.hypersurface_gysin_class.zero_locus_class.exponential_sequence_c1_singular_comparison.smooth_exponential_boundary_is_euler_class.finite_projective_classifying_reduction.restriction
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.hypersurface_gysin_class.zero_locus_class.exponential_sequence_c1_singular_comparison.smooth_exponential_boundary_is_euler_class.smooth_boundary_pullback_naturality
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.hypersurface_gysin_class.zero_locus_class.exponential_sequence_c1_singular_comparison.smooth_exponential_boundary_is_euler_class.classifying_transfer_euler_comparison_naturality
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.hypersurface_gysin_class.zero_locus_class.exponential_sequence_c1_singular_comparison.smooth_exponential_boundary_is_euler_class.classifying_transfer_complex_oriented_thom_data
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.hypersurface_gysin_class.zero_locus_class.exponential_sequence_c1_singular_comparison.smooth_exponential_boundary_is_euler_class.transported_dual_tautological
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.hypersurface_gysin_class.zero_locus_class.exponential_sequence_c1_singular_comparison.smooth_exponential_boundary_is_euler_class.euler_invariant_continuous_equiv
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.hypersurface_gysin_class.zero_locus_class.exponential_sequence_c1_singular_comparison.smooth_exponential_boundary_is_euler_class.cmp_smooth_boundary_independence
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.sheaf_singular_comparison.comparison_public.singularToConstantSheafCohomology_bijective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.complex_chart_tau_orientation
import TauCeti.Geometry.Manifold.Projectivization.Map
import TauCeti.Geometry.Manifold.ModelTransport.Homeomorph
import TauCeti.Geometry.Manifold.ModelTransport.Diffeomorph
import TauCeti.Geometry.Manifold.ContMDiff.RestrictScalars
import Mathlib.Geometry.Manifold.VectorBundle.Pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.integral_complex_fundamental_class_public.chartLocalClass
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.integral_homology_and_kronecker_pairing_public.homologyComparison
import SymplecticGeometry.AlgebraicTopology.Cohomology.IntegralKronecker
import SymplecticGeometry.Topology.ComplexProjectiveSpace.SecondHomology
import TauCeti.AlgebraicTopology.Singular.LocalHomology.FundamentalClass
import TauCeti.Geometry.Manifold.Instances.Projectivization
import Mathlib.Geometry.Manifold.VectorBundle.Basic

@[expose] public section

open Bundle CategoryTheory TauCeti Module AlgebraicTopology.Singular
open HodgeAtoms.SheafSingular
open scoped Manifold ContDiff Topology

attribute [local instance 10000] NormedSpace.complexToReal
attribute [-instance] AlgebraicGeometry.ComplexProjectiveSpace.instTopologicalSpace
attribute [-instance] AlgebraicGeometry.ComplexProjectiveSpace.instCompactSpace

namespace HodgeAtoms

/-- Existence of the chart-positive fundamental class and its Kronecker-dual classes on `ℂℙ¹`, with both pairings equal to `1`. -/
private theorem cpnHexists : ∃ (c : Homology ℤ (TopCat.of (Projectivization ℂ (Fin 2 → ℂ))) (2 * 1))
    (η : Cohomology ℤ (TopCat.of (Projectivization ℂ (Fin 2 → ℂ))) 2)
    (η' : (TopCat.of (Projectivization ℂ (Fin 2 → ℂ))).singularCohomology
      (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) (finrank ℝ ℂ)),
    (∀ (x : Projectivization ℂ (Fin 2 → ℂ))
      (ψ' : OpenPartialHomeomorph (Projectivization ℂ (Fin 2 → ℂ)) (Fin 1 → ℂ)),
      ψ' ∈ IsManifold.maximalAtlas 𝓘(ℂ, Fin 1 → ℂ) ω
          (Projectivization ℂ (Fin 2 → ℂ)) → ∀ hx : x ∈ ψ'.source,
        (relativeHomologyProjection ℤ (pointComplementPair x) (2 * 1)).hom c =
          HodgeAtoms.chartLocalClass 1 ψ' x hx) ∧
    (((TopCat.of (Projectivization ℂ (Fin 2 → ℂ))).integralKronecker 2
      (((TopCat.of (Projectivization ℂ (Fin 2 → ℂ))).integralCohomologyEquiv 2).symm
        ((cochainModelComparison ℤ (TopCat.of (Projectivization ℂ (Fin 2 → ℂ))) 2).hom η)))
      (HodgeAtoms.IntegralKronecker.homologyComparison
        (TopCat.of (Projectivization ℂ (Fin 2 → ℂ))) 2
        ((HodgeAtoms.IntegralKronecker.homologyComparison
          (TopCat.of (Projectivization ℂ (Fin 2 → ℂ))) 2).symm c)) = 1) ∧
    (((TopCat.of (Projectivization ℂ (Fin 2 → ℂ))).singularKronecker
      (R := ModuleCat.of ℤ ℤ) (M := ModuleCat.of ℤ ℤ) ℤ (finrank ℝ ℂ) η').hom
      (cast (by rw [Complex.finrank_real_complex]) c) = 1) ∧
    cast (by rw [Complex.finrank_real_complex])
      ((cochainModelComparison ℤ (TopCat.of (Projectivization ℂ (Fin 2 → ℂ)))
        (finrank ℝ ℂ)).inv η') = η := by
  obtain ⟨hReal, oChart, hcprop⟩ :=
    complexChartTauOrientation 1 (Projectivization ℂ (Fin 2 → ℂ))
  letI := hReal
  set c : Homology ℤ (TopCat.of (Projectivization ℂ (Fin 2 → ℂ))) (2 * 1) :=
    (TauCeti.uliftIntHomologyIso (TopCat.of (Projectivization ℂ (Fin 2 → ℂ))) (2 * 1)).hom
      (oChart.fundamentalClass (Module.finrank_fin_fun ℝ)) with hcdef
  have hc : (∀ (x : Projectivization ℂ (Fin 2 → ℂ))
      (ψ' : OpenPartialHomeomorph (Projectivization ℂ (Fin 2 → ℂ)) (Fin 1 → ℂ)),
      ψ' ∈ IsManifold.maximalAtlas 𝓘(ℂ, Fin 1 → ℂ) ω
          (Projectivization ℂ (Fin 2 → ℂ)) → ∀ hx : x ∈ ψ'.source,
        (relativeHomologyProjection ℤ (pointComplementPair x) (2 * 1)).hom c =
          HodgeAtoms.chartLocalClass 1 ψ' x hx) := hcprop
  have hgenC : ∀ y : Homology ℤ (TopCat.of (Projectivization ℂ (Fin 2 → ℂ))) (2 * 1),
      ∃ d : ℤ, y = d • c := by
    intro y
    obtain ⟨d, hd⟩ := oChart.exists_eq_zsmul_fundamentalClass (Module.finrank_fin_fun ℝ)
      ((TauCeti.uliftIntHomologyIso (TopCat.of (Projectivization ℂ (Fin 2 → ℂ)))
        (2 * 1)).inv y)
    refine ⟨d, ?_⟩
    have h := congrArg (fun w => (TauCeti.uliftIntHomologyIso (TopCat.of (Projectivization ℂ (Fin 2 → ℂ))) (2 * 1)).hom w) hd
    rw [map_zsmul, ← hcdef] at h
    exact (Iso.inv_hom_id_apply _ _).symm.trans h
  have hgen : AddSubgroup.zmultiples c = ⊤ := by
    refine eq_top_iff.2 ?_
    intro y _
    obtain ⟨d, hd⟩ := hgenC y
    exact AddSubgroup.mem_zmultiples_iff.2 ⟨d, hd.symm⟩
  have hpair := Projectivization.integralKronecker_hyperplaneClass_eq_one_or_neg_one
    (V := (Fin 2 → ℂ)) (n := 1) (by rw [Module.finrank_fin_fun]) (by norm_num)
    (x := c) hgen
  set ηz : (TopCat.of (Projectivization ℂ (Fin 2 → ℂ))).singularCohomology
      (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) 2 :=
    ((TopCat.of (Projectivization ℂ (Fin 2 → ℂ))).integralCohomologyEquiv 2)
      (Projectivization.hyperplaneClass (Fin 2 → ℂ)) with hηzdef
  set η : Cohomology ℤ (TopCat.of (Projectivization ℂ (Fin 2 → ℂ))) 2 :=
    (cochainModelComparison ℤ (TopCat.of (Projectivization ℂ (Fin 2 → ℂ))) 2).inv ηz
    with hηdef
  have hηpair : ((TopCat.of (Projectivization ℂ (Fin 2 → ℂ))).integralKronecker 2
        (((TopCat.of (Projectivization ℂ (Fin 2 → ℂ))).integralCohomologyEquiv 2).symm
          ((cochainModelComparison ℤ (TopCat.of (Projectivization ℂ (Fin 2 → ℂ))) 2).hom η)))
      (HodgeAtoms.IntegralKronecker.homologyComparison
        (TopCat.of (Projectivization ℂ (Fin 2 → ℂ))) 2
        ((HodgeAtoms.IntegralKronecker.homologyComparison
          (TopCat.of (Projectivization ℂ (Fin 2 → ℂ))) 2).symm c)) =
      ((TopCat.of (Projectivization ℂ (Fin 2 → ℂ))).integralKronecker 2
        (Projectivization.hyperplaneClass (Fin 2 → ℂ))) c := by
    simp only [hηdef, Iso.inv_hom_id_apply, hηzdef, LinearEquiv.symm_apply_apply,
      AddEquiv.apply_symm_apply]
  have hsing2 : ∀ (a : (TopCat.of (Projectivization ℂ (Fin 2 → ℂ))).integralCohomology 2),
      (((TopCat.of (Projectivization ℂ (Fin 2 → ℂ))).singularKronecker
          (R := ModuleCat.of ℤ ℤ) (M := ModuleCat.of ℤ ℤ) ℤ 2
          (((TopCat.of (Projectivization ℂ (Fin 2 → ℂ))).integralCohomologyEquiv 2) a)).hom c) =
      (((TopCat.of (Projectivization ℂ (Fin 2 → ℂ))).integralKronecker 2 a) c) := by
    intro a
    convert (TopCat.integralKronecker_apply (TopCat.of (Projectivization ℂ (Fin 2 → ℂ))) 2 a c).symm using 2 <;> congr <;>
      exact Subsingleton.elim _ _
  have hcastK : ∀ {i j : ℕ} (h : i = j)
      (α : (TopCat.of (Projectivization ℂ (Fin 2 → ℂ))).singularCohomology
        (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) i)
      (x : Homology ℤ (TopCat.of (Projectivization ℂ (Fin 2 → ℂ))) i),
      (((TopCat.of (Projectivization ℂ (Fin 2 → ℂ))).singularKronecker
        (R := ModuleCat.of ℤ ℤ) (M := ModuleCat.of ℤ ℤ) ℤ j
        (cast (congrArg (fun k => ↥((TopCat.of (Projectivization ℂ (Fin 2 → ℂ))).singularCohomology
          (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) k)) h) α)).hom
        (cast (congrArg (fun k => ↥(Homology ℤ (TopCat.of (Projectivization ℂ (Fin 2 → ℂ))) k)) h)
          x)) =
      (((TopCat.of (Projectivization ℂ (Fin 2 → ℂ))).singularKronecker
        (R := ModuleCat.of ℤ ℤ) (M := ModuleCat.of ℤ ℤ) ℤ i α).hom x) := by
    intro i j h α x
    cases h
    exact rfl
  have hcastInv : ∀ {i j : ℕ} (h : i = j)
      (a : (TopCat.of (Projectivization ℂ (Fin 2 → ℂ))).singularCohomology
        (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) i),
      (cochainModelComparison ℤ (TopCat.of (Projectivization ℂ (Fin 2 → ℂ))) j).inv
          (cast (congrArg (fun k => ↥((TopCat.of (Projectivization ℂ (Fin 2 → ℂ))).singularCohomology
            (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) k)) h) a) =
        cast (congrArg (fun k => ↥(Cohomology ℤ (TopCat.of (Projectivization ℂ (Fin 2 → ℂ))) k)) h)
          ((cochainModelComparison ℤ (TopCat.of (Projectivization ℂ (Fin 2 → ℂ))) i).inv a) := by
    intro i j h a
    cases h
    exact rfl
  have hcastcast : ∀ {i j : ℕ} (h : i = j)
      (x : Cohomology ℤ (TopCat.of (Projectivization ℂ (Fin 2 → ℂ))) i),
      cast (congrArg (fun k => ↥(Cohomology ℤ (TopCat.of (Projectivization ℂ (Fin 2 → ℂ))) k)) h.symm)
          (cast (congrArg (fun k => ↥(Cohomology ℤ (TopCat.of (Projectivization ℂ (Fin 2 → ℂ))) k)) h)
            x) = x := by
    intro i j h x
    cases h
    exact rfl
  rcases hpair with hp | hp
  · refine ⟨c, η, cast (congrArg (fun k => ↥((TopCat.of (Projectivization ℂ (Fin 2 → ℂ))).singularCohomology
        (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) k))
        (Complex.finrank_real_complex).symm) ηz, hc, ?_, ?_, ?_⟩
    · rw [hηpair]
      exact hp
    · rw [hcastK (Complex.finrank_real_complex).symm]
      exact (hsing2 _).trans hp
    · have h1 := hcastInv (Complex.finrank_real_complex).symm ηz
      have h2 := hcastcast (Complex.finrank_real_complex).symm
        ((cochainModelComparison ℤ (TopCat.of (Projectivization ℂ (Fin 2 → ℂ))) 2).inv ηz)
      rw [hηdef]
      exact (congrArg _ h1).trans h2
  · refine ⟨c, -η, cast (congrArg (fun k => ↥((TopCat.of (Projectivization ℂ (Fin 2 → ℂ))).singularCohomology
        (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) k))
        (Complex.finrank_real_complex).symm) (-ηz), hc, ?_, ?_, ?_⟩
    · have hp' : (((TopCat.of (Projectivization ℂ (Fin 2 → ℂ))).integralKronecker 2)
          (Projectivization.hyperplaneClass (Fin 2 → ℂ))) c = -1 := hp
      simp only [map_neg, Pi.neg_apply, LinearMap.neg_apply]
      rw [hηpair, hp', neg_neg]
    · rw [hcastK (Complex.finrank_real_complex).symm]
      have hp' : (((TopCat.of (Projectivization ℂ (Fin 2 → ℂ))).integralKronecker 2)
          (Projectivization.hyperplaneClass (Fin 2 → ℂ))) c = -1 := hp
      have h3 : (((TopCat.of (Projectivization ℂ (Fin 2 → ℂ))).singularKronecker
            (R := ModuleCat.of ℤ ℤ) (M := ModuleCat.of ℤ ℤ) ℤ 2 (-ηz)).hom) c =
          -(((TopCat.of (Projectivization ℂ (Fin 2 → ℂ))).singularKronecker
            (R := ModuleCat.of ℤ ℤ) (M := ModuleCat.of ℤ ℤ) ℤ 2 ηz).hom) c := by
        simp only [map_neg, ModuleCat.hom_neg, LinearMap.neg_apply]
      rw [h3, hηzdef, hsing2, hp', neg_neg]
    · have h1 := hcastInv (Complex.finrank_real_complex).symm (-ηz)
      have h2 := hcastcast (Complex.finrank_real_complex).symm
        ((cochainModelComparison ℤ (TopCat.of (Projectivization ℂ (Fin 2 → ℂ))) 2).inv (-ηz))
      have hneg2 : ((cochainModelComparison ℤ (TopCat.of (Projectivization ℂ (Fin 2 → ℂ))) 2).inv) (-ηz) =
          -(((cochainModelComparison ℤ (TopCat.of (Projectivization ℂ (Fin 2 → ℂ))) 2).inv) ηz) :=
        map_neg _ _
      rw [hneg2] at h1
      rw [hneg2] at h2
      rw [hηdef]
      exact (congrArg _ h1).trans h2

/-- On `ℂℙ^m`, the preferred trivialization of the dual tautological bundle at a point of an affine chart reads by composition with the normalized representative functional. -/
private theorem cpnDualTriv (m : ℕ) (hm : 1 ≤ m) (p0 : Projectivization ℂ (Fin (m + 1) → ℂ)) :
    letI := (HodgeAtoms.TautologicalLineBundleCPn.smoothTautologicalLineBundleCPn m
      hm).2.totalSpaceTopology
    letI := (HodgeAtoms.TautologicalLineBundleCPn.smoothTautologicalLineBundleCPn m
      hm).2.toFiberBundle
    ∃ i : Fin (m + 1), p0 ∈ Projectivization.affineOpen i ∧
      ∀ (p : Projectivization ℂ (Fin (m + 1) → ℂ))
        (α : ↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin (m + 1) → ℂ)) ℂ p),
        p ∈ Projectivization.affineOpen i →
        (trivializationAt (ℂ →L[ℂ] ℂ)
          (fun p : Projectivization ℂ (Fin (m + 1) → ℂ) =>
            ↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin (m + 1) → ℂ)) ℂ p)
          p0 ⟨p, α⟩).2 =
        α.comp ((ContinuousLinearMap.id ℂ ℂ).smulRight
          (⟨Projectivization.normalizedRep (LinearMap.proj i) p,
            Projectivization.normalizedRep_mem_submodule _ _⟩ :
            ↥p.submodule)) := by
  letI := (HodgeAtoms.TautologicalLineBundleCPn.smoothTautologicalLineBundleCPn m
    hm).2.totalSpaceTopology
  letI := (HodgeAtoms.TautologicalLineBundleCPn.smoothTautologicalLineBundleCPn m
    hm).2.toFiberBundle
  letI := (HodgeAtoms.TautologicalLineBundleCPn.smoothTautologicalLineBundleCPn m
    hm).2.toVectorBundle
  letI := (HodgeAtoms.TautologicalLineBundleCPn.tautologicalPrebundleCPn m).totalSpaceTopology
  letI := (HodgeAtoms.TautologicalLineBundleCPn.tautologicalPrebundleCPn m).toFiberBundle
  letI := (HodgeAtoms.TautologicalLineBundleCPn.tautologicalPrebundleCPn m).toVectorBundle
  set i₁ := (Projectivization.exists_mem_affineOpen p0).choose with hi₁def
  have hi₁ : p0 ∈ Projectivization.affineOpen i₁ :=
    (Projectivization.exists_mem_affineOpen p0).choose_spec
  have hsymmL : ∀ (p : Projectivization ℂ (Fin (m + 1) → ℂ)) (c : ℂ),
      p ∈ Projectivization.affineOpen i₁ →
      (trivializationAt ℂ (fun p : Projectivization ℂ (Fin (m + 1) → ℂ) =>
          ↥p.submodule) p0).symmL ℂ p c =
        c • (⟨Projectivization.normalizedRep (LinearMap.proj i₁) p,
          Projectivization.normalizedRep_mem_submodule _ _⟩ :
          ↥p.submodule) := by
    intro p c hp
    rw [Bundle.Trivialization.symmL_apply _ hp]
    have h1 : (trivializationAt ℂ (fun p : Projectivization ℂ (Fin (m + 1) → ℂ) =>
          ↥p.submodule) p0).symm p c =
        (⟨c • ((p.rep i₁)⁻¹ • p.rep), Submodule.smul_mem _ _
          (by
            rw [Projectivization.submodule_eq]
            exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))⟩ :
          ↥p.submodule) := by
      rw [Bundle.Trivialization.symm_apply _ hp]
      exact rfl
    rw [h1]
    apply Subtype.ext
    simp [Projectivization.normalizedRep_def]
  refine ⟨i₁, hi₁, ?_⟩
  intro p α hp
  have h1 : (trivializationAt (ℂ →L[ℂ] ℂ)
        (fun p : Projectivization ℂ (Fin (m + 1) → ℂ) =>
          ↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin (m + 1) → ℂ)) ℂ p)
        p0 ⟨p, α⟩).2 =
      α.comp ((trivializationAt ℂ
        (fun p : Projectivization ℂ (Fin (m + 1) → ℂ) => ↥p.submodule) p0).symmL ℂ p) :=
    HodgeAtoms.TautologicalLineBundleCPn.smoothTautologicalLineBundleCPn_snd_trivializationAt_apply
      m hm p0 p α
  rw [h1]
  apply ContinuousLinearMap.ext
  intro c
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.id_apply, one_smul]
  rw [hsymmL p c hp]

/-- Real charts on `ℂℙ¹`, packaged so the atlas is not unfolded while checking the
bundle structure. -/
@[irreducible]
private noncomputable def cpnChart
    (Φ1 : (Fin 1 → ℂ) ≃ₘ^∞⟮𝓘(ℝ, Fin 1 → ℂ), 𝓘(ℝ, Fin (2 * 1) → ℝ)⟯ (Fin (2 * 1) → ℝ)) :
    ChartedSpace (Fin (2 * 1) → ℝ) (Projectivization ℂ (Fin 2 → ℂ)) :=
  Φ1.toHomeomorph.chartedSpaceComp (Projectivization ℂ (Fin 2 → ℂ))

/-- Normalized representative coordinates on `ℂℙ¹` are smooth for the real charted structure transported from the complex charts. -/
private theorem cpnNormalizedRepSmooth
    (Φ1 : (Fin 1 → ℂ) ≃ₘ^∞⟮𝓘(ℝ, Fin 1 → ℂ), 𝓘(ℝ, Fin (2 * 1) → ℝ)⟯ (Fin (2 * 1) → ℝ)) :
    letI : ChartedSpace (Fin (2 * 1) → ℝ) (Projectivization ℂ (Fin 2 → ℂ)) :=
      cpnChart Φ1
    ∀ (i₁ j' : Fin 2) (p0 : Projectivization ℂ (Fin 2 → ℂ)),
      p0 ∈ Projectivization.affineOpen i₁ →
      ContMDiffAt 𝓘(ℝ, Fin (2 * 1) → ℝ) 𝓘(ℝ, ℂ) ∞
        (fun p => (Projectivization.normalizedRep (LinearMap.proj i₁) p) j') p0 := by
  delta cpnChart
  intro i₁ j' p0 hp0
  letI : ChartedSpace (Fin 1 → ℂ) (Projectivization ℂ (Fin 2 → ℂ)) :=
    Projectivization.instChartedSpace
  letI : ChartedSpace (Fin (2 * 1) → ℝ) (Projectivization ℂ (Fin 2 → ℂ)) :=
    Φ1.toHomeomorph.chartedSpaceComp (Projectivization ℂ (Fin 2 → ℂ))
  have h1 : ContMDiffOn 𝓘(ℂ, Fin 1 → ℂ) 𝓘(ℂ, Fin 2 → ℂ) ω
      (fun p : Projectivization ℂ (Fin 2 → ℂ) =>
        Projectivization.normalizedRep (LinearMap.proj i₁) p)
      (Projectivization.affineOpen i₁) :=
    HodgeAtoms.TautologicalLineBundleCPn.tautologicalPrebundleCPn_normalizedRep_contMDiffOn
      1 i₁
  have h2 : ContMDiffOn 𝓘(ℂ, Fin 1 → ℂ) 𝓘(ℂ, ℂ) ω
      (fun p : Projectivization ℂ (Fin 2 → ℂ) =>
        (Projectivization.normalizedRep (LinearMap.proj i₁) p) j')
      (Projectivization.affineOpen i₁) :=
    (ContinuousLinearMap.proj j').contDiff.contMDiff.comp_contMDiffOn h1
  have h3 : ContMDiffAt 𝓘(ℝ, Fin 1 → ℂ) 𝓘(ℝ, ℂ) ∞
      (fun p : Projectivization ℂ (Fin 2 → ℂ) =>
        (Projectivization.normalizedRep (LinearMap.proj i₁) p) j') p0 := by
    have h4 := (((h2 p0 hp0).restrictScalars ℝ).of_le (m := ∞) le_top).contMDiffAt
      ((Projectivization.isOpen_affineOpen i₁).mem_nhds hp0)
    simpa only [modelWithCornersSelf_restrictScalars] using h4
  have h3' : ContMDiffAt (𝓘(ℝ, Fin 1 → ℂ)) 𝓘(ℝ, ℂ) ∞
      (fun p => (Projectivization.normalizedRep (LinearMap.proj i₁) p) j')
      ((Diffeomorph.chartedSpaceCompDiffeomorph Φ1 (Projectivization ℂ (Fin 2 → ℂ))) p0) := by
    simpa only [Diffeomorph.coe_chartedSpaceCompDiffeomorph, id_eq] using h3
  simpa only [Diffeomorph.coe_chartedSpaceCompDiffeomorph, id_eq, Function.comp_id] using
    ((Diffeomorph.chartedSpaceCompDiffeomorph Φ1
      (Projectivization ℂ (Fin 2 → ℂ))).contMDiffAt_comp_diffeomorph_iff (le_refl ∞)).2 h3'

/-- The linear equivalence of tautological lines induced by an injective linear map
between the ambient spaces. -/
private noncomputable def cpnWp {n : ℕ} (v : (Fin 2 → ℂ) →ₗ[ℂ] (Fin (n + 1) → ℂ)) (hv : Function.Injective v)
    (p : Projectivization ℂ (Fin 2 → ℂ)) :
    ↥p.submodule ≃ₗ[ℂ] ↥(Projectivization.map v hv p).submodule :=
  (Submodule.equivMapOfInjective v hv p.submodule).trans
    (LinearEquiv.ofEq _ _ (Projectivization.submodule_map v hv p).symm)

/-- The identification of dual tautological fibres induced by an injective linear map,
by precomposition. -/
private noncomputable def cpnKappa {n : ℕ} (v : (Fin 2 → ℂ) →ₗ[ℂ] (Fin (n + 1) → ℂ)) (hv : Function.Injective v)
    (p : Projectivization ℂ (Fin 2 → ℂ)) :
    (↥(Projectivization.map v hv p).submodule →L[ℂ]
      Bundle.Trivial (Projectivization ℂ (Fin (n + 1) → ℂ)) ℂ (Projectivization.map v hv p)) ≃ₗ[ℂ]
    (↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin 2 → ℂ)) ℂ p) :=
  { toFun := fun α => α.comp (cpnWp v hv p).toContinuousLinearEquiv.toContinuousLinearMap
    invFun := fun β => β.comp (cpnWp v hv p).toContinuousLinearEquiv.symm.toContinuousLinearMap
    map_add' := fun α β => ContinuousLinearMap.add_comp α β _
    map_smul' := fun a α => ContinuousLinearMap.smul_comp a α _
    left_inv := fun α => by
      apply ContinuousLinearMap.ext
      intro w
      have hφ : (cpnWp v hv p).toContinuousLinearEquiv.toContinuousLinearMap.comp
          (cpnWp v hv p).toContinuousLinearEquiv.symm.toContinuousLinearMap =
          ContinuousLinearMap.id ℂ (↥(Projectivization.map v hv p).submodule) := by
        apply ContinuousLinearMap.ext
        intro w'
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
          ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearMap.id_apply]
      exact DFunLike.congr_fun
        ((ContinuousLinearMap.comp_assoc α _ _).trans
          ((congrArg (fun ψ => α.comp ψ) hφ).trans (ContinuousLinearMap.comp_id α))) w
    right_inv := fun β => by
      apply ContinuousLinearMap.ext
      intro w
      have hφ : (cpnWp v hv p).toContinuousLinearEquiv.symm.toContinuousLinearMap.comp
          (cpnWp v hv p).toContinuousLinearEquiv.toContinuousLinearMap =
          ContinuousLinearMap.id ℂ (↥p.submodule) := by
        apply ContinuousLinearMap.ext
        intro w'
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
          ContinuousLinearEquiv.symm_apply_apply, ContinuousLinearMap.id_apply]
      exact DFunLike.congr_fun
        ((ContinuousLinearMap.comp_assoc β _ _).trans
          ((congrArg (fun ψ => β.comp ψ) hφ).trans (ContinuousLinearMap.comp_id β))) w
  }

/-- The forward kappa map along the standard inclusion is smooth for the transported real structures. -/
private theorem cpnKappaFwd {n : ℕ} (hn : 1 ≤ n) (htwo : 2 ≤ n + 1)
    (Φ1 : (Fin 1 → ℂ) ≃ₘ^∞⟮𝓘(ℝ, Fin 1 → ℂ), 𝓘(ℝ, Fin (2 * 1) → ℝ)⟯ (Fin (2 * 1) → ℝ))
    (Φn : (Fin n → ℂ) ≃ₘ^∞⟮𝓘(ℝ, Fin n → ℂ), 𝓘(ℝ, Fin (2 * n) → ℝ)⟯ (Fin (2 * n) → ℝ)) :
    letI := cpnChart Φ1
    letI := Φn.toHomeomorph.chartedSpaceComp (Projectivization ℂ (Fin (n + 1) → ℂ))
    letI := (HodgeAtoms.TautologicalLineBundleCPn.smoothTautologicalLineBundleCPn 1
      le_rfl).2.totalSpaceTopology
    letI := (HodgeAtoms.TautologicalLineBundleCPn.smoothTautologicalLineBundleCPn 1
      le_rfl).2.toFiberBundle
    letI := (HodgeAtoms.TautologicalLineBundleCPn.smoothTautologicalLineBundleCPn 1
      le_rfl).2.toVectorBundle
    ∀ (hVecR1 : VectorBundle ℝ (ℂ →L[ℂ] ℂ)
        (fun p : Projectivization ℂ (Fin 2 → ℂ) =>
          ↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin 2 → ℂ)) ℂ p))
      (hVB1 : ContMDiffVectorBundle ∞ (ℂ →L[ℂ] ℂ)
        (fun p : Projectivization ℂ (Fin 2 → ℂ) =>
          ↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin 2 → ℂ)) ℂ p)
        𝓘(ℝ, Fin (2 * 1) → ℝ))
      [IsManifold 𝓘(ℝ, Fin (2 * 1) → ℝ) ∞ (Projectivization ℂ (Fin 2 → ℂ))]
      [IsManifold 𝓘(ℝ, Fin (2 * n) → ℝ) ∞ (Projectivization ℂ (Fin (n + 1) → ℂ))]
      [TopologicalSpace (TotalSpace ℂ (fun p : Projectivization ℂ (Fin (n + 1) → ℂ) =>
          ↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin (n + 1) → ℂ)) ℂ p))]
      [FiberBundle ℂ (fun p : Projectivization ℂ (Fin (n + 1) → ℂ) =>
          ↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin (n + 1) → ℂ)) ℂ p)]
      [VectorBundle ℂ ℂ (fun p : Projectivization ℂ (Fin (n + 1) → ℂ) =>
          ↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin (n + 1) → ℂ)) ℂ p)]
      [VectorBundle ℝ ℂ (fun p : Projectivization ℂ (Fin (n + 1) → ℂ) =>
          ↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin (n + 1) → ℂ)) ℂ p)]
      [ContMDiffVectorBundle ∞ ℂ (fun p : Projectivization ℂ (Fin (n + 1) → ℂ) =>
          ↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin (n + 1) → ℂ)) ℂ p)
        𝓘(ℝ, Fin (2 * n) → ℝ)],
    letI := (HodgeAtoms.TautologicalLineBundleCPn.smoothTautologicalLineBundleCPn n
      hn).2.totalSpaceTopology
    letI := (HodgeAtoms.TautologicalLineBundleCPn.smoothTautologicalLineBundleCPn n
      hn).2.toFiberBundle
    let v : (Fin 2 → ℂ) →ₗ[ℂ] (Fin (n + 1) → ℂ) :=
      Function.ExtendByZero.linearMap ℂ ℂ (Fin.castLE htwo)
    let hv : Function.Injective v := Function.extend_injective (Fin.castLE_injective htwo) 0
    let j : Projectivization ℂ (Fin 2 → ℂ) → Projectivization ℂ (Fin (n + 1) → ℂ) :=
      Projectivization.map v hv
    ∀ (hjSc : ContMDiff 𝓘(ℝ, Fin (2 * 1) → ℝ) 𝓘(ℝ, Fin (2 * n) → ℝ) ∞ j)
      (hjcont : Continuous j),
    let jf : ContMDiffMap 𝓘(ℝ, Fin (2 * 1) → ℝ) 𝓘(ℝ, Fin (2 * n) → ℝ)
        (Projectivization ℂ (Fin 2 → ℂ)) (Projectivization ℂ (Fin (n + 1) → ℂ)) ∞ := ⟨j, hjSc⟩
    letI : ∀ p, Module ℝ ((jf *ᵖ (fun p : Projectivization ℂ (Fin (n + 1) → ℂ) =>
          ↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin (n + 1) → ℂ)) ℂ p)) p) :=
      fun p => Module.complexToReal _
    letI : VectorBundle ℝ ℂ (jf *ᵖ (fun p : Projectivization ℂ (Fin (n + 1) → ℂ) =>
          ↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin (n + 1) → ℂ)) ℂ p)) :=
      VectorBundle.pullback ℝ jf
    letI : FiberBundle ℂ (jf *ᵖ (fun p : Projectivization ℂ (Fin (n + 1) → ℂ) =>
          ↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin (n + 1) → ℂ)) ℂ p)) :=
      FiberBundle.pullback _
    letI : ContMDiffVectorBundle ∞ ℂ (jf *ᵖ (fun p : Projectivization ℂ (Fin (n + 1) → ℂ) =>
          ↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin (n + 1) → ℂ)) ℂ p))
        𝓘(ℝ, Fin (2 * 1) → ℝ) :=
      ContMDiffVectorBundle.pullback ℂ (fun p : Projectivization ℂ (Fin (n + 1) → ℂ) =>
          ↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin (n + 1) → ℂ)) ℂ p)
        𝓘(ℝ, Fin (2 * 1) → ℝ) jf
    ∀ (hTrivn : ∀ (p0 : Projectivization ℂ (Fin (n + 1) → ℂ))
        (z : TotalSpace ℂ (fun p : Projectivization ℂ (Fin (n + 1) → ℂ) =>
          ↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin (n + 1) → ℂ)) ℂ p)),
        (trivializationAt ℂ (fun p : Projectivization ℂ (Fin (n + 1) → ℂ) =>
            ↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin (n + 1) → ℂ)) ℂ p)
          p0 z).2 =
          ((trivializationAt (ℂ →L[ℂ] ℂ) (fun p : Projectivization ℂ (Fin (n + 1) → ℂ) =>
            ↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin (n + 1) → ℂ)) ℂ p)
            p0 ⟨z.1, z.2⟩).2) 1),
        ContMDiff (𝓘(ℝ, Fin (2 * 1) → ℝ).prod 𝓘(ℝ, ℂ))
        (𝓘(ℝ, Fin (2 * 1) → ℝ).prod 𝓘(ℝ, ℂ →L[ℂ] ℂ)) ∞
        (fun z : TotalSpace ℂ (jf *ᵖ (fun p : Projectivization ℂ (Fin (n + 1) → ℂ) => ↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin (n + 1) → ℂ)) ℂ p)) =>
          (⟨z.1, cpnKappa v hv z.1 z.2⟩ : TotalSpace (ℂ →L[ℂ] ℂ)
            (fun p : Projectivization ℂ (Fin 2 → ℂ) =>
              ↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin 2 → ℂ)) ℂ p))) := by
  intro hVecR1 hVB1 _ _ _ _ _ _ _ v hv j hjSc hjcont jf hTrivn
  letI := hVecR1
  letI := hVB1
  letI := cpnChart Φ1
  letI := Φn.toHomeomorph.chartedSpaceComp (Projectivization ℂ (Fin (n + 1) → ℂ))
  letI := (HodgeAtoms.TautologicalLineBundleCPn.smoothTautologicalLineBundleCPn n
    hn).2.totalSpaceTopology
  letI := (HodgeAtoms.TautologicalLineBundleCPn.smoothTautologicalLineBundleCPn n
    hn).2.toFiberBundle
  letI : ∀ p, Module ℝ ((jf *ᵖ (fun p : Projectivization ℂ (Fin (n + 1) → ℂ) =>
        ↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin (n + 1) → ℂ)) ℂ p)) p) :=
    fun p => Module.complexToReal _
  letI : VectorBundle ℝ ℂ (jf *ᵖ (fun p : Projectivization ℂ (Fin (n + 1) → ℂ) =>
        ↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin (n + 1) → ℂ)) ℂ p)) :=
    VectorBundle.pullback ℝ jf
  letI : FiberBundle ℂ (jf *ᵖ (fun p : Projectivization ℂ (Fin (n + 1) → ℂ) =>
        ↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin (n + 1) → ℂ)) ℂ p)) :=
    FiberBundle.pullback _
  letI : ContMDiffVectorBundle ∞ ℂ (jf *ᵖ (fun p : Projectivization ℂ (Fin (n + 1) → ℂ) =>
        ↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin (n + 1) → ℂ)) ℂ p))
      𝓘(ℝ, Fin (2 * 1) → ℝ) :=
    ContMDiffVectorBundle.pullback ℂ (fun p : Projectivization ℂ (Fin (n + 1) → ℂ) =>
        ↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin (n + 1) → ℂ)) ℂ p)
      𝓘(ℝ, Fin (2 * 1) → ℝ) jf
  letI := (HodgeAtoms.TautologicalLineBundleCPn.smoothTautologicalLineBundleCPn 1
    le_rfl).2.totalSpaceTopology
  letI := (HodgeAtoms.TautologicalLineBundleCPn.smoothTautologicalLineBundleCPn 1
    le_rfl).2.toFiberBundle
  letI := (HodgeAtoms.TautologicalLineBundleCPn.smoothTautologicalLineBundleCPn 1
    le_rfl).2.toVectorBundle
  intro z₀
  rw [Bundle.contMDiffAt_totalSpace_iff]
  refine ⟨contMDiffAt_proj _, ?_⟩
  obtain ⟨i₁, hi₁, hform1⟩ := cpnDualTriv 1 le_rfl z₀.proj
  obtain ⟨in', hin', hformn⟩ := cpnDualTriv n hn (j z₀.proj)
  have hmem : ∀ p : Projectivization ℂ (Fin 2 → ℂ),
      (j p).rep ∈ Submodule.map v p.submodule := by
    intro p
    rw [← Projectivization.submodule_map, Projectivization.submodule_eq]
    exact Submodule.mem_span_singleton_self _
  have hin'lt : in'.1 < 2 := by
    by_contra hlt
    push_neg at hlt
    obtain ⟨w, hw, hvw⟩ := Submodule.mem_map.1 (hmem z₀.proj)
    have hcoord : (j z₀.proj).rep in' = 0 := by
      rw [← hvw]
      show (Function.ExtendByZero.linearMap ℂ ℂ (Fin.castLE htwo) w) in' = 0
      simp only [Function.ExtendByZero.linearMap_apply, Pi.zero_apply]
      rw [Function.extend_apply' _ _ _ (fun h => by
        obtain ⟨i, hi⟩ := h
        have h2 : in'.1 = i.1 := (congrArg Fin.val hi).symm
        have h3 := i.isLt
        omega)]
      simp only [Pi.zero_apply]
    exact (Projectivization.mem_affineOpen_iff in' (j z₀.proj)).1 hin' hcoord
  set j' : Fin 2 := ⟨in'.1, hin'lt⟩ with hj'def
  have hin'eq : in' = Fin.castLE htwo j' := Fin.ext rfl
  have hsAt : ContMDiffAt 𝓘(ℝ, Fin (2 * 1) → ℝ) 𝓘(ℝ, ℂ) ∞
      (fun p => (Projectivization.normalizedRep (LinearMap.proj i₁) p) j') z₀.proj :=
    (cpnNormalizedRepSmooth Φ1) i₁ j' z₀.proj hi₁
  have hsmulC : ContDiff ℂ ∞ (fun p : ℂ × (ℂ →L[ℂ] ℂ) => p.1 • p.2) := contDiff_smul
  letI : ContMDiffSMul 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ →L[ℂ] ℂ) ∞ ℂ (ℂ →L[ℂ] ℂ) :=
    ContMDiffSMul.restrictScalars ℝ (𝕜' := ℂ) inferInstance
  have hsm : ContMDiffAt (𝓘(ℝ, Fin (2 * 1) → ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ →L[ℂ] ℂ) ∞
      (fun z : TotalSpace ℂ (jf *ᵖ (fun p : Projectivization ℂ (Fin (n + 1) → ℂ) => ↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin (n + 1) → ℂ)) ℂ p)) =>
        (fun p => (Projectivization.normalizedRep (LinearMap.proj i₁) p) j') z.1 •
          ((trivializationAt ℂ (jf *ᵖ (fun p : Projectivization ℂ (Fin (n + 1) → ℂ) => ↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin (n + 1) → ℂ)) ℂ p)) z₀.proj z).2 •
            ContinuousLinearMap.id ℂ ℂ)) z₀ :=
    ((hsAt.comp z₀ (contMDiffAt_proj (IB := 𝓘(ℝ, Fin (2 * 1) → ℝ)) (n := ∞) _)).smul
      (((Bundle.contMDiffAt_totalSpace_iff.mp contMDiffAt_id).2).smul
        contMDiffAt_const))
  refine hsm.congr_of_eventuallyEq ?_
  have hnbhd : ∀ᶠ z in 𝓝 z₀, z.1 ∈ Projectivization.affineOpen i₁ ∧
      j z.1 ∈ Projectivization.affineOpen in' := by
    have hopen : IsOpen (Projectivization.affineOpen i₁ ∩
        (j ⁻¹' Projectivization.affineOpen in')) :=
      (Projectivization.isOpen_affineOpen i₁).inter
        ((Projectivization.isOpen_affineOpen in').preimage hjcont)
    exact (contMDiffAt_proj (IB := 𝓘(ℝ, Fin (2 * 1) → ℝ)) (n := ∞) _).continuousAt.preimage_mem_nhds
      (hopen.mem_nhds ⟨hi₁, hin'⟩)
  filter_upwards [hnbhd] with z hz
  have ha : (trivializationAt ℂ (jf *ᵖ (fun p : Projectivization ℂ (Fin (n + 1) → ℂ) => ↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin (n + 1) → ℂ)) ℂ p)) z₀.proj z).2 =
      @DFunLike.coe (↥(j z.1).submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin (n + 1) → ℂ)) ℂ (j z.1)) _ _ _ z.2 (⟨Projectivization.normalizedRep (LinearMap.proj in') (j z.1),
        Projectivization.normalizedRep_mem_submodule _ _⟩ :
        ↥(j z.1).submodule) := by
    have htriv : trivializationAt ℂ (jf *ᵖ (fun p : Projectivization ℂ (Fin (n + 1) → ℂ) => ↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin (n + 1) → ℂ)) ℂ p)) z₀.proj =
        (trivializationAt ℂ (fun p : Projectivization ℂ (Fin (n + 1) → ℂ) => ↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin (n + 1) → ℂ)) ℂ p) (j z₀.proj)).pullback jf :=
      FiberBundle.pullback_trivializationAt' jf z₀.proj
    rw [htriv, Bundle.Trivialization.pullback_apply]
    change (trivializationAt ℂ (fun p : Projectivization ℂ (Fin (n + 1) → ℂ) => ↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin (n + 1) → ℂ)) ℂ p) (j z₀.proj) ⟨j z.1, z.2⟩).2 = _
    rw [hTrivn (j z₀.proj) ⟨j z.1, z.2⟩, hformn (j z.1) z.2 hz.2]
    let α : ↥(j z.proj).submodule →L[ℂ]
        Bundle.Trivial (Projectivization ℂ (Fin (n + 1) → ℂ)) ℂ (j z.proj) := z.2
    show α (((ContinuousLinearMap.id ℂ ℂ).smulRight
          (⟨Projectivization.normalizedRep (LinearMap.proj in') (j z.1),
            Projectivization.normalizedRep_mem_submodule _ _⟩ : ↥(j z.1).submodule)) 1) =
      α ⟨Projectivization.normalizedRep (LinearMap.proj in') (j z.1),
          Projectivization.normalizedRep_mem_submodule _ _⟩
    rw [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, one_smul]
  have hrepEq : ∀ (p : Projectivization ℂ (Fin 2 → ℂ)),
      p ∈ Projectivization.affineOpen i₁ → j p ∈ Projectivization.affineOpen in' →
      (cpnWp v hv) p (⟨Projectivization.normalizedRep (LinearMap.proj i₁) p,
          Projectivization.normalizedRep_mem_submodule _ _⟩ :
          ↥p.submodule) =
        ((Projectivization.normalizedRep (LinearMap.proj i₁) p) j') •
          (⟨Projectivization.normalizedRep (LinearMap.proj in') (j p),
            Projectivization.normalizedRep_mem_submodule _ _⟩ :
            ↥(j p).submodule) := by
    intro p hp hpj
    have hmem' : v p.rep ∈ (j p).submodule := by
      rw [Projectivization.submodule_map]
      exact Submodule.mem_map.2 ⟨p.rep, by rw [Projectivization.submodule_eq]; exact Submodule.mem_span_singleton_self _, rfl⟩
    obtain ⟨lam, hlam⟩ := Submodule.mem_span_singleton.1
      ((Projectivization.submodule_eq (j p)).le hmem')
    have hcoord : (j p).rep in' ≠ 0 :=
      (Projectivization.mem_affineOpen_iff in' (j p)).1 hpj
    have hlam_in' : lam * (j p).rep in' = p.rep j' := by
      have h := congrFun hlam in'
      rw [hin'eq] at h
      have hv : ∀ u : Fin 2 → ℂ, v u = Function.ExtendByZero.linearMap ℂ ℂ (Fin.castLE htwo) u :=
        fun u => rfl
      have h2 : (v p.rep) (Fin.castLE htwo j') = p.rep j' := by
        rw [hv]
        simp [Function.ExtendByZero.linearMap_apply,
          Function.Injective.extend_apply (Fin.castLE_injective htwo) (p.rep) (0 : Fin (n + 1) → ℂ) j']
      have h3 : (lam • (j p).rep) (Fin.castLE htwo j') =
          lam * (j p).rep (Fin.castLE htwo j') := by
        simp [Pi.smul_apply, smul_eq_mul]
      rw [h2] at h
      rw [h3] at h
      exact h
    apply Subtype.ext
    show v (Projectivization.normalizedRep (LinearMap.proj i₁) p) =
      ((Projectivization.normalizedRep (LinearMap.proj i₁) p) j') •
        Projectivization.normalizedRep (LinearMap.proj in') (j p)
    funext k
    simp only [Projectivization.normalizedRep_def, LinearMap.proj_apply, Pi.smul_apply,
      smul_eq_mul]
    rw [show v ((p.rep i₁)⁻¹ • p.rep) = (p.rep i₁)⁻¹ • v p.rep from map_smul v _ _]
    rw [← hlam]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [← hlam_in']
    field_simp
  ext c
  rw [hform1 z.1 (cpnKappa v hv z.1 z.2) hz.1]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.id_apply, one_smul, smul_eq_mul]
  rw [ha]
  have hκα : ∀ w : ↥z.1.submodule, (cpnKappa v hv z.1 z.2) w = @DFunLike.coe (↥(j z.1).submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin (n + 1) → ℂ)) ℂ (j z.1)) _ _ _ z.2 ((cpnWp v hv) z.1 w) := fun w => rfl
  simp only [hκα, hrepEq z.1 hz.1 hz.2]
  let α2 : ↥(j z.proj).submodule →L[ℂ]
      Bundle.Trivial (Projectivization ℂ (Fin (n + 1) → ℂ)) ℂ (j z.proj) := z.2
  show α2 (Projectivization.normalizedRep (LinearMap.proj i₁) z.proj j' •
      ⟨Projectivization.normalizedRep (LinearMap.proj in') (j z.proj),
        Projectivization.normalizedRep_mem_submodule _ _⟩) =
    Projectivization.normalizedRep (LinearMap.proj i₁) z.proj j' *
      (α2 ⟨Projectivization.normalizedRep (LinearMap.proj in') (j z.proj),
        Projectivization.normalizedRep_mem_submodule _ _⟩ * 1)
  simp only [map_smul, smul_eq_mul, mul_one]

/-- The backward kappa map along the standard inclusion is smooth for the transported real structures. -/
private theorem cpnKappaBwdSmooth {n : ℕ} (hn : 1 ≤ n) (htwo : 2 ≤ n + 1)
    (Φ1 : (Fin 1 → ℂ) ≃ₘ^∞⟮𝓘(ℝ, Fin 1 → ℂ), 𝓘(ℝ, Fin (2 * 1) → ℝ)⟯ (Fin (2 * 1) → ℝ))
    (Φn : (Fin n → ℂ) ≃ₘ^∞⟮𝓘(ℝ, Fin n → ℂ), 𝓘(ℝ, Fin (2 * n) → ℝ)⟯ (Fin (2 * n) → ℝ)) :
    letI := cpnChart Φ1
    letI := Φn.toHomeomorph.chartedSpaceComp (Projectivization ℂ (Fin (n + 1) → ℂ))
    letI := (HodgeAtoms.TautologicalLineBundleCPn.smoothTautologicalLineBundleCPn 1
      le_rfl).2.totalSpaceTopology
    letI := (HodgeAtoms.TautologicalLineBundleCPn.smoothTautologicalLineBundleCPn 1
      le_rfl).2.toFiberBundle
    letI := (HodgeAtoms.TautologicalLineBundleCPn.smoothTautologicalLineBundleCPn 1
      le_rfl).2.toVectorBundle
    ∀ (hVecR1 : VectorBundle ℝ (ℂ →L[ℂ] ℂ)
        (fun p : Projectivization ℂ (Fin 2 → ℂ) =>
          ↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin 2 → ℂ)) ℂ p))
      (hVB1 : ContMDiffVectorBundle ∞ (ℂ →L[ℂ] ℂ)
        (fun p : Projectivization ℂ (Fin 2 → ℂ) =>
          ↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin 2 → ℂ)) ℂ p)
        𝓘(ℝ, Fin (2 * 1) → ℝ))
      [IsManifold 𝓘(ℝ, Fin (2 * 1) → ℝ) ∞ (Projectivization ℂ (Fin 2 → ℂ))]
      [IsManifold 𝓘(ℝ, Fin (2 * n) → ℝ) ∞ (Projectivization ℂ (Fin (n + 1) → ℂ))]
      [TopologicalSpace (TotalSpace ℂ (fun p : Projectivization ℂ (Fin (n + 1) → ℂ) =>
          ↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin (n + 1) → ℂ)) ℂ p))]
      [FiberBundle ℂ (fun p : Projectivization ℂ (Fin (n + 1) → ℂ) =>
          ↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin (n + 1) → ℂ)) ℂ p)]
      [VectorBundle ℂ ℂ (fun p : Projectivization ℂ (Fin (n + 1) → ℂ) =>
          ↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin (n + 1) → ℂ)) ℂ p)]
      [VectorBundle ℝ ℂ (fun p : Projectivization ℂ (Fin (n + 1) → ℂ) =>
          ↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin (n + 1) → ℂ)) ℂ p)]
      [ContMDiffVectorBundle ∞ ℂ (fun p : Projectivization ℂ (Fin (n + 1) → ℂ) =>
          ↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin (n + 1) → ℂ)) ℂ p)
        𝓘(ℝ, Fin (2 * n) → ℝ)],
    letI := (HodgeAtoms.TautologicalLineBundleCPn.smoothTautologicalLineBundleCPn n
      hn).2.totalSpaceTopology
    letI := (HodgeAtoms.TautologicalLineBundleCPn.smoothTautologicalLineBundleCPn n
      hn).2.toFiberBundle
    let v : (Fin 2 → ℂ) →ₗ[ℂ] (Fin (n + 1) → ℂ) :=
      Function.ExtendByZero.linearMap ℂ ℂ (Fin.castLE htwo)
    let hv : Function.Injective v := Function.extend_injective (Fin.castLE_injective htwo) 0
    let j : Projectivization ℂ (Fin 2 → ℂ) → Projectivization ℂ (Fin (n + 1) → ℂ) :=
      Projectivization.map v hv
    ∀ (hjSc : ContMDiff 𝓘(ℝ, Fin (2 * 1) → ℝ) 𝓘(ℝ, Fin (2 * n) → ℝ) ∞ j)
      (hjcont : Continuous j),
    let jf : ContMDiffMap 𝓘(ℝ, Fin (2 * 1) → ℝ) 𝓘(ℝ, Fin (2 * n) → ℝ)
        (Projectivization ℂ (Fin 2 → ℂ)) (Projectivization ℂ (Fin (n + 1) → ℂ)) ∞ := ⟨j, hjSc⟩
    letI : ∀ p, Module ℝ ((jf *ᵖ (fun p : Projectivization ℂ (Fin (n + 1) → ℂ) =>
          ↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin (n + 1) → ℂ)) ℂ p)) p) :=
      fun p => Module.complexToReal _
    letI : VectorBundle ℝ ℂ (jf *ᵖ (fun p : Projectivization ℂ (Fin (n + 1) → ℂ) =>
          ↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin (n + 1) → ℂ)) ℂ p)) :=
      VectorBundle.pullback ℝ jf
    letI : FiberBundle ℂ (jf *ᵖ (fun p : Projectivization ℂ (Fin (n + 1) → ℂ) =>
          ↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin (n + 1) → ℂ)) ℂ p)) :=
      FiberBundle.pullback _
    letI : ContMDiffVectorBundle ∞ ℂ (jf *ᵖ (fun p : Projectivization ℂ (Fin (n + 1) → ℂ) =>
          ↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin (n + 1) → ℂ)) ℂ p))
        𝓘(ℝ, Fin (2 * 1) → ℝ) :=
      ContMDiffVectorBundle.pullback ℂ (fun p : Projectivization ℂ (Fin (n + 1) → ℂ) =>
          ↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin (n + 1) → ℂ)) ℂ p)
        𝓘(ℝ, Fin (2 * 1) → ℝ) jf
        ∀ (z₀ : TotalSpace (ℂ →L[ℂ] ℂ) (fun p : Projectivization ℂ (Fin 2 → ℂ) =>
          ↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin 2 → ℂ)) ℂ p))
      (i₁ : Fin 2) (hi₁ : z₀.proj ∈ Projectivization.affineOpen i₁) (j' : Fin 2)
      (hsAt : ContMDiffAt 𝓘(ℝ, Fin (2 * 1) → ℝ) 𝓘(ℝ, ℂ) ∞
        (fun p => (Projectivization.normalizedRep (LinearMap.proj i₁) p) j') z₀.proj)
      (hs0 : (Projectivization.normalizedRep (LinearMap.proj i₁) z₀.proj) j' ≠ 0),
    ContMDiffAt (𝓘(ℝ, Fin (2 * 1) → ℝ).prod 𝓘(ℝ, ℂ →L[ℂ] ℂ)) 𝓘(ℝ, ℂ) ∞
      (fun z : TotalSpace (ℂ →L[ℂ] ℂ)
          (fun p : Projectivization ℂ (Fin 2 → ℂ) =>
            ↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin 2 → ℂ)) ℂ p) =>
        ((Projectivization.normalizedRep (LinearMap.proj i₁) z.1) j')⁻¹ *
          (((trivializationAt (ℂ →L[ℂ] ℂ)
            (fun p : Projectivization ℂ (Fin 2 → ℂ) =>
              ↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin 2 → ℂ)) ℂ p)
            z₀.proj z).2) 1)) z₀ := by
  intro hVecR1 hVB1 _ _ _ _ _ _ _ v hv j hjSc hjcont jf z₀ i₁ hi₁ j' hsAt hs0
  letI := hVecR1
  letI := hVB1
  letI := cpnChart Φ1
  letI := Φn.toHomeomorph.chartedSpaceComp (Projectivization ℂ (Fin (n + 1) → ℂ))
  letI := (HodgeAtoms.TautologicalLineBundleCPn.smoothTautologicalLineBundleCPn n
    hn).2.totalSpaceTopology
  letI := (HodgeAtoms.TautologicalLineBundleCPn.smoothTautologicalLineBundleCPn n
    hn).2.toFiberBundle
  letI : ∀ p, Module ℝ ((jf *ᵖ (fun p : Projectivization ℂ (Fin (n + 1) → ℂ) =>
        ↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin (n + 1) → ℂ)) ℂ p)) p) :=
    fun p => Module.complexToReal _
  letI : VectorBundle ℝ ℂ (jf *ᵖ (fun p : Projectivization ℂ (Fin (n + 1) → ℂ) =>
        ↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin (n + 1) → ℂ)) ℂ p)) :=
    VectorBundle.pullback ℝ jf
  letI : FiberBundle ℂ (jf *ᵖ (fun p : Projectivization ℂ (Fin (n + 1) → ℂ) =>
        ↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin (n + 1) → ℂ)) ℂ p)) :=
    FiberBundle.pullback _
  letI : ContMDiffVectorBundle ∞ ℂ (jf *ᵖ (fun p : Projectivization ℂ (Fin (n + 1) → ℂ) =>
        ↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin (n + 1) → ℂ)) ℂ p))
      𝓘(ℝ, Fin (2 * 1) → ℝ) :=
    ContMDiffVectorBundle.pullback ℂ (fun p : Projectivization ℂ (Fin (n + 1) → ℂ) =>
        ↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin (n + 1) → ℂ)) ℂ p)
      𝓘(ℝ, Fin (2 * 1) → ℝ) jf
  letI := (HodgeAtoms.TautologicalLineBundleCPn.smoothTautologicalLineBundleCPn 1
    le_rfl).2.totalSpaceTopology
  letI := (HodgeAtoms.TautologicalLineBundleCPn.smoothTautologicalLineBundleCPn 1
    le_rfl).2.toFiberBundle
  letI := (HodgeAtoms.TautologicalLineBundleCPn.smoothTautologicalLineBundleCPn 1
    le_rfl).2.toVectorBundle
  letI : ContMDiffInv₀ 𝓘(ℝ, ℂ) ∞ ℂ := ⟨fun {x} hx => by
    have h1 : ContDiffAt ℂ ∞ (fun z : ℂ => z⁻¹) x := ContDiffAt.inv contDiffAt_id hx
    have h2 := h1.contMDiffAt.restrictScalars ℝ
    rw [modelWithCornersSelf_restrictScalars] at h2
    exact h2⟩
  have htrivsm : ContMDiffAt (𝓘(ℝ, Fin (2 * 1) → ℝ).prod 𝓘(ℝ, ℂ →L[ℂ] ℂ)) 𝓘(ℝ, ℂ) ∞
      (fun z => ((trivializationAt (ℂ →L[ℂ] ℂ)
        (fun p : Projectivization ℂ (Fin 2 → ℂ) =>
          ↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin 2 → ℂ)) ℂ p)
        z₀.proj z).2) 1) z₀ :=
    (ContDiff.contMDiff ((ContinuousLinearMap.apply ℂ ℂ (1 : ℂ)).restrictScalars ℝ).contDiff).contMDiffAt.comp z₀
      ((Bundle.contMDiffAt_totalSpace_iff.mp contMDiffAt_id).2)
  exact ((hsAt.comp z₀ (contMDiffAt_proj (IB := 𝓘(ℝ, Fin (2 * 1) → ℝ)) (n := ∞) _)).inv₀ hs0).mul
      htrivsm

/-- The standard inclusion sends the affine normalized representative on `ℂℙ¹` to a scalar
multiple of the normalized representative on `ℂℙⁿ`. -/
private theorem cpnBwdRepEq {n : ℕ} (htwo : 2 ≤ n + 1)
    (i₁ : Fin 2) (in' : Fin (n + 1)) (j' : Fin 2)
    (hin'eq : in' = Fin.castLE htwo j')
    {p : Projectivization ℂ (Fin 2 → ℂ)}
    (hp : p ∈ Projectivization.affineOpen i₁)
    (hpj : Projectivization.map (Function.ExtendByZero.linearMap ℂ ℂ (Fin.castLE htwo))
        (Function.extend_injective (Fin.castLE_injective htwo) 0) p ∈
      Projectivization.affineOpen in') :
    let v := Function.ExtendByZero.linearMap ℂ ℂ (Fin.castLE htwo)
    let hv := Function.extend_injective (Fin.castLE_injective htwo) (0 : Fin (n + 1) → ℂ)
    (cpnWp v hv) p (⟨Projectivization.normalizedRep (LinearMap.proj i₁) p,
        Projectivization.normalizedRep_mem_submodule _ _⟩ : ↥p.submodule) =
      ((Projectivization.normalizedRep (LinearMap.proj i₁) p) j') •
        (⟨Projectivization.normalizedRep (LinearMap.proj in')
            (Projectivization.map v hv p),
          Projectivization.normalizedRep_mem_submodule _ _⟩ :
          ↥(Projectivization.map v hv p).submodule) := by
  intro v hv
  have hv' : Function.Injective (⇑v) := hv
  let j := Projectivization.map v hv'
  have hmem' : v p.rep ∈ (Projectivization.map v hv' p).submodule := by
    rw [Projectivization.submodule_map]
    exact Submodule.mem_map.2 ⟨p.rep, (by rw [Projectivization.submodule_eq]; exact Submodule.mem_span_singleton_self _), rfl⟩
  obtain ⟨lam, hlam⟩ := Submodule.mem_span_singleton.1
    ((Projectivization.submodule_eq (j p)).le hmem')
  have hcoord : (j p).rep in' ≠ 0 :=
    (Projectivization.mem_affineOpen_iff in' (j p)).1 hpj
  have hlam_in' : lam * (j p).rep in' = p.rep j' := by
    have h := congrFun hlam in'
    rw [hin'eq] at h
    have hveq : ∀ u : Fin 2 → ℂ, v u = Function.ExtendByZero.linearMap ℂ ℂ (Fin.castLE htwo) u :=
      fun u => rfl
    have h2 : (v p.rep) (Fin.castLE htwo j') = p.rep j' := by
      rw [hveq]
      simp [Function.ExtendByZero.linearMap_apply,
        Function.Injective.extend_apply (Fin.castLE_injective htwo) (p.rep) (0 : Fin (n + 1) → ℂ) j']
    have h3 : (lam • (j p).rep) (Fin.castLE htwo j') =
        lam * (j p).rep (Fin.castLE htwo j') := by
      simp [Pi.smul_apply, smul_eq_mul]
    rw [h2] at h
    rw [h3] at h
    rw [← hin'eq] at h
    exact h
  apply Subtype.ext
  show v (Projectivization.normalizedRep (LinearMap.proj i₁) p) =
    ((Projectivization.normalizedRep (LinearMap.proj i₁) p) j') •
      Projectivization.normalizedRep (LinearMap.proj in') (j p)
  funext k
  simp only [Projectivization.normalizedRep_def, LinearMap.proj_apply, Pi.smul_apply,
    smul_eq_mul]
  rw [show v ((p.rep i₁)⁻¹ • p.rep) = (p.rep i₁)⁻¹ • v p.rep from map_smul v _ _]
  rw [← hlam]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [← hlam_in']
  field_simp

/-- Precomposition along the inclusion, on the affine normalized representative, is scaling
by the reciprocal chart coordinate. -/
private theorem cpnKappaSymmOnRep {n : ℕ} (htwo : 2 ≤ n + 1)
    (i₁ : Fin 2) (in' : Fin (n + 1)) (j' : Fin 2)
    (hin'eq : in' = Fin.castLE htwo j')
    {p : Projectivization ℂ (Fin 2 → ℂ)}
    (hp : p ∈ Projectivization.affineOpen i₁)
    (hpj : Projectivization.map (Function.ExtendByZero.linearMap ℂ ℂ (Fin.castLE htwo))
        (Function.extend_injective (Fin.castLE_injective htwo) 0) p ∈
      Projectivization.affineOpen in')
    (hnz : (Projectivization.normalizedRep (LinearMap.proj i₁) p) j' ≠ 0)
    (α : ↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin 2 → ℂ)) ℂ p) :
    let v := Function.ExtendByZero.linearMap ℂ ℂ (Fin.castLE htwo)
    let hv := Function.extend_injective (Fin.castLE_injective htwo) (0 : Fin (n + 1) → ℂ)
    ((cpnKappa v hv p).symm α)
        (⟨Projectivization.normalizedRep (LinearMap.proj in') (Projectivization.map v hv p),
          Projectivization.normalizedRep_mem_submodule _ _⟩ :
          ↥(Projectivization.map v hv p).submodule) =
      ((Projectivization.normalizedRep (LinearMap.proj i₁) p) j')⁻¹ *
        (α ⟨Projectivization.normalizedRep (LinearMap.proj i₁) p,
            Projectivization.normalizedRep_mem_submodule _ _⟩) := by
  intro v hv
  have hrepEq := cpnBwdRepEq htwo i₁ in' j' hin'eq hp hpj
  have hwp : ((cpnWp v hv) p).symm
      (⟨Projectivization.normalizedRep (LinearMap.proj in') (Projectivization.map v hv p),
        Projectivization.normalizedRep_mem_submodule _ _⟩ :
        ↥(Projectivization.map v hv p).submodule) =
      ((Projectivization.normalizedRep (LinearMap.proj i₁) p) j')⁻¹ •
        (⟨Projectivization.normalizedRep (LinearMap.proj i₁) p,
          Projectivization.normalizedRep_mem_submodule _ _⟩ :
          ↥p.submodule) := by
    apply ((cpnWp v hv) p).injective
    rw [LinearEquiv.apply_symm_apply, map_smul, hrepEq, smul_smul, inv_mul_cancel₀ hnz, one_smul]
  have hκsymm : (cpnKappa v hv p).symm α =
      α.comp ((cpnWp v hv) p).toContinuousLinearEquiv.symm.toContinuousLinearMap := rfl
  rw [hκsymm, ContinuousLinearMap.comp_apply]
  have hwpC : ((cpnWp v hv) p).toContinuousLinearEquiv.symm.toContinuousLinearMap
      ⟨Projectivization.normalizedRep (LinearMap.proj in') (Projectivization.map v hv p),
        Projectivization.normalizedRep_mem_submodule _ _⟩ =
      ((cpnWp v hv) p).symm
        ⟨Projectivization.normalizedRep (LinearMap.proj in') (Projectivization.map v hv p),
          Projectivization.normalizedRep_mem_submodule _ _⟩ := rfl
  rw [hwpC, hwp, map_smul, smul_eq_mul]

private theorem cpnKappaBwd {n : ℕ} (hn : 1 ≤ n) (htwo : 2 ≤ n + 1)
    (Φ1 : (Fin 1 → ℂ) ≃ₘ^∞⟮𝓘(ℝ, Fin 1 → ℂ), 𝓘(ℝ, Fin (2 * 1) → ℝ)⟯ (Fin (2 * 1) → ℝ))
    (Φn : (Fin n → ℂ) ≃ₘ^∞⟮𝓘(ℝ, Fin n → ℂ), 𝓘(ℝ, Fin (2 * n) → ℝ)⟯ (Fin (2 * n) → ℝ)) :
    letI := cpnChart Φ1
    letI := Φn.toHomeomorph.chartedSpaceComp (Projectivization ℂ (Fin (n + 1) → ℂ))
    letI := (HodgeAtoms.TautologicalLineBundleCPn.smoothTautologicalLineBundleCPn 1
      le_rfl).2.totalSpaceTopology
    letI := (HodgeAtoms.TautologicalLineBundleCPn.smoothTautologicalLineBundleCPn 1
      le_rfl).2.toFiberBundle
    letI := (HodgeAtoms.TautologicalLineBundleCPn.smoothTautologicalLineBundleCPn 1
      le_rfl).2.toVectorBundle
    ∀ (hVecR1 : VectorBundle ℝ (ℂ →L[ℂ] ℂ)
        (fun p : Projectivization ℂ (Fin 2 → ℂ) =>
          ↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin 2 → ℂ)) ℂ p))
      (hVB1 : ContMDiffVectorBundle ∞ (ℂ →L[ℂ] ℂ)
        (fun p : Projectivization ℂ (Fin 2 → ℂ) =>
          ↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin 2 → ℂ)) ℂ p)
        𝓘(ℝ, Fin (2 * 1) → ℝ))
      [IsManifold 𝓘(ℝ, Fin (2 * 1) → ℝ) ∞ (Projectivization ℂ (Fin 2 → ℂ))]
      [IsManifold 𝓘(ℝ, Fin (2 * n) → ℝ) ∞ (Projectivization ℂ (Fin (n + 1) → ℂ))]
      [TopologicalSpace (TotalSpace ℂ (fun p : Projectivization ℂ (Fin (n + 1) → ℂ) =>
          ↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin (n + 1) → ℂ)) ℂ p))]
      [FiberBundle ℂ (fun p : Projectivization ℂ (Fin (n + 1) → ℂ) =>
          ↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin (n + 1) → ℂ)) ℂ p)]
      [VectorBundle ℂ ℂ (fun p : Projectivization ℂ (Fin (n + 1) → ℂ) =>
          ↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin (n + 1) → ℂ)) ℂ p)]
      [VectorBundle ℝ ℂ (fun p : Projectivization ℂ (Fin (n + 1) → ℂ) =>
          ↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin (n + 1) → ℂ)) ℂ p)]
      [ContMDiffVectorBundle ∞ ℂ (fun p : Projectivization ℂ (Fin (n + 1) → ℂ) =>
          ↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin (n + 1) → ℂ)) ℂ p)
        𝓘(ℝ, Fin (2 * n) → ℝ)],
    letI := (HodgeAtoms.TautologicalLineBundleCPn.smoothTautologicalLineBundleCPn n
      hn).2.totalSpaceTopology
    letI := (HodgeAtoms.TautologicalLineBundleCPn.smoothTautologicalLineBundleCPn n
      hn).2.toFiberBundle
    let v : (Fin 2 → ℂ) →ₗ[ℂ] (Fin (n + 1) → ℂ) :=
      Function.ExtendByZero.linearMap ℂ ℂ (Fin.castLE htwo)
    let hv : Function.Injective v := Function.extend_injective (Fin.castLE_injective htwo) 0
    let j : Projectivization ℂ (Fin 2 → ℂ) → Projectivization ℂ (Fin (n + 1) → ℂ) :=
      Projectivization.map v hv
    ∀ (hjSc : ContMDiff 𝓘(ℝ, Fin (2 * 1) → ℝ) 𝓘(ℝ, Fin (2 * n) → ℝ) ∞ j)
      (hjcont : Continuous j),
    let jf : ContMDiffMap 𝓘(ℝ, Fin (2 * 1) → ℝ) 𝓘(ℝ, Fin (2 * n) → ℝ)
        (Projectivization ℂ (Fin 2 → ℂ)) (Projectivization ℂ (Fin (n + 1) → ℂ)) ∞ := ⟨j, hjSc⟩
    letI : ∀ p, Module ℝ ((jf *ᵖ (fun p : Projectivization ℂ (Fin (n + 1) → ℂ) =>
          ↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin (n + 1) → ℂ)) ℂ p)) p) :=
      fun p => Module.complexToReal _
    letI : VectorBundle ℝ ℂ (jf *ᵖ (fun p : Projectivization ℂ (Fin (n + 1) → ℂ) =>
          ↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin (n + 1) → ℂ)) ℂ p)) :=
      VectorBundle.pullback ℝ jf
    letI : FiberBundle ℂ (jf *ᵖ (fun p : Projectivization ℂ (Fin (n + 1) → ℂ) =>
          ↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin (n + 1) → ℂ)) ℂ p)) :=
      FiberBundle.pullback _
    letI : ContMDiffVectorBundle ∞ ℂ (jf *ᵖ (fun p : Projectivization ℂ (Fin (n + 1) → ℂ) =>
          ↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin (n + 1) → ℂ)) ℂ p))
        𝓘(ℝ, Fin (2 * 1) → ℝ) :=
      ContMDiffVectorBundle.pullback ℂ (fun p : Projectivization ℂ (Fin (n + 1) → ℂ) =>
          ↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin (n + 1) → ℂ)) ℂ p)
        𝓘(ℝ, Fin (2 * 1) → ℝ) jf
    ∀ (hTrivn : ∀ (p0 : Projectivization ℂ (Fin (n + 1) → ℂ))
        (z : TotalSpace ℂ (fun p : Projectivization ℂ (Fin (n + 1) → ℂ) =>
          ↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin (n + 1) → ℂ)) ℂ p)),
        (trivializationAt ℂ (fun p : Projectivization ℂ (Fin (n + 1) → ℂ) =>
            ↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin (n + 1) → ℂ)) ℂ p)
          p0 z).2 =
          ((trivializationAt (ℂ →L[ℂ] ℂ) (fun p : Projectivization ℂ (Fin (n + 1) → ℂ) =>
            ↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin (n + 1) → ℂ)) ℂ p)
            p0 ⟨z.1, z.2⟩).2) 1),
        ContMDiff (𝓘(ℝ, Fin (2 * 1) → ℝ).prod 𝓘(ℝ, ℂ →L[ℂ] ℂ))
        (𝓘(ℝ, Fin (2 * 1) → ℝ).prod 𝓘(ℝ, ℂ)) ∞
        (fun z : TotalSpace (ℂ →L[ℂ] ℂ)
            (fun p : Projectivization ℂ (Fin 2 → ℂ) =>
              ↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin 2 → ℂ)) ℂ p) =>
          (⟨z.1, (cpnKappa v hv z.1).symm z.2⟩ : TotalSpace ℂ (jf *ᵖ (fun p : Projectivization ℂ (Fin (n + 1) → ℂ) => ↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin (n + 1) → ℂ)) ℂ p)))) := by
  intro hVecR1 hVB1 _ _ _ _ _ _ _ v hv j hjSc hjcont jf hTrivn
  letI := hVecR1
  letI := hVB1
  letI := cpnChart Φ1
  letI := Φn.toHomeomorph.chartedSpaceComp (Projectivization ℂ (Fin (n + 1) → ℂ))
  letI := (HodgeAtoms.TautologicalLineBundleCPn.smoothTautologicalLineBundleCPn n
    hn).2.totalSpaceTopology
  letI := (HodgeAtoms.TautologicalLineBundleCPn.smoothTautologicalLineBundleCPn n
    hn).2.toFiberBundle
  letI : ∀ p, Module ℝ ((jf *ᵖ (fun p : Projectivization ℂ (Fin (n + 1) → ℂ) =>
        ↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin (n + 1) → ℂ)) ℂ p)) p) :=
    fun p => Module.complexToReal _
  letI : VectorBundle ℝ ℂ (jf *ᵖ (fun p : Projectivization ℂ (Fin (n + 1) → ℂ) =>
        ↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin (n + 1) → ℂ)) ℂ p)) :=
    VectorBundle.pullback ℝ jf
  letI : FiberBundle ℂ (jf *ᵖ (fun p : Projectivization ℂ (Fin (n + 1) → ℂ) =>
        ↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin (n + 1) → ℂ)) ℂ p)) :=
    FiberBundle.pullback _
  letI : ContMDiffVectorBundle ∞ ℂ (jf *ᵖ (fun p : Projectivization ℂ (Fin (n + 1) → ℂ) =>
        ↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin (n + 1) → ℂ)) ℂ p))
      𝓘(ℝ, Fin (2 * 1) → ℝ) :=
    ContMDiffVectorBundle.pullback ℂ (fun p : Projectivization ℂ (Fin (n + 1) → ℂ) =>
        ↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin (n + 1) → ℂ)) ℂ p)
      𝓘(ℝ, Fin (2 * 1) → ℝ) jf
  letI := (HodgeAtoms.TautologicalLineBundleCPn.smoothTautologicalLineBundleCPn 1
    le_rfl).2.totalSpaceTopology
  letI := (HodgeAtoms.TautologicalLineBundleCPn.smoothTautologicalLineBundleCPn 1
    le_rfl).2.toFiberBundle
  letI := (HodgeAtoms.TautologicalLineBundleCPn.smoothTautologicalLineBundleCPn 1
    le_rfl).2.toVectorBundle
  intro z₀
  let E1 : Projectivization ℂ (Fin 2 → ℂ) → Type := fun p =>
    ↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin 2 → ℂ)) ℂ p
  let Ep : Projectivization ℂ (Fin 2 → ℂ) → Type :=
    jf *ᵖ (fun p : Projectivization ℂ (Fin (n + 1) → ℂ) =>
      ↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin (n + 1) → ℂ)) ℂ p)
  apply (Bundle.contMDiffAt_totalSpace_iff
      (𝕜 := ℝ) (F := ℂ) (E := Ep)
      (HB := Fin (2 * 1) → ℝ)
      (IB := 𝓘(ℝ, Fin (2 * 1) → ℝ))
      (f := fun z : TotalSpace (ℂ →L[ℂ] ℂ) E1 =>
        (⟨z.1, (cpnKappa v hv z.1).symm z.2⟩ : TotalSpace ℂ Ep))
      (x₀ := z₀)).2
  refine ⟨Bundle.contMDiffAt_proj (𝕜 := ℝ) (F := ℂ →L[ℂ] ℂ) (E := E1)
      (HB := Fin (2 * 1) → ℝ) (IB := 𝓘(ℝ, Fin (2 * 1) → ℝ)) (n := ∞) (p := z₀), ?_⟩
  obtain ⟨i₁, hi₁, hform1⟩ := cpnDualTriv 1 le_rfl z₀.proj
  obtain ⟨in', hin', hformn⟩ := cpnDualTriv n hn (j z₀.proj)
  have hmem : ∀ p : Projectivization ℂ (Fin 2 → ℂ),
      (j p).rep ∈ Submodule.map v p.submodule := by
    intro p
    rw [← Projectivization.submodule_map, Projectivization.submodule_eq]
    exact Submodule.mem_span_singleton_self _
  have hin'lt : in'.1 < 2 := by
    by_contra hlt
    push_neg at hlt
    obtain ⟨w, hw, hvw⟩ := Submodule.mem_map.1 (hmem z₀.proj)
    have hcoord : (j z₀.proj).rep in' = 0 := by
      rw [← hvw]
      show (Function.ExtendByZero.linearMap ℂ ℂ (Fin.castLE htwo) w) in' = 0
      simp only [Function.ExtendByZero.linearMap_apply, Pi.zero_apply]
      rw [Function.extend_apply' _ _ _ (fun h => by
        obtain ⟨i, hi⟩ := h
        have h2 : in'.1 = i.1 := (congrArg Fin.val hi).symm
        have h3 := i.isLt
        omega)]
      simp only [Pi.zero_apply]
    exact (Projectivization.mem_affineOpen_iff in' (j z₀.proj)).1 hin' hcoord
  set j' : Fin 2 := ⟨in'.1, hin'lt⟩ with hj'def
  have hin'eq : in' = Fin.castLE htwo j' := Fin.ext rfl
  have hsAt : ContMDiffAt 𝓘(ℝ, Fin (2 * 1) → ℝ) 𝓘(ℝ, ℂ) ∞
      (fun p => (Projectivization.normalizedRep (LinearMap.proj i₁) p) j') z₀.proj :=
    (cpnNormalizedRepSmooth Φ1) i₁ j' z₀.proj hi₁
  have hrepEq : ∀ (p : Projectivization ℂ (Fin 2 → ℂ)),
      p ∈ Projectivization.affineOpen i₁ → j p ∈ Projectivization.affineOpen in' →
      (cpnWp v hv) p (⟨Projectivization.normalizedRep (LinearMap.proj i₁) p,
          Projectivization.normalizedRep_mem_submodule _ _⟩ :
          ↥p.submodule) =
        ((Projectivization.normalizedRep (LinearMap.proj i₁) p) j') •
          (⟨Projectivization.normalizedRep (LinearMap.proj in') (j p),
            Projectivization.normalizedRep_mem_submodule _ _⟩ :
            ↥(j p).submodule) :=
    fun p hp hpj => cpnBwdRepEq htwo i₁ in' j' hin'eq hp hpj
  have hs0 : (Projectivization.normalizedRep (LinearMap.proj i₁) z₀.proj) j' ≠ 0 := by
    intro hs0z
    have h1 := hrepEq z₀.proj hi₁ hin'
    rw [hs0z, zero_smul] at h1
    have h2 : (⟨Projectivization.normalizedRep (LinearMap.proj i₁) z₀.proj,
        Projectivization.normalizedRep_mem_submodule _ _⟩ :
        ↥z₀.proj.submodule) ≠ 0 := by
      intro h0
      have h3 : Projectivization.normalizedRep (LinearMap.proj i₁) z₀.proj = 0 :=
        Subtype.ext_iff.1 h0
      simp only [Projectivization.normalizedRep_def, LinearMap.proj_apply] at h3
      have h4 : z₀.proj.rep i₁ ≠ 0 :=
        (Projectivization.mem_affineOpen_iff i₁ z₀.proj).1 hi₁
      have h5 : z₀.proj.rep ≠ 0 := Projectivization.rep_ne_zero _
      exact h5 (by
        have h6 := congrFun (congrArg (fun w => (z₀.proj.rep i₁) • w) h3) i₁
        simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_zero] at h6
        rw [← mul_assoc, mul_inv_cancel₀ h4, one_mul] at h6
        exact absurd h6 h4)
    exact h2 (((cpnWp v hv) z₀.proj).injective (by rw [h1]; simp))
  have hsm := cpnKappaBwdSmooth hn htwo Φ1 Φn hVecR1 hVB1 hjSc hjcont z₀ i₁ hi₁ j' hsAt hs0
  refine hsm.congr_of_eventuallyEq ?_
  have hnbhd : ∀ᶠ z in 𝓝 z₀, z.1 ∈ Projectivization.affineOpen i₁ ∧
      j z.1 ∈ Projectivization.affineOpen in' ∧
      (Projectivization.normalizedRep (LinearMap.proj i₁) z.1) j' ≠ 0 := by
    have hopen : IsOpen (Projectivization.affineOpen i₁ ∩
        (j ⁻¹' Projectivization.affineOpen in')) :=
      (Projectivization.isOpen_affineOpen i₁).inter
        ((Projectivization.isOpen_affineOpen in').preimage hjcont)
    have h1 := (contMDiffAt_proj (IB := 𝓘(ℝ, Fin (2 * 1) → ℝ)) (n := ∞) _).continuousAt.preimage_mem_nhds
      (hopen.mem_nhds ⟨hi₁, hin'⟩)
    have h2 : ∀ᶠ p in 𝓝 z₀.proj,
        (Projectivization.normalizedRep (LinearMap.proj i₁) p) j' ≠ 0 :=
      hsAt.continuousAt.eventually_ne hs0
    exact (Filter.Eventually.and h1 ((contMDiffAt_proj (IB := 𝓘(ℝ, Fin (2 * 1) → ℝ)) (n := ∞) _).continuousAt.eventually h2)).mono
      (fun z hz => ⟨hz.1.1, hz.1.2, hz.2⟩)
  filter_upwards [hnbhd] with z hz
  have ha : (trivializationAt ℂ (jf *ᵖ (fun p : Projectivization ℂ (Fin (n + 1) → ℂ) => ↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin (n + 1) → ℂ)) ℂ p)) z₀.proj
        ⟨z.1, (cpnKappa v hv z.1).symm z.2⟩).2 =
      ((cpnKappa v hv z.1).symm z.2) (⟨Projectivization.normalizedRep (LinearMap.proj in') (j z.1),
        Projectivization.normalizedRep_mem_submodule _ _⟩ :
        ↥(j z.1).submodule) := by
    have htriv : trivializationAt ℂ (jf *ᵖ (fun p : Projectivization ℂ (Fin (n + 1) → ℂ) => ↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin (n + 1) → ℂ)) ℂ p)) z₀.proj =
        (trivializationAt ℂ (fun p : Projectivization ℂ (Fin (n + 1) → ℂ) => ↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin (n + 1) → ℂ)) ℂ p) (j z₀.proj)).pullback jf :=
      FiberBundle.pullback_trivializationAt' jf z₀.proj
    rw [htriv, Bundle.Trivialization.pullback_apply]
    change (trivializationAt ℂ (fun p : Projectivization ℂ (Fin (n + 1) → ℂ) => ↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin (n + 1) → ℂ)) ℂ p) (j z₀.proj) ⟨j z.1, (cpnKappa v hv z.1).symm z.2⟩).2 = _
    rw [hTrivn (j z₀.proj) ⟨j z.1, (cpnKappa v hv z.1).symm z.2⟩, hformn (j z.1) _ hz.2.1]
    show ((cpnKappa v hv z.1).symm z.2) (((ContinuousLinearMap.id ℂ ℂ).smulRight
      (⟨Projectivization.normalizedRep (LinearMap.proj in') (j z.1),
        Projectivization.normalizedRep_mem_submodule _ _⟩ : ↥(j z.1).submodule)) 1) =
      ((cpnKappa v hv z.1).symm z.2) ⟨Projectivization.normalizedRep (LinearMap.proj in') (j z.1),
        Projectivization.normalizedRep_mem_submodule _ _⟩
    rw [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, one_smul]
  rw [ha, hform1 z.1 z.2 hz.1]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.id_apply, one_smul]
  exact cpnKappaSymmOnRep htwo i₁ in' j' hin'eq hz.1 hz.2.1 hz.2.2 z.2

/-- Real coordinate changes of the dual tautological bundle are scalar restriction of the
complex coordinate changes. -/
private theorem cpnRealCoordChange
    {E : Projectivization ℂ (Fin 2 → ℂ) → Type}
    [TopologicalSpace (TotalSpace (ℂ →L[ℂ] ℂ) E)]
    [∀ x, AddCommMonoid (E x)] [∀ x, Module ℂ (E x)] [∀ x, Module ℝ (E x)]
    (e e' : Trivialization (ℂ →L[ℂ] ℂ) (π (ℂ →L[ℂ] ℂ) E))
    [e.IsLinear ℂ] [e'.IsLinear ℂ] [e.IsLinear ℝ] [e'.IsLinear ℝ]
    (b : Projectivization ℂ (Fin 2 → ℂ)) :
    (e.coordChangeL ℝ e' b : (ℂ →L[ℂ] ℂ) →L[ℝ] (ℂ →L[ℂ] ℂ)) =
      (ContinuousLinearMap.restrictScalarsL ℂ (ℂ →L[ℂ] ℂ) (ℂ →L[ℂ] ℂ) ℝ ℝ)
        (e.coordChangeL ℂ e' b : (ℂ →L[ℂ] ℂ) →L[ℂ] (ℂ →L[ℂ] ℂ)) := by
  letI : NormedAddCommGroup ((ℂ →L[ℂ] ℂ) →L[ℂ] (ℂ →L[ℂ] ℂ)) :=
    ContinuousLinearMap.toNormedAddCommGroup
  letI : NormedSpace ℂ ((ℂ →L[ℂ] ℂ) →L[ℂ] (ℂ →L[ℂ] ℂ)) :=
    ContinuousLinearMap.toNormedSpace
  letI : NormedAddCommGroup ((ℂ →L[ℂ] ℂ) →L[ℝ] (ℂ →L[ℂ] ℂ)) :=
    ContinuousLinearMap.toNormedAddCommGroup
  letI : NormedSpace ℝ ((ℂ →L[ℂ] ℂ) →L[ℝ] (ℂ →L[ℂ] ℂ)) :=
    ContinuousLinearMap.toNormedSpace
  have hcoe :
      (ContinuousLinearMap.restrictScalarsL ℂ (ℂ →L[ℂ] ℂ) (ℂ →L[ℂ] ℂ) ℝ ℝ)
        (e.coordChangeL ℂ e' b : (ℂ →L[ℂ] ℂ) →L[ℂ] (ℂ →L[ℂ] ℂ)) =
      (e.coordChangeL ℂ e' b : (ℂ →L[ℂ] ℂ) →L[ℂ] (ℂ →L[ℂ] ℂ)).restrictScalars ℝ :=
    congr_fun (ContinuousLinearMap.coe_restrict_scalarsL'
      (𝕜 := ℂ) (E := ℂ →L[ℂ] ℂ) (F := ℂ →L[ℂ] ℂ) (𝕜' := ℝ) (𝕜'' := ℝ)) _
  rw [hcoe]
  exact (Bundle.Trivialization.restrictScalars_coordChangeL (𝕜' := ℝ) (𝕜 := ℂ)
    (e := e) (e' := e') (b := b)).symm

/-- Real scalar restriction of a complex coordinate change, transported to the real charts. -/
private theorem cpnRealCoordSmooth
    (Φ1 : (Fin 1 → ℂ) ≃ₘ^∞⟮𝓘(ℝ, Fin 1 → ℂ), 𝓘(ℝ, Fin (2 * 1) → ℝ)⟯ (Fin (2 * 1) → ℝ))
    {E : Projectivization ℂ (Fin 2 → ℂ) → Type}
    [TopologicalSpace (TotalSpace (ℂ →L[ℂ] ℂ) E)]
    [∀ x, AddCommMonoid (E x)] [∀ x, Module ℂ (E x)] [∀ x, Module ℝ (E x)]
    [∀ x, TopologicalSpace (E x)]
    [FiberBundle (ℂ →L[ℂ] ℂ) E]
    (e e' : Trivialization (ℂ →L[ℂ] ℂ) (π (ℂ →L[ℂ] ℂ) E))
    [MemTrivializationAtlas e] [MemTrivializationAtlas e']
    [e.IsLinear ℂ] [e'.IsLinear ℂ] [e.IsLinear ℝ] [e'.IsLinear ℝ]
    (hC : ContMDiffOn 𝓘(ℂ, Fin 1 → ℂ) 𝓘(ℂ, (ℂ →L[ℂ] ℂ) →L[ℂ] (ℂ →L[ℂ] ℂ)) ω
      (fun b => (e.coordChangeL ℂ e' b : (ℂ →L[ℂ] ℂ) →L[ℂ] (ℂ →L[ℂ] ℂ)))
      (e.baseSet ∩ e'.baseSet)) :
    let instCS : ChartedSpace (Fin (2 * 1) → ℝ) (Projectivization ℂ (Fin 2 → ℂ)) :=
      cpnChart Φ1
    ContMDiffOn 𝓘(ℝ, Fin (2 * 1) → ℝ) 𝓘(ℝ, (ℂ →L[ℂ] ℂ) →L[ℝ] (ℂ →L[ℂ] ℂ)) ∞
      (fun b => (e.coordChangeL ℝ e' b : (ℂ →L[ℂ] ℂ) →L[ℝ] (ℂ →L[ℂ] ℂ)))
      (e.baseSet ∩ e'.baseSet) := by
  delta cpnChart
  intro instCS
  letI := instCS
  letI : NormedAddCommGroup ((ℂ →L[ℂ] ℂ) →L[ℂ] (ℂ →L[ℂ] ℂ)) :=
    ContinuousLinearMap.toNormedAddCommGroup
  letI : NormedSpace ℂ ((ℂ →L[ℂ] ℂ) →L[ℂ] (ℂ →L[ℂ] ℂ)) :=
    ContinuousLinearMap.toNormedSpace
  letI : NormedAddCommGroup ((ℂ →L[ℂ] ℂ) →L[ℝ] (ℂ →L[ℂ] ℂ)) :=
    ContinuousLinearMap.toNormedAddCommGroup
  letI : NormedSpace ℝ ((ℂ →L[ℂ] ℂ) →L[ℝ] (ℂ →L[ℂ] ℂ)) :=
    ContinuousLinearMap.toNormedSpace
  letI : TopologicalSpace ((ℂ →L[ℂ] ℂ) →L[ℝ] (ℂ →L[ℂ] ℂ)) :=
    ContinuousLinearMap.topologicalSpace
  have hΨ := (ContinuousLinearMap.restrictScalarsL ℂ (ℂ →L[ℂ] ℂ) (ℂ →L[ℂ] ℂ) ℝ ℝ).contDiff
    (n := ∞) |>.contMDiff
  have h1 := ContMDiff.comp_contMDiffOn hΨ
    (by simpa only [modelWithCornersSelf_restrictScalars] using ((hC.of_le le_top).restrictScalars ℝ))
  have h2 := ((Φ1.chartedSpaceCompDiffeomorph
      (Projectivization ℂ (Fin 2 → ℂ))).contMDiffOn_comp_diffeomorph_iff (le_refl ∞)
      (f := (ContinuousLinearMap.restrictScalarsL ℂ (ℂ →L[ℂ] ℂ) (ℂ →L[ℂ] ℂ) ℝ ℝ) ∘
        (fun b => e.coordChangeL ℂ e' b)) (s := e.baseSet ∩ e'.baseSet)).mpr (by
    simpa only [Diffeomorph.coe_chartedSpaceCompDiffeomorph_symm, Set.preimage_id] using h1)
  refine h2.congr_mono (fun b _ => ?_) (fun _ hx => hx)
  simp only [Function.comp_apply, Diffeomorph.coe_chartedSpaceCompDiffeomorph, id_eq]
  exact cpnRealCoordChange e e' b

/-- The standard inclusion `ℂℙ¹ → ℂℙ^n` is smooth for the real charts transported
from the complex charts. The chart package is unfolded before the diffeomorphism
lemmas, which require the chart instance to be the transported atlas. -/
private theorem cpnJSmooth {n : ℕ}
    (Φ1 : (Fin 1 → ℂ) ≃ₘ^∞⟮𝓘(ℝ, Fin 1 → ℂ), 𝓘(ℝ, Fin (2 * 1) → ℝ)⟯ (Fin (2 * 1) → ℝ))
    (Φn : (Fin n → ℂ) ≃ₘ^∞⟮𝓘(ℝ, Fin n → ℂ), 𝓘(ℝ, Fin (2 * n) → ℝ)⟯ (Fin (2 * n) → ℝ))
    {j : Projectivization ℂ (Fin 2 → ℂ) → Projectivization ℂ (Fin (n + 1) → ℂ)}
    (hjR : ContMDiff 𝓘(ℝ, Fin 1 → ℂ) 𝓘(ℝ, Fin n → ℂ) ∞ j) :
    let instCS : ChartedSpace (Fin (2 * 1) → ℝ) (Projectivization ℂ (Fin 2 → ℂ)) :=
      cpnChart Φ1
    let instCSn : ChartedSpace (Fin (2 * n) → ℝ)
        (Projectivization ℂ (Fin (n + 1) → ℂ)) :=
      Φn.toHomeomorph.chartedSpaceComp (Projectivization ℂ (Fin (n + 1) → ℂ))
    ContMDiff 𝓘(ℝ, Fin (2 * 1) → ℝ) 𝓘(ℝ, Fin (2 * n) → ℝ) ∞ j := by
  delta cpnChart
  intro instCS instCSn
  letI := instCS
  letI := instCSn
  have hcomp := ((Φn.chartedSpaceCompDiffeomorph
      (Projectivization ℂ (Fin (n + 1) → ℂ))).symm.contMDiff).comp
    (hjR.comp (Φ1.chartedSpaceCompDiffeomorph
      (Projectivization ℂ (Fin 2 → ℂ))).contMDiff)
  simpa [Diffeomorph.coe_chartedSpaceCompDiffeomorph,
    Diffeomorph.coe_chartedSpaceCompDiffeomorph_symm] using hcomp

/-- Real scalar restriction of the dual tautological bundle on `ℂℙ¹` is `C^∞`
for a chart instance equal to the packaged real charts. The chart stays a
variable here, so checking this does not unfold the atlas. -/
private theorem cpnVB1
    (instCS : ChartedSpace (Fin (2 * 1) → ℝ) (Projectivization ℂ (Fin 2 → ℂ)))
    (Φ1 : (Fin 1 → ℂ) ≃ₘ^∞⟮𝓘(ℝ, Fin 1 → ℂ), 𝓘(ℝ, Fin (2 * 1) → ℝ)⟯ (Fin (2 * 1) → ℝ))
    (hEq : instCS = cpnChart Φ1) :
    letI := instCS
    letI := (HodgeAtoms.TautologicalLineBundleCPn.smoothTautologicalLineBundleCPn 1
      le_rfl).2.totalSpaceTopology
    letI := (HodgeAtoms.TautologicalLineBundleCPn.smoothTautologicalLineBundleCPn 1
      le_rfl).2.toFiberBundle
    letI := (HodgeAtoms.TautologicalLineBundleCPn.smoothTautologicalLineBundleCPn 1
      le_rfl).2.toVectorBundle
    ∀ (hVecR1 : VectorBundle ℝ (ℂ →L[ℂ] ℂ)
        (fun p : Projectivization ℂ (Fin 2 → ℂ) =>
          ↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin 2 → ℂ)) ℂ p)),
      ContMDiffVectorBundle ∞ (ℂ →L[ℂ] ℂ)
        (fun p : Projectivization ℂ (Fin 2 → ℂ) =>
          ↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin 2 → ℂ)) ℂ p)
        𝓘(ℝ, Fin (2 * 1) → ℝ) := by
  intro hVecR1
  letI := instCS
  letI := (HodgeAtoms.TautologicalLineBundleCPn.smoothTautologicalLineBundleCPn 1
    le_rfl).2.totalSpaceTopology
  letI := (HodgeAtoms.TautologicalLineBundleCPn.smoothTautologicalLineBundleCPn 1
    le_rfl).2.toFiberBundle
  letI := (HodgeAtoms.TautologicalLineBundleCPn.smoothTautologicalLineBundleCPn 1
    le_rfl).2.toVectorBundle
  letI := hVecR1
  have hC :=
    HodgeAtoms.TautologicalLineBundleCPn.smoothTautologicalLineBundleCPn_snd_contMDiffVectorBundle
      1 le_rfl
  subst hEq
  exact ⟨fun e e' _ _ =>
    cpnRealCoordSmooth Φ1 e e' (hC.contMDiffOn_coordChangeL e e')⟩

/-- `ℂℙ¹` stays a smooth manifold when its real charts are packaged as `cpnChart`. -/
private theorem cpnManifold1
    (Φ1 : (Fin 1 → ℂ) ≃ₘ^∞⟮𝓘(ℝ, Fin 1 → ℂ), 𝓘(ℝ, Fin (2 * 1) → ℝ)⟯ (Fin (2 * 1) → ℝ))
    (hman : letI : ChartedSpace (Fin (2 * 1) → ℝ) (Projectivization ℂ (Fin 2 → ℂ)) :=
        Φ1.toHomeomorph.chartedSpaceComp (Projectivization ℂ (Fin 2 → ℂ))
      IsManifold 𝓘(ℝ, Fin (2 * 1) → ℝ) ∞ (Projectivization ℂ (Fin 2 → ℂ))) :
    let instCS : ChartedSpace (Fin (2 * 1) → ℝ) (Projectivization ℂ (Fin 2 → ℂ)) :=
      cpnChart Φ1
    IsManifold 𝓘(ℝ, Fin (2 * 1) → ℝ) ∞ (Projectivization ℂ (Fin 2 → ℂ)) := by
  delta cpnChart
  intro instCS
  letI := instCS
  exact hman

/-- The goal equation on `ℂℙ^n` in the transported dual tautological structure,
proved by restriction to `ℂℙ¹`. -/
private theorem cpnGoalSc {n : ℕ} (hn : 1 ≤ n) (htwo : 2 ≤ n + 1)
    (Φ1 : (Fin 1 → ℂ) ≃ₘ^∞⟮𝓘(ℝ, Fin 1 → ℂ), 𝓘(ℝ, Fin (2 * 1) → ℝ)⟯ (Fin (2 * 1) → ℝ))
    (Φn : (Fin n → ℂ) ≃ₘ^∞⟮𝓘(ℝ, Fin n → ℂ), 𝓘(ℝ, Fin (2 * n) → ℝ)⟯ (Fin (2 * n) → ℝ)) :
    letI := cpnChart Φ1
    letI := Φn.toHomeomorph.chartedSpaceComp (Projectivization ℂ (Fin (n + 1) → ℂ))
    ∀ [IsManifold 𝓘(ℝ, Fin (2 * 1) → ℝ) ∞ (Projectivization ℂ (Fin 2 → ℂ))]
      [IsManifold 𝓘(ℝ, Fin (2 * n) → ℝ) ∞ (Projectivization ℂ (Fin (n + 1) → ℂ))]
      [TopologicalSpace (TotalSpace ℂ (fun p : Projectivization ℂ (Fin (n + 1) → ℂ) =>
          ↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin (n + 1) → ℂ)) ℂ p))]
      [FiberBundle ℂ (fun p : Projectivization ℂ (Fin (n + 1) → ℂ) =>
          ↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin (n + 1) → ℂ)) ℂ p)]
      [VectorBundle ℂ ℂ (fun p : Projectivization ℂ (Fin (n + 1) → ℂ) =>
          ↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin (n + 1) → ℂ)) ℂ p)]
      [VectorBundle ℝ ℂ (fun p : Projectivization ℂ (Fin (n + 1) → ℂ) =>
          ↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin (n + 1) → ℂ)) ℂ p)]
      [ContMDiffVectorBundle ∞ ℂ (fun p : Projectivization ℂ (Fin (n + 1) → ℂ) =>
          ↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin (n + 1) → ℂ)) ℂ p)
        𝓘(ℝ, Fin (2 * n) → ℝ)]
      [∀ p, FiniteDimensional ℝ ((fun p : Projectivization ℂ (Fin (n + 1) → ℂ) =>
          ↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin (n + 1) → ℂ)) ℂ p) p)],
    letI := (HodgeAtoms.TautologicalLineBundleCPn.smoothTautologicalLineBundleCPn 1
      le_rfl).2.totalSpaceTopology
    letI := (HodgeAtoms.TautologicalLineBundleCPn.smoothTautologicalLineBundleCPn 1
      le_rfl).2.toFiberBundle
    letI := (HodgeAtoms.TautologicalLineBundleCPn.smoothTautologicalLineBundleCPn 1
      le_rfl).2.toVectorBundle
    letI := (HodgeAtoms.TautologicalLineBundleCPn.smoothTautologicalLineBundleCPn n
      hn).2.totalSpaceTopology
    letI := (HodgeAtoms.TautologicalLineBundleCPn.smoothTautologicalLineBundleCPn n
      hn).2.toFiberBundle
    let v : (Fin 2 → ℂ) →ₗ[ℂ] (Fin (n + 1) → ℂ) :=
      Function.ExtendByZero.linearMap ℂ ℂ (Fin.castLE htwo)
    let hv : Function.Injective v := Function.extend_injective (Fin.castLE_injective htwo) 0
    let j : Projectivization ℂ (Fin 2 → ℂ) → Projectivization ℂ (Fin (n + 1) → ℂ) :=
      Projectivization.map v hv
    ∀ (o' : OrientedRealVectorBundle (Projectivization ℂ (Fin (n + 1) → ℂ)) ℂ
      (fun p : Projectivization ℂ (Fin (n + 1) → ℂ) =>
        ↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin (n + 1) → ℂ)) ℂ p)
      (Fin (finrank ℝ ℂ)))
    (ho' : ∀ (p : Projectivization ℂ (Fin (n + 1) → ℂ))
      (e : (↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin (n + 1) → ℂ)) ℂ p) ≃ₗ[ℂ] ℂ),
      Orientation.map (Fin (finrank ℝ ℂ)) (e.restrictScalars ℝ)
        (o'.toVectorBundleOrientation p) =
          Complex.basisOneI.orientation.reindex ℝ ℂ
            (finCongr Complex.finrank_real_complex.symm))
    (u' : (thomPair ℂ (fun p : Projectivization ℂ (Fin (n + 1) → ℂ) =>
        ↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin (n + 1) → ℂ)) ℂ p)).singularCohomology
      (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) (finrank ℝ ℂ))
    (hu' : HodgeAtoms.IsOrientedThomClass o' u')
      (hlineₙ : ∀ p, Module.finrank ℂ ((fun p : Projectivization ℂ (Fin (n + 1) → ℂ) =>
          ↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin (n + 1) → ℂ)) ℂ p) p) = 1)
      (hjSc : ContMDiff 𝓘(ℝ, Fin (2 * 1) → ℝ) 𝓘(ℝ, Fin (2 * n) → ℝ) ∞ j)
      (hjcont : Continuous j),
    let jf : ContMDiffMap 𝓘(ℝ, Fin (2 * 1) → ℝ) 𝓘(ℝ, Fin (2 * n) → ℝ)
        (Projectivization ℂ (Fin 2 → ℂ)) (Projectivization ℂ (Fin (n + 1) → ℂ)) ∞ := ⟨j, hjSc⟩
    letI : ∀ p, Module ℝ ((jf *ᵖ (fun p : Projectivization ℂ (Fin (n + 1) → ℂ) =>
          ↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin (n + 1) → ℂ)) ℂ p)) p) :=
      fun p => Module.complexToReal _
    letI : VectorBundle ℝ ℂ (jf *ᵖ (fun p : Projectivization ℂ (Fin (n + 1) → ℂ) =>
          ↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin (n + 1) → ℂ)) ℂ p)) :=
      VectorBundle.pullback ℝ jf
    letI : FiberBundle ℂ (jf *ᵖ (fun p : Projectivization ℂ (Fin (n + 1) → ℂ) =>
          ↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin (n + 1) → ℂ)) ℂ p)) :=
      FiberBundle.pullback _
    letI : ContMDiffVectorBundle ∞ ℂ (jf *ᵖ (fun p : Projectivization ℂ (Fin (n + 1) → ℂ) =>
          ↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin (n + 1) → ℂ)) ℂ p))
        𝓘(ℝ, Fin (2 * 1) → ℝ) :=
      ContMDiffVectorBundle.pullback ℂ (fun p : Projectivization ℂ (Fin (n + 1) → ℂ) =>
          ↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin (n + 1) → ℂ)) ℂ p)
        𝓘(ℝ, Fin (2 * 1) → ℝ) jf
    ∀ (hTrivn : ∀ (p0 : Projectivization ℂ (Fin (n + 1) → ℂ))
        (z : TotalSpace ℂ (fun p : Projectivization ℂ (Fin (n + 1) → ℂ) =>
          ↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin (n + 1) → ℂ)) ℂ p)),
        (trivializationAt ℂ (fun p : Projectivization ℂ (Fin (n + 1) → ℂ) =>
            ↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin (n + 1) → ℂ)) ℂ p)
          p0 z).2 =
          ((trivializationAt (ℂ →L[ℂ] ℂ) (fun p : Projectivization ℂ (Fin (n + 1) → ℂ) =>
            ↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin (n + 1) → ℂ)) ℂ p)
            p0 ⟨z.1, z.2⟩).2) 1),
    (AddEquiv.ofBijective
        (singularToConstantSheafCohomology n (Projectivization ℂ (Fin (n + 1) → ℂ)) 2)
        (singularToConstantSheafCohomology_bijective n
          (Projectivization ℂ (Fin (n + 1) → ℂ)) 2)).symm
        ((smoothExponentialSequenceAndTransitionClass (2 * n)
            (Projectivization ℂ (Fin (n + 1) → ℂ)) (fun p : Projectivization ℂ (Fin (n + 1) → ℂ) => ↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin (n + 1) → ℂ)) ℂ p) hlineₙ).1.2.1
          (smoothExponentialSequenceAndTransitionClass (2 * n)
            (Projectivization ℂ (Fin (n + 1) → ℂ)) (fun p : Projectivization ℂ (Fin (n + 1) → ℂ) => ↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin (n + 1) → ℂ)) ℂ p) hlineₙ).1.2.2) =
      -cast (congrArg (fun k => ↥(Cohomology ℤ (TopCat.of (Projectivization ℂ (Fin (n + 1) → ℂ))) k)) Complex.finrank_real_complex)
        ((cochainModelComparison ℤ (TopCat.of (Projectivization ℂ (Fin (n + 1) → ℂ)))
          (finrank ℝ ℂ)).inv
          ((TauCeti.eulerClass (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ)
            ℂ (fun p : Projectivization ℂ (Fin (n + 1) → ℂ) => ↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin (n + 1) → ℂ)) ℂ p) (finrank ℝ ℂ)).hom u')) := by
  intro _ _ _ _ _ _ _ hfinn v hv j o' ho' u' hu' hlineₙ hjSc hjcont jf hTrivn
  letI := cpnChart Φ1
  letI := Φn.toHomeomorph.chartedSpaceComp (Projectivization ℂ (Fin (n + 1) → ℂ))
  letI := (HodgeAtoms.TautologicalLineBundleCPn.smoothTautologicalLineBundleCPn 1
    le_rfl).2.totalSpaceTopology
  letI := (HodgeAtoms.TautologicalLineBundleCPn.smoothTautologicalLineBundleCPn 1
    le_rfl).2.toFiberBundle
  letI := (HodgeAtoms.TautologicalLineBundleCPn.smoothTautologicalLineBundleCPn 1
    le_rfl).2.toVectorBundle
  letI := (HodgeAtoms.TautologicalLineBundleCPn.smoothTautologicalLineBundleCPn n
    hn).2.totalSpaceTopology
  letI := (HodgeAtoms.TautologicalLineBundleCPn.smoothTautologicalLineBundleCPn n
    hn).2.toFiberBundle
  have hlineₙ : ∀ p, Module.finrank ℂ ((fun p : Projectivization ℂ (Fin (n + 1) → ℂ) => ↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin (n + 1) → ℂ)) ℂ p) p) = 1 := fun p => by
    show Module.finrank ℂ (↥p.submodule →L[ℂ] ℂ) = 1
    rw [ContinuousLinearMap.dual_finrank_eq, Projectivization.finrank_submodule]
  have htwo : 2 ≤ n + 1 := by omega
  let v : (Fin 2 → ℂ) →ₗ[ℂ] (Fin (n + 1) → ℂ) :=
    Function.ExtendByZero.linearMap ℂ ℂ (Fin.castLE htwo)
  have hv : Function.Injective v := Function.extend_injective (Fin.castLE_injective htwo) 0
  let j : Projectivization ℂ (Fin 2 → ℂ) → Projectivization ℂ (Fin (n + 1) → ℂ) :=
    Projectivization.map v hv
  have hjcont : Continuous j :=
    Projectivization.continuous_map hv (LinearMap.continuous_of_finiteDimensional v)
  have hinj : Function.Injective (cohomologyMap ℤ 2
      (TopCat.ofHom (⟨j, hjcont⟩ : C(Projectivization ℂ (Fin 2 → ℂ),
        Projectivization ℂ (Fin (n + 1) → ℂ))))) := finiteProjectiveRestriction n hn
  have hjω : ContMDiff 𝓘(ℂ, Fin 1 → ℂ) 𝓘(ℂ, Fin n → ℂ) ω j :=
    Projectivization.contMDiff_map v hv ω
  have hjR : ContMDiff 𝓘(ℝ, Fin 1 → ℂ) 𝓘(ℝ, Fin n → ℂ) ∞ j := by
    have h := (hjω.restrictScalars ℝ).of_le (m := ∞) le_top
    simpa only [modelWithCornersSelf_restrictScalars] using h
  have hjSc : ContMDiff 𝓘(ℝ, Fin (2 * 1) → ℝ) 𝓘(ℝ, Fin (2 * n) → ℝ) ∞ j := by
    exact cpnJSmooth Φ1 Φn hjR
  let jf : ContMDiffMap 𝓘(ℝ, Fin (2 * 1) → ℝ) 𝓘(ℝ, Fin (2 * n) → ℝ)
      (Projectivization ℂ (Fin 2 → ℂ)) (Projectivization ℂ (Fin (n + 1) → ℂ)) ∞ :=
    ⟨j, hjSc⟩
  letI : ∀ p, Module ℝ ((jf *ᵖ (fun p : Projectivization ℂ (Fin (n + 1) → ℂ) => ↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin (n + 1) → ℂ)) ℂ p)) p) := fun p => Module.complexToReal _
  letI : VectorBundle ℝ ℂ (jf *ᵖ (fun p : Projectivization ℂ (Fin (n + 1) → ℂ) => ↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin (n + 1) → ℂ)) ℂ p)) := VectorBundle.pullback ℝ jf
  letI hVB1 : ContMDiffVectorBundle ∞ ℂ (jf *ᵖ (fun p : Projectivization ℂ (Fin (n + 1) → ℂ) => ↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin (n + 1) → ℂ)) ℂ p)) 𝓘(ℝ, Fin (2 * 1) → ℝ) :=
    ContMDiffVectorBundle.pullback ℂ (fun p : Projectivization ℂ (Fin (n + 1) → ℂ) => ↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin (n + 1) → ℂ)) ℂ p) 𝓘(ℝ, Fin (2 * 1) → ℝ) jf
  haveI : ∀ p, FiniteDimensional ℝ ((jf *ᵖ (fun p : Projectivization ℂ (Fin (n + 1) → ℂ) => ↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin (n + 1) → ℂ)) ℂ p)) p) := fun p => hfinn (j p)
  have hline1 : ∀ p, Module.finrank ℂ ((jf *ᵖ (fun p : Projectivization ℂ (Fin (n + 1) → ℂ) => ↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin (n + 1) → ℂ)) ℂ p)) p) = 1 := fun p => hlineₙ (j p)
  have hbnd := smoothBoundaryPullbackNaturality n 1 (2 * n) (2 * 1)
    (Projectivization ℂ (Fin (n + 1) → ℂ)) (Projectivization ℂ (Fin 2 → ℂ))
    j hjSc (fun p : Projectivization ℂ (Fin (n + 1) → ℂ) => ↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin (n + 1) → ℂ)) ℂ p) hlineₙ
  obtain ⟨o₁, ho₁, u₁, hu₁⟩ :=
    classifyingTransfer_complexOrientedThomData (2 * 1)
      (Projectivization ℂ (Fin 2 → ℂ)) (jf *ᵖ (fun p : Projectivization ℂ (Fin (n + 1) → ℂ) => ↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin (n + 1) → ℂ)) ℂ p)) hline1
  have hexists := cpnHexists
  obtain ⟨c, η, η', hc, hη, hη', hηη'⟩ := hexists
  letI : ∀ y, Module ℝ ((jf *ᵖ (fun p : Projectivization ℂ (Fin (n + 1) → ℂ) => ↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin (n + 1) → ℂ)) ℂ p)) y) :=
    fun y => Module.complexToReal _
  letI : FiberBundle ℂ (jf *ᵖ (fun p : Projectivization ℂ (Fin (n + 1) → ℂ) => ↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin (n + 1) → ℂ)) ℂ p)) :=
    FiberBundle.pullback _
  letI : VectorBundle ℝ ℂ (jf *ᵖ (fun p : Projectivization ℂ (Fin (n + 1) → ℂ) => ↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin (n + 1) → ℂ)) ℂ p)) :=
    VectorBundle.pullback ℝ jf
  letI : ContMDiffVectorBundle ∞ ℂ (jf *ᵖ (fun p : Projectivization ℂ (Fin (n + 1) → ℂ) => ↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin (n + 1) → ℂ)) ℂ p)) 𝓘(ℝ, Fin (2 * 1) → ℝ) :=
    ContMDiffVectorBundle.pullback ℂ
      (fun p : Projectivization ℂ (Fin (n + 1) → ℂ) =>
        ↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin (n + 1) → ℂ)) ℂ p)
      𝓘(ℝ, Fin (2 * 1) → ℝ) jf
  let κ : ∀ p : Projectivization ℂ (Fin 2 → ℂ),
      (↥(j p).submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin (n + 1) → ℂ)) ℂ (j p)) ≃ₗ[ℂ]
      (↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin 2 → ℂ)) ℂ p) := cpnKappa v hv
  letI := (HodgeAtoms.TautologicalLineBundleCPn.smoothTautologicalLineBundleCPn 1
    le_rfl).2.totalSpaceTopology
  letI := (HodgeAtoms.TautologicalLineBundleCPn.smoothTautologicalLineBundleCPn 1
    le_rfl).2.toFiberBundle
  letI := (HodgeAtoms.TautologicalLineBundleCPn.smoothTautologicalLineBundleCPn 1
    le_rfl).2.toVectorBundle
  have hVB1main := cpnVB1 (cpnChart Φ1) Φ1 rfl
    (VectorBundle.restrictScalars ℝ ℂ (ℂ →L[ℂ] ℂ)
      (fun p : Projectivization ℂ (Fin 2 → ℂ) =>
        ↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin 2 → ℂ)) ℂ p))
  have hκfwd := cpnKappaFwd hn htwo Φ1 Φn (VectorBundle.restrictScalars ℝ ℂ (ℂ →L[ℂ] ℂ) (fun p : Projectivization ℂ (Fin 2 → ℂ) => ↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin 2 → ℂ)) ℂ p)) hVB1main hjSc hjcont hTrivn
  have hκbwd := cpnKappaBwd hn htwo Φ1 Φn (VectorBundle.restrictScalars ℝ ℂ (ℂ →L[ℂ] ℂ) (fun p : Projectivization ℂ (Fin 2 → ℂ) => ↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin 2 → ℂ)) ℂ p)) hVB1main hjSc hjcont hTrivn
  have hnorm := hyperplaneLinePositiveNormalization
    (cpnChart Φ1) (jf *ᵖ (fun p : Projectivization ℂ (Fin (n + 1) → ℂ) => ↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin (n + 1) → ℂ)) ℂ p)) hline1
    κ hκfwd hκbwd c hc η hη η' hη' o₁ ho₁ u₁ hu₁
  obtain ⟨hb1, he1⟩ := hnorm
  have hidlift : ContMDiff (𝓘(ℝ, Fin (2 * 1) → ℝ).prod 𝓘(ℝ, ℂ))
      (𝓘(ℝ, Fin (2 * n) → ℝ).prod 𝓘(ℝ, ℂ)) ∞
      (fun z : TotalSpace ℂ (jf *ᵖ (fun p : Projectivization ℂ (Fin (n + 1) → ℂ) => ↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin (n + 1) → ℂ)) ℂ p)) =>
        (⟨j z.1, z.2⟩ : TotalSpace ℂ (fun p : Projectivization ℂ (Fin (n + 1) → ℂ) => ↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin (n + 1) → ℂ)) ℂ p))) := by
    intro z₀
    let En : Projectivization ℂ (Fin (n + 1) → ℂ) → Type := fun p =>
      ↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin (n + 1) → ℂ)) ℂ p
    let Ep : Projectivization ℂ (Fin 2 → ℂ) → Type := jf *ᵖ En
    apply (Bundle.contMDiffAt_totalSpace_iff
        (𝕜 := ℝ) (F := ℂ) (E := En)
        (HB := Fin (2 * n) → ℝ)
        (IB := 𝓘(ℝ, Fin (2 * n) → ℝ))
        (f := fun z : TotalSpace ℂ Ep => (⟨j z.1, z.2⟩ : TotalSpace ℂ En))
        (x₀ := z₀)).2
    refine ⟨(hjSc.contMDiffAt).comp z₀
        (Bundle.contMDiffAt_proj (𝕜 := ℝ) (F := ℂ) (E := Ep)
          (HB := Fin (2 * 1) → ℝ) (IB := 𝓘(ℝ, Fin (2 * 1) → ℝ)) (n := ∞) (p := z₀)), ?_⟩
    have h2 := (Bundle.contMDiffAt_totalSpace_iff
        (𝕜 := ℝ) (F := ℂ) (E := Ep)
        (HB := Fin (2 * 1) → ℝ)
        (IB := 𝓘(ℝ, Fin (2 * 1) → ℝ))
        (f := (id : TotalSpace ℂ Ep → TotalSpace ℂ Ep))
        (x₀ := z₀)).mp
      (contMDiffAt_id (n := ∞) (x := z₀)) |>.2
    refine h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => ?_)
    dsimp only [Ep, En]
    simp only [id_eq]
    have htriv : trivializationAt ℂ (jf *ᵖ (fun p : Projectivization ℂ (Fin (n + 1) → ℂ) => ↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin (n + 1) → ℂ)) ℂ p)) z₀.proj =
        (trivializationAt ℂ (fun p : Projectivization ℂ (Fin (n + 1) → ℂ) => ↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin (n + 1) → ℂ)) ℂ p) (j z₀.proj)).pullback jf :=
      FiberBundle.pullback_trivializationAt' jf z₀.proj
    rw [htriv, Bundle.Trivialization.pullback_apply]
    have hlift : Bundle.Pullback.lift (⇑jf) z = ⟨j z.proj, z.snd⟩ := rfl
    rw [hlift]
  have heul := classifyingTransfer_euler_comparison_naturality 1 n (2 * 1) (2 * n)
    (Projectivization ℂ (Fin 2 → ℂ)) (Projectivization ℂ (Fin (n + 1) → ℂ))
    (jf *ᵖ (fun p : Projectivization ℂ (Fin (n + 1) → ℂ) => ↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin (n + 1) → ℂ)) ℂ p)) hline1 (fun p : Projectivization ℂ (Fin (n + 1) → ℂ) => ↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin (n + 1) → ℂ)) ℂ p) hlineₙ j hjSc (fun p => LinearEquiv.refl ℂ _) hidlift
    o' ho' u' hu' o₁ ho₁ u₁ hu₁
  have cast_neg : ∀ {i j : ℕ} (h : i = j)
      (x : Cohomology ℤ (TopCat.of (Projectivization ℂ (Fin 2 → ℂ))) i),
      cast (congrArg (fun k => ↥(Cohomology ℤ (TopCat.of (Projectivization ℂ (Fin 2 → ℂ))) k)) h)
          (-x) =
        -cast (congrArg (fun k => ↥(Cohomology ℤ (TopCat.of (Projectivization ℂ (Fin 2 → ℂ))) k)) h)
          x := by
    intro i j h x
    cases h
    rfl
  apply hinj
  calc cohomologyMap ℤ 2 (TopCat.ofHom (⟨j, hjcont⟩ :
          C(Projectivization ℂ (Fin 2 → ℂ), Projectivization ℂ (Fin (n + 1) → ℂ))))
        ((AddEquiv.ofBijective
          (singularToConstantSheafCohomology n (Projectivization ℂ (Fin (n + 1) → ℂ)) 2)
          (singularToConstantSheafCohomology_bijective n
            (Projectivization ℂ (Fin (n + 1) → ℂ)) 2)).symm
          ((smoothExponentialSequenceAndTransitionClass (2 * n)
              (Projectivization ℂ (Fin (n + 1) → ℂ)) (fun p : Projectivization ℂ (Fin (n + 1) → ℂ) => ↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin (n + 1) → ℂ)) ℂ p) hlineₙ).1.2.1
            (smoothExponentialSequenceAndTransitionClass (2 * n)
              (Projectivization ℂ (Fin (n + 1) → ℂ)) (fun p : Projectivization ℂ (Fin (n + 1) → ℂ) => ↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin (n + 1) → ℂ)) ℂ p) hlineₙ).1.2.2))
      = (AddEquiv.ofBijective
          (singularToConstantSheafCohomology 1 (Projectivization ℂ (Fin 2 → ℂ)) 2)
          (singularToConstantSheafCohomology_bijective 1
            (Projectivization ℂ (Fin 2 → ℂ)) 2)).symm
          ((smoothExponentialSequenceAndTransitionClass (2 * 1)
              (Projectivization ℂ (Fin 2 → ℂ)) (jf *ᵖ (fun p : Projectivization ℂ (Fin (n + 1) → ℂ) => ↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin (n + 1) → ℂ)) ℂ p)) hline1).1.2.1
            (smoothExponentialSequenceAndTransitionClass (2 * 1)
              (Projectivization ℂ (Fin 2 → ℂ)) (jf *ᵖ (fun p : Projectivization ℂ (Fin (n + 1) → ℂ) => ↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin (n + 1) → ℂ)) ℂ p)) hline1).1.2.2) := hbnd
    _ = η := hb1
    _ = -cast (congrArg (fun k => ↥(Cohomology ℤ (TopCat.of (Projectivization ℂ (Fin 2 → ℂ))) k)) Complex.finrank_real_complex)
          ((cochainModelComparison ℤ (TopCat.of (Projectivization ℂ (Fin 2 → ℂ)))
            (finrank ℝ ℂ)).inv (-η')) := by
        have h1 : ((cochainModelComparison ℤ (TopCat.of (Projectivization ℂ (Fin 2 → ℂ)))
            (finrank ℝ ℂ)).inv) (-η') =
          -((cochainModelComparison ℤ (TopCat.of (Projectivization ℂ (Fin 2 → ℂ)))
            (finrank ℝ ℂ)).inv η') := map_neg _ _
        have hcn := cast_neg (i := finrank ℝ ℂ) (j := 2) Complex.finrank_real_complex
          ((cochainModelComparison ℤ (TopCat.of (Projectivization ℂ (Fin 2 → ℂ)))
            (finrank ℝ ℂ)).inv η')
        rw [h1]
        first
          | (rw [hcn, neg_neg]; exact hηη'.symm)
          | (simp only [hcn, neg_neg]; exact hηη'.symm)
          | (refine hηη'.symm.trans ?_; rw [hcn, neg_neg])
    _ = -cast (congrArg (fun k => ↥(Cohomology ℤ (TopCat.of (Projectivization ℂ (Fin 2 → ℂ))) k)) Complex.finrank_real_complex)
          ((cochainModelComparison ℤ (TopCat.of (Projectivization ℂ (Fin 2 → ℂ)))
            (finrank ℝ ℂ)).inv
            ((TauCeti.eulerClass (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ)
              ℂ (jf *ᵖ (fun p : Projectivization ℂ (Fin (n + 1) → ℂ) => ↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin (n + 1) → ℂ)) ℂ p)) (finrank ℝ ℂ)).hom u₁)) := by
        rw [he1]
    _ = -cohomologyMap ℤ 2 (TopCat.ofHom (⟨j, hjcont⟩ :
          C(Projectivization ℂ (Fin 2 → ℂ), Projectivization ℂ (Fin (n + 1) → ℂ))))
          (cast (congrArg (fun k => ↥(Cohomology ℤ (TopCat.of (Projectivization ℂ (Fin (n + 1) → ℂ))) k)) Complex.finrank_real_complex)
            ((cochainModelComparison ℤ (TopCat.of (Projectivization ℂ (Fin (n + 1) → ℂ)))
              (finrank ℝ ℂ)).inv
              ((TauCeti.eulerClass (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ)
                ℂ (fun p : Projectivization ℂ (Fin (n + 1) → ℂ) => ↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin (n + 1) → ℂ)) ℂ p) (finrank ℝ ℂ)).hom u'))) :=
        congrArg Neg.neg heul.symm
    _ = cohomologyMap ℤ 2 (TopCat.ofHom (⟨j, hjcont⟩ :
          C(Projectivization ℂ (Fin 2 → ℂ), Projectivization ℂ (Fin (n + 1) → ℂ))))
          (-cast (congrArg (fun k => ↥(Cohomology ℤ (TopCat.of (Projectivization ℂ (Fin (n + 1) → ℂ))) k)) Complex.finrank_real_complex)
            ((cochainModelComparison ℤ (TopCat.of (Projectivization ℂ (Fin (n + 1) → ℂ)))
              (finrank ℝ ℂ)).inv
              ((TauCeti.eulerClass (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ)
                ℂ (fun p : Projectivization ℂ (Fin (n + 1) → ℂ) => ↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin (n + 1) → ℂ)) ℂ p) (finrank ℝ ℂ)).hom u'))) := by
        rw [map_neg]

/-- On `CP^n` with its projective topology, for `n ≥ 1`, equip `P` with any compatible real smooth
manifold structure modeled on `Fin d → ℝ`. If a smooth complex line bundle `K` is smoothly
isomorphic, in both directions, to `O(1)` (the dual of the tautological line bundle), then the
smooth exponential boundary class of its transition class, carried to singular cohomology by the
canonical comparison, is minus the Tau Ceti Euler class of `K_ℝ` for every Thom class oriented by the complex
orientation. -/
@[blueprint "ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.hypersurface_gysin_class.zero_locus_class.exponential_sequence_c1_singular_comparison.smooth_exponential_boundary_is_euler_class.cpn_universal_case"]
theorem cpnUniversalCase (n : ℕ) (hn : 1 ≤ n) (d : ℕ)
    (instCS : ChartedSpace (Fin d → ℝ) (Projectivization ℂ (Fin (n + 1) → ℂ)))
    (K : Projectivization ℂ (Fin (n + 1) → ℂ) → Type)
    [∀ p, AddCommGroup (K p)] [∀ p, Module ℂ (K p)]
    [∀ p, TopologicalSpace (K p)] [TopologicalSpace (TotalSpace ℂ K)]
    [∀ p, FiniteDimensional ℝ (K p)]
    [FiberBundle ℂ K] [VectorBundle ℂ ℂ K] [VectorBundle ℝ ℂ K]
    (hline : ∀ p, Module.finrank ℂ (K p) = 1) :
    letI := instCS
    ∀ [IsManifold 𝓘(ℝ, Fin d → ℝ) ∞ (Projectivization ℂ (Fin (n + 1) → ℂ))]
      [ContMDiffVectorBundle ∞ ℂ K 𝓘(ℝ, Fin d → ℝ)],
    letI := (HodgeAtoms.TautologicalLineBundleCPn.smoothTautologicalLineBundleCPn n
      hn).2.totalSpaceTopology
    letI := (HodgeAtoms.TautologicalLineBundleCPn.smoothTautologicalLineBundleCPn n
      hn).2.toFiberBundle
    ∀ (ψ : ∀ p : Projectivization ℂ (Fin (n + 1) → ℂ), K p ≃ₗ[ℂ]
        (↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin (n + 1) → ℂ)) ℂ p)),
      ContMDiff (𝓘(ℝ, Fin d → ℝ).prod 𝓘(ℝ, ℂ))
          (𝓘(ℝ, Fin d → ℝ).prod 𝓘(ℝ, ℂ →L[ℂ] ℂ)) ∞
          (fun z : TotalSpace ℂ K => (⟨z.1, ψ z.1 z.2⟩ :
            TotalSpace (ℂ →L[ℂ] ℂ)
              (fun p : Projectivization ℂ (Fin (n + 1) → ℂ) =>
                ↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin (n + 1) → ℂ)) ℂ p))) →
        ContMDiff (𝓘(ℝ, Fin d → ℝ).prod 𝓘(ℝ, ℂ →L[ℂ] ℂ))
          (𝓘(ℝ, Fin d → ℝ).prod 𝓘(ℝ, ℂ)) ∞
          (fun z : TotalSpace (ℂ →L[ℂ] ℂ)
              (fun p : Projectivization ℂ (Fin (n + 1) → ℂ) =>
                ↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin (n + 1) → ℂ)) ℂ p) =>
            (⟨z.1, (ψ z.1).symm z.2⟩ : TotalSpace ℂ K)) →
    let cmp := (HodgeAtoms.sheafSingularComparisonWithChernClass n (Projectivization ℂ (Fin (n + 1) → ℂ)) (Bundle.Trivial (Projectivization ℂ (Fin (n + 1) → ℂ)) ℂ)).1 2
    let euler := TauCeti.eulerClass (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ)
      ℂ K (finrank ℝ ℂ)
    ∀ (o : OrientedRealVectorBundle (Projectivization ℂ (Fin (n + 1) → ℂ)) ℂ K
        (Fin (finrank ℝ ℂ)))
      (ho : ∀ (p : Projectivization ℂ (Fin (n + 1) → ℂ)) (e : K p ≃ₗ[ℂ] ℂ),
        Orientation.map (Fin (finrank ℝ ℂ)) (e.restrictScalars ℝ) (o.toVectorBundleOrientation p) =
          Complex.basisOneI.orientation.reindex ℝ ℂ (finCongr Complex.finrank_real_complex.symm))
      (u : (thomPair ℂ K).singularCohomology (ModuleCat.of ℤ ℤ) ℤ
        (ModuleCat.of ℤ ℤ) (finrank ℝ ℂ)) (hu : HodgeAtoms.IsOrientedThomClass o u),
      let eulerSing : (TopCat.of (Projectivization ℂ (Fin (n + 1) → ℂ))).singularCohomology
          (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) (finrank ℝ ℂ) := euler.hom u
      cmp ((smoothExponentialSequenceAndTransitionClass d
          (Projectivization ℂ (Fin (n + 1) → ℂ)) K hline).1.2.1
        (smoothExponentialSequenceAndTransitionClass d
          (Projectivization ℂ (Fin (n + 1) → ℂ)) K hline).1.2.2) =
        -cast (by rw [Complex.finrank_real_complex])
          ((cochainModelComparison ℤ (TopCat.of (Projectivization ℂ (Fin (n + 1) → ℂ)))
            (finrank ℝ ℂ)).inv eulerSing) := by
  intro instM instVB ψ hψ hψinv cmp euler o ho u hu
  letI := instCS
  letI := (HodgeAtoms.TautologicalLineBundleCPn.smoothTautologicalLineBundleCPn n
    hn).2.totalSpaceTopology
  letI := (HodgeAtoms.TautologicalLineBundleCPn.smoothTautologicalLineBundleCPn n
    hn).2.toFiberBundle
  letI := (HodgeAtoms.TautologicalLineBundleCPn.smoothTautologicalLineBundleCPn n
    hn).2.toVectorBundle
  obtain ⟨Φn, instCSn, hmann, topn, fibn, vecn, vecRn, hVBn, hfinn, hΦneq, hIndn,
    hRefln1, hRefln2, hTrivn⟩ := transportedDualTautCPn n hn
  obtain ⟨Φ1, instCS1, hman1comp, _, _, _, _, _, _, hΦ1eq, _, _, _, _⟩ :=
    transportedDualTautCPn 1 le_rfl
  subst hΦneq
  subst hΦ1eq
  letI : ChartedSpace (Fin n → ℂ) (Projectivization ℂ (Fin (n + 1) → ℂ)) :=
    Projectivization.instChartedSpace
  letI : ChartedSpace (Fin 1 → ℂ) (Projectivization ℂ (Fin 2 → ℂ)) :=
    Projectivization.instChartedSpace
  letI : ChartedSpace (Fin (2 * n) → ℝ) (Projectivization ℂ (Fin (n + 1) → ℂ)) :=
    Φn.toHomeomorph.chartedSpaceComp _
  letI : ChartedSpace (Fin (2 * 1) → ℝ) (Projectivization ℂ (Fin 2 → ℂ)) :=
    cpnChart Φ1
  letI := hmann
  have hman1 : IsManifold 𝓘(ℝ, Fin (2 * 1) → ℝ) ∞
      (Projectivization ℂ (Fin 2 → ℂ)) := by
    exact cpnManifold1 Φ1 hman1comp
  letI := hman1
  letI := topn
  letI := fibn
  letI := vecn
  letI := vecRn
  letI := hVBn
  letI : ∀ p, FiniteDimensional ℝ ((fun p : Projectivization ℂ (Fin (n + 1) → ℂ) => ↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin (n + 1) → ℂ)) ℂ p) p) := hfinn
  have hlineₙ : ∀ p, Module.finrank ℂ ((fun p : Projectivization ℂ (Fin (n + 1) → ℂ) => ↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin (n + 1) → ℂ)) ℂ p) p) = 1 := fun p => by
    show Module.finrank ℂ (↥p.submodule →L[ℂ] ℂ) = 1
    rw [ContinuousLinearMap.dual_finrank_eq, Projectivization.finrank_submodule]
  have hψcont : Continuous (fun z : TotalSpace ℂ K =>
      (⟨z.1, ψ z.1 z.2⟩ : TotalSpace ℂ (fun p : Projectivization ℂ (Fin (n + 1) → ℂ) => ↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin (n + 1) → ℂ)) ℂ p))) := by
    have hcont := hψ.continuous
    exact (hIndn.continuous_iff (f := fun z : TotalSpace ℂ K =>
      (⟨z.1, ψ z.1 z.2⟩ : TotalSpace ℂ (fun p : Projectivization ℂ (Fin (n + 1) → ℂ) => ↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin (n + 1) → ℂ)) ℂ p)))).mpr hcont
  obtain ⟨o', ho', u', hu'⟩ :=
    @classifyingTransfer_complexOrientedThomData (2 * n)
      (Projectivization ℂ (Fin (n + 1) → ℂ)) _ (Φn.toHomeomorph.chartedSpaceComp _) hmann
      (fun p : Projectivization ℂ (Fin (n + 1) → ℂ) => ↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin (n + 1) → ℂ)) ℂ p) _ _ _ topn hfinn fibn vecn vecRn hVBn hlineₙ
  have hort : ∀ p, Orientation.map (Fin (finrank ℝ ℂ))
      ((ψ p).restrictScalars ℝ : K p ≃ₗ[ℝ] (fun p : Projectivization ℂ (Fin (n + 1) → ℂ) => ↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin (n + 1) → ℂ)) ℂ p) p)
      (o.toVectorBundleOrientation p) = o'.toVectorBundleOrientation p := by
    intro p
    obtain ⟨i0, hi0⟩ := Projectivization.exists_mem_affineOpen p
    have hi0ne : p.rep i0 ≠ 0 := (Projectivization.mem_affineOpen_iff i0 p).1 hi0
    let repVec : ↥p.submodule := ⟨p.rep, by rw [Projectivization.submodule_eq]; exact Submodule.mem_span_singleton_self _⟩
    let hfun : (↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin (n + 1) → ℂ)) ℂ p) :=
      ((p.rep i0)⁻¹) • ((ContinuousLinearMap.proj i0).comp (Submodule.subtypeL p.submodule))
    have hhfun : hfun repVec = 1 := by
      simp [hfun, repVec, inv_mul_cancel₀ hi0ne]
    let e' : (↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin (n + 1) → ℂ)) ℂ p) ≃ₗ[ℂ] ℂ :=
      { toFun := fun g => g repVec
        map_add' := fun g₁ g₂ => rfl
        map_smul' := fun a g => rfl
        invFun := fun z => z • hfun
        left_inv := fun g => by
          apply ContinuousLinearMap.ext
          intro w
          have hw2 : w.1 ∈ Submodule.span ℂ {p.rep} := by
            rw [← Projectivization.submodule_eq]
            exact w.2
          obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 hw2
          have hw : w = a • repVec := Subtype.ext ha.symm
          rw [hw]
          simp [map_smul, hhfun, smul_eq_mul, mul_comm]
        right_inv := fun z => by
          simp [hhfun] }
    apply (Orientation.map (Fin (finrank ℝ ℂ)) (e'.restrictScalars ℝ)).injective
    have htrans : (((ψ p).trans e').restrictScalars ℝ) =
        ((ψ p).restrictScalars ℝ : K p ≃ₗ[ℝ] (fun p : Projectivization ℂ (Fin (n + 1) → ℂ) => ↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin (n + 1) → ℂ)) ℂ p) p).trans (e'.restrictScalars ℝ) := by
      ext v
      rfl
    have h1 := ho p ((ψ p).trans e')
    have h2 := ho' p e'
    rw [← Orientation.map_trans, ← htrans]
    exact h1.trans h2.symm
  have heulerE : (TauCeti.eulerClass (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ)
        ℂ (fun p : Projectivization ℂ (Fin (n + 1) → ℂ) => ↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin (n + 1) → ℂ)) ℂ p) (finrank ℝ ℂ)).hom u' =
      (TauCeti.eulerClass (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ)
        ℂ K (finrank ℝ ℂ)).hom u :=
    eulerInvariantContinuousEquiv K (fun p : Projectivization ℂ (Fin (n + 1) → ℂ) => ↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin (n + 1) → ℂ)) ℂ p) ψ hψcont o o' hort u hu u' hu'
  have hbridge : (AddEquiv.ofBijective
        (singularToConstantSheafCohomology n (Projectivization ℂ (Fin (n + 1) → ℂ)) 2)
        (singularToConstantSheafCohomology_bijective n
          (Projectivization ℂ (Fin (n + 1) → ℂ)) 2)).symm
        ((smoothExponentialSequenceAndTransitionClass d
            (Projectivization ℂ (Fin (n + 1) → ℂ)) K hline).1.2.1
          (smoothExponentialSequenceAndTransitionClass d
            (Projectivization ℂ (Fin (n + 1) → ℂ)) K hline).1.2.2) =
      (AddEquiv.ofBijective
        (singularToConstantSheafCohomology n (Projectivization ℂ (Fin (n + 1) → ℂ)) 2)
        (singularToConstantSheafCohomology_bijective n
          (Projectivization ℂ (Fin (n + 1) → ℂ)) 2)).symm
        ((smoothExponentialSequenceAndTransitionClass (2 * n)
            (Projectivization ℂ (Fin (n + 1) → ℂ)) (fun p : Projectivization ℂ (Fin (n + 1) → ℂ) => ↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin (n + 1) → ℂ)) ℂ p) hlineₙ).1.2.1
          (smoothExponentialSequenceAndTransitionClass (2 * n)
            (Projectivization ℂ (Fin (n + 1) → ℂ)) (fun p : Projectivization ℂ (Fin (n + 1) → ℂ) => ↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin (n + 1) → ℂ)) ℂ p) hlineₙ).1.2.2) :=
    @cmpSmoothBoundary_eq_of_continuous_equiv n d (2 * n)
      (Projectivization ℂ (Fin (n + 1) → ℂ)) _ _ _ _ _ instCS
      (Φn.toHomeomorph.chartedSpaceComp _) K _ _ _ _ _ _ _ _ hline (fun p : Projectivization ℂ (Fin (n + 1) → ℂ) => ↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin (n + 1) → ℂ)) ℂ p) _ _ _ _ _ _ _ _
      hlineₙ instM instVB hmann hVBn ψ hψcont
  have hjR : ContMDiff 𝓘(ℝ, Fin 1 → ℂ) 𝓘(ℝ, Fin n → ℂ) ∞
      (Projectivization.map (Function.ExtendByZero.linearMap ℂ ℂ
        (Fin.castLE (show 2 ≤ n + 1 by omega)))
        (Function.extend_injective (Fin.castLE_injective _) 0)) := by
    have hjω : ContMDiff 𝓘(ℂ, Fin 1 → ℂ) 𝓘(ℂ, Fin n → ℂ) ω
        (Projectivization.map (Function.ExtendByZero.linearMap ℂ ℂ
          (Fin.castLE (show 2 ≤ n + 1 by omega)))
          (Function.extend_injective (Fin.castLE_injective _) 0)) :=
      Projectivization.contMDiff_map _ _ ω
    have h := (hjω.restrictScalars ℝ).of_le (m := ∞) le_top
    simpa only [modelWithCornersSelf_restrictScalars] using h
  have hjSc : ContMDiff 𝓘(ℝ, Fin (2 * 1) → ℝ) 𝓘(ℝ, Fin (2 * n) → ℝ) ∞
      (Projectivization.map (Function.ExtendByZero.linearMap ℂ ℂ
        (Fin.castLE (show 2 ≤ n + 1 by omega)))
        (Function.extend_injective (Fin.castLE_injective _) 0)) := by
    exact cpnJSmooth Φ1 Φn hjR
  have hjcont : Continuous (Projectivization.map (Function.ExtendByZero.linearMap ℂ ℂ
      (Fin.castLE (show 2 ≤ n + 1 by omega)))
      (Function.extend_injective (Fin.castLE_injective _) 0)) := hjSc.continuous
  have hgoalSc := cpnGoalSc hn (by omega) Φ1 Φn o' ho' u' hu' hlineₙ hjSc hjcont hTrivn
  show (AddEquiv.ofBijective
        (singularToConstantSheafCohomology n (Projectivization ℂ (Fin (n + 1) → ℂ)) 2)
        (singularToConstantSheafCohomology_bijective n
          (Projectivization ℂ (Fin (n + 1) → ℂ)) 2)).symm
        ((smoothExponentialSequenceAndTransitionClass d
            (Projectivization ℂ (Fin (n + 1) → ℂ)) K hline).1.2.1
          (smoothExponentialSequenceAndTransitionClass d
            (Projectivization ℂ (Fin (n + 1) → ℂ)) K hline).1.2.2) =
      -cast (by rw [Complex.finrank_real_complex])
        ((cochainModelComparison ℤ (TopCat.of (Projectivization ℂ (Fin (n + 1) → ℂ)))
          (finrank ℝ ℂ)).inv
          ((TauCeti.eulerClass (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ)
            ℂ K (finrank ℝ ℂ)).hom u))
  rw [hbridge, ← heulerE]
  exact hgoalSc

end HodgeAtoms
