module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».relative_homology_tau_ceti_comparison
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Basic
public import HodgeConjecture.Lemmas.AlgebraicTopology.LocalHomology.EuclideanVanishing
public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.Geometry.Manifold.Instances.Sphere
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.integral_homology_and_kronecker_pairing_public.homologyComparison
public import HodgeConjecture.Lemmas.AlgebraicTopology.LocalHomology.ChartFundamentalClass
public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import Mathlib.Algebra.DirectSum.Internal
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.CategoryTheory.Extensive
public import Mathlib.CategoryTheory.Monoidal.CommMon_

public section

open CategoryTheory Limits AlgebraicTopology.Singular

namespace HodgeAtoms

/-- The unit sphere for the product maximum norm on `Fin d → ℝ` is homeomorphic to the
Euclidean unit sphere in dimension `d`. -/
@[blueprint "ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.poincare_cup_product_nondegenerate.oriented_fundamental_class_normalization.local_field_orientation_generator.integral_local_homology_vanishes_below.euclidean_integral_local_homology_vanishes_below.integral_punctured_homology_below_dimension.integral_unit_sphere_homology_vanishes_below_dimension.cube_boundary_euclidean_sphere_homeomorph"]
theorem cubeBoundaryHomeomorphicToEuclideanUnitSphere (d : ℕ) :
    Nonempty (Metric.sphere (0 : Fin d → ℝ) 1 ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) := by
  let e : EuclideanSpace ℝ (Fin d) ≃L[ℝ] (Fin d → ℝ) :=
    EuclideanSpace.equiv (Fin d) ℝ
  have norm_pi (x : Metric.sphere (0 : Fin d → ℝ) 1) : ‖(x : Fin d → ℝ)‖ = 1 := by
    simp
  have norm_euclidean (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
      ‖(x : EuclideanSpace ℝ (Fin d))‖ = 1 := by
      simp
  have e_symm_ne (x : Metric.sphere (0 : Fin d → ℝ) 1) :
      e.symm (x : Fin d → ℝ) ≠ 0 := by
    intro hx
    have hx' : (x : Fin d → ℝ) = 0 := by
      apply e.symm.injective
      simpa using hx
    have hxnorm := norm_pi x
    rw [hx'] at hxnorm
    norm_num at hxnorm
  have e_ne (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
      e (x : EuclideanSpace ℝ (Fin d)) ≠ 0 := by
    intro hx
    have hx' : (x : EuclideanSpace ℝ (Fin d)) = 0 := by
      apply e.injective
      simpa using hx
    have hxnorm := norm_euclidean x
    rw [hx'] at hxnorm
    norm_num at hxnorm
  have e_symm_norm_pos (x : Metric.sphere (0 : Fin d → ℝ) 1) :
      0 < ‖e.symm (x : Fin d → ℝ)‖ := norm_pos_iff.mpr (e_symm_ne x)
  have e_norm_pos (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
      0 < ‖e (x : EuclideanSpace ℝ (Fin d))‖ := norm_pos_iff.mpr (e_ne x)
  let h : Metric.sphere (0 : Fin d → ℝ) 1 ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := {
    toFun := fun x => ⟨‖e.symm (x : Fin d → ℝ)‖⁻¹ • e.symm (x : Fin d → ℝ), by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr (e_symm_norm_pos x))]
      exact inv_mul_cancel₀ (ne_of_gt (e_symm_norm_pos x))⟩
    invFun := fun y => ⟨‖e (y : EuclideanSpace ℝ (Fin d))‖⁻¹ •
        e (y : EuclideanSpace ℝ (Fin d)), by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr (e_norm_pos y))]
      exact inv_mul_cancel₀ (ne_of_gt (e_norm_pos y))⟩
    left_inv := by
      intro x
      apply Subtype.ext
      change ‖e (‖e.symm (x : Fin d → ℝ)‖⁻¹ • e.symm (x : Fin d → ℝ))‖⁻¹ •
        e (‖e.symm (x : Fin d → ℝ)‖⁻¹ • e.symm (x : Fin d → ℝ)) = x
      have heq : e (‖e.symm (x : Fin d → ℝ)‖⁻¹ • e.symm (x : Fin d → ℝ)) =
          ‖e.symm (x : Fin d → ℝ)‖⁻¹ • x := by simp
      have hnorm : ‖e (‖e.symm (x : Fin d → ℝ)‖⁻¹ • e.symm (x : Fin d → ℝ))‖ =
          ‖e.symm (x : Fin d → ℝ)‖⁻¹ := by
        rw [heq, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (e_symm_norm_pos x)),
          norm_pi]
        simp
      rw [hnorm, heq]
      simp only [inv_inv, smul_smul]
      simp [ne_of_gt (e_symm_norm_pos x)]
    right_inv := by
      intro y
      apply Subtype.ext
      change ‖e.symm (‖e (y : EuclideanSpace ℝ (Fin d))‖⁻¹ •
        e (y : EuclideanSpace ℝ (Fin d)))‖⁻¹ •
        e.symm (‖e (y : EuclideanSpace ℝ (Fin d))‖⁻¹ •
          e (y : EuclideanSpace ℝ (Fin d))) = y
      have heq : e.symm (‖e (y : EuclideanSpace ℝ (Fin d))‖⁻¹ •
          e (y : EuclideanSpace ℝ (Fin d))) = ‖e (y : EuclideanSpace ℝ (Fin d))‖⁻¹ • y := by
        simp
      have hnorm : ‖e.symm (‖e (y : EuclideanSpace ℝ (Fin d))‖⁻¹ •
          e (y : EuclideanSpace ℝ (Fin d)))‖ = ‖e (y : EuclideanSpace ℝ (Fin d))‖⁻¹ := by
        rw [heq, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (e_norm_pos y)),
          norm_euclidean]
        simp
      rw [hnorm, heq]
      simp only [inv_inv, smul_smul]
      simp [ne_of_gt (e_norm_pos y)]
    continuous_toFun := by
      apply Continuous.subtype_mk
      have hnorm : Continuous (fun x : Metric.sphere (0 : Fin d → ℝ) 1 =>
          ‖e.symm (x : Fin d → ℝ)‖) := (e.symm.continuous.norm).comp continuous_subtype_val
      have hinv : Continuous (fun x : Metric.sphere (0 : Fin d → ℝ) 1 =>
          ‖e.symm (x : Fin d → ℝ)‖⁻¹) := hnorm.inv₀ (fun x => ne_of_gt (e_symm_norm_pos x))
      exact hinv.smul ((e.symm.continuous.comp continuous_subtype_val))
    continuous_invFun := by
      apply Continuous.subtype_mk
      have hnorm : Continuous (fun y : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 =>
          ‖e (y : EuclideanSpace ℝ (Fin d))‖) := (e.continuous.norm).comp continuous_subtype_val
      have hinv : Continuous (fun y : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 =>
          ‖e (y : EuclideanSpace ℝ (Fin d))‖⁻¹) := hnorm.inv₀ (fun y => ne_of_gt (e_norm_pos y))
      exact hinv.smul (e.continuous.comp continuous_subtype_val)
  }
  exact ⟨h⟩

/-- The degree-zero integral singular homology of the Euclidean unit sphere in every
dimension at least two is isomorphic to the integers. -/
@[blueprint "ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.poincare_cup_product_nondegenerate.oriented_fundamental_class_normalization.local_field_orientation_generator.integral_local_homology_vanishes_below.euclidean_integral_local_homology_vanishes_below.integral_punctured_homology_below_dimension.integral_unit_sphere_homology_vanishes_below_dimension.euclidean_unit_sphere_integral_homology_computation.degree_zero"]
theorem euclideanUnitSphereHomology_degreeZero (d : ℕ) (hd : 2 ≤ d) :
    Nonempty (Homology ℤ (TopCat.of (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)) 0 ≅
      ModuleCat.of ℤ ℤ) := by
  let : CategoryTheory.Limits.HasCoproducts.{0} (ModuleCat.{0} ℤ) :=
    ⟨fun I => ModuleCat.hasColimitsOfShape ℤ (CategoryTheory.Discrete I)⟩
  have hdim : 1 < Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := by
    simpa using (lt_of_lt_of_le (by decide : 1 < 2) hd)
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin d)) :=
    Module.one_lt_rank_of_one_lt_finrank hdim
  have hpath : IsPathConnected (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    isPathConnected_sphere hrank 0 (by norm_num)
  let iso : Homology ℤ (TopCat.of (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)) 0 ≅
      ModuleCat.of ℤ ℤ := by
    letI : PathConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :=
      isPathConnected_iff_pathConnectedSpace.mp hpath
    exact asIso (TopCat.singularHomology₀ε
      (TopCat.of (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)) (ModuleCat.of ℤ ℤ))
  exact ⟨iso⟩

/-- The one-dimensional integral homology of the max-norm unit sphere in `Fin 2 → ℝ` is
additively equivalent to `ℤ`; this is the square-boundary base case. -/
@[blueprint "ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.poincare_cup_product_nondegenerate.oriented_fundamental_class_normalization.local_field_orientation_generator.integral_local_homology_vanishes_below.euclidean_integral_local_homology_vanishes_below.integral_punctured_homology_below_dimension.integral_unit_sphere_homology_vanishes_below_dimension.euclidean_unit_sphere_integral_homology_computation.top_degree.cube_boundary_top_integral_homology.square_boundary_base"]
theorem cubeBoundaryIntegralHomology_squareBase :
    Nonempty (AlgebraicTopology.Singular.IntegralSingularHomology 1
      (Metric.sphere (0 : Fin 2 → ℝ) 1) ≃+ ℤ) := by
  let E := EuclideanSpace ℝ (Fin 2)
  have hE : Module.finrank ℝ E = 2 := by simp [E]
  have hnorm (i : Fin 2) : ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)]
    simp
  let p : Metric.sphere (0 : E) 1 :=
    ⟨EuclideanSpace.single 0 (1 : ℝ), by rw [mem_sphere_zero_iff_norm]; exact hnorm 0⟩
  let x : Metric.sphere (0 : E) 1 :=
    ⟨EuclideanSpace.single 1 (1 : ℝ), by rw [mem_sphere_zero_iff_norm]; exact hnorm 1⟩
  have hp0 : (p : E) 0 = 1 := by simp [p, EuclideanSpace.single]
  have hx0 : (x : E) 0 = 0 := by simp [x, EuclideanSpace.single]
  have hnegp0 : ((-p : Metric.sphere (0 : E) 1) : E) 0 = -1 := by
    change -((p : E) 0) = -1
    rw [hp0]
  have hx : x ∈ ({p}ᶜ ∩ {-p}ᶜ : Set (Metric.sphere (0 : E) 1)) := by
    simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_singleton_iff]
    constructor
    · intro h
      have h0 := congrArg (fun y : E => y 0) (congrArg Subtype.val h)
      rw [hx0, hp0] at h0
      norm_num at h0
    · intro h
      have h0 := congrArg (fun y : E => y 0) (congrArg Subtype.val h)
      rw [hx0, hnegp0] at h0
      norm_num at h0
  obtain ⟨hhomeo⟩ := cubeBoundaryHomeomorphicToEuclideanUnitSphere 2
  let hcube : IntegralSingularHomology 1 (Metric.sphere (0 : Fin 2 → ℝ) 1) ≃+
      IntegralSingularHomology 1 (Metric.sphere (0 : E) 1) :=
    integralSingularHomologyEquivOfHomotopyEquiv 1 hhomeo.toHomotopyEquiv
  let hcomparison := HodgeAtoms.IntegralKronecker.homologyComparison
    (TopCat.of (Metric.sphere (0 : E) 1)) 1
  let hcircle := (TauCeti.singularHomologySphereOneIso
    (ModuleCat.of ℤ ℤ) hE hx).toLinearEquiv.toAddEquiv
  exact ⟨hcube.trans (hcomparison.trans hcircle)⟩

/-- Mayer–Vietoris for the upper and lower halves of the max-norm cube boundary identifies
top-degree integral homology in dimension `d` with top-degree integral homology of its equator,
which is the max-norm cube boundary in dimension `d - 1`. -/
@[blueprint "ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.poincare_cup_product_nondegenerate.oriented_fundamental_class_normalization.local_field_orientation_generator.integral_local_homology_vanishes_below.euclidean_integral_local_homology_vanishes_below.integral_punctured_homology_below_dimension.integral_unit_sphere_homology_vanishes_below_dimension.euclidean_unit_sphere_integral_homology_computation.top_degree.cube_boundary_top_integral_homology.mayer_vietoris_step"]
theorem cubeBoundaryIntegralHomology_mayerVietorisStep (d k : ℕ) (hd : 2 < d)
    (hk : k + 1 = d) :
    Nonempty (AlgebraicTopology.Singular.IntegralSingularHomology k
      (Metric.sphere (0 : Fin d → ℝ) 1) ≃+
      AlgebraicTopology.Singular.IntegralSingularHomology (k - 1)
        (Metric.sphere (0 : Fin (d - 1) → ℝ) 1)) := by
  let : CategoryTheory.Limits.HasCoproducts.{0} AddCommGrpCat.{0} :=
    ⟨fun _ => AddCommGrpCat.hasColimitsOfShape⟩
  classical
  have hk0 : k ≠ 0 := by omega
  have hkm0 : k - 1 ≠ 0 := by omega
  have hContractible (Y : Type) [TopologicalSpace Y] (hc : ContractibleSpace Y)
      (j : ℕ) (hj : j ≠ 0) :
      IsZero (((AlgebraicTopology.singularHomologyFunctor AddCommGrpCat j).obj
        (AddCommGrpCat.of ℤ)).obj (TopCat.of Y)) := by
    have hz := AlgebraicTopology.isZero_singularHomologyFunctor_of_totallyDisconnectedSpace
      AddCommGrpCat j (AddCommGrpCat.of ℤ) (TopCat.of Unit) hj
    have hu : Subsingleton (IntegralSingularHomology j Unit) :=
      AddCommGrpCat.isZero_iff_subsingleton.mp hz
    let e := integralSingularHomologyEquivOfHomotopyEquiv j hc.hequiv_unit'.some
    exact AddCommGrpCat.isZero_iff_subsingleton.mpr
      ((Equiv.subsingleton_congr e.toEquiv).mpr hu)
  let E := EuclideanSpace ℝ (Fin d)
  obtain ⟨v, hv⟩ := Module.finrank_pos_iff_exists_ne_zero.1
    (show 0 < Module.finrank ℝ E by simp [E]; omega)
  let N : Metric.sphere (0 : E) 1 := ⟨‖v‖⁻¹ • v, by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.2 hv)⟩
  have hN : ‖(N : E)‖ = 1 := norm_eq_of_mem_sphere N
  have hN' : ‖((-N : Metric.sphere (0 : E) 1) : E)‖ = 1 :=
    norm_eq_of_mem_sphere (-N)
  have hN0 : (N : E) ≠ 0 := ne_zero_of_mem_unit_sphere N
  have hneg : -N ≠ N := by
    intro h
    have h' : -(N : E) = N := congrArg Subtype.val h
    have h2 : (2 : ℝ) • (N : E) = 0 := by
      rw [two_smul]
      nth_rewrite 1 [← h']
      exact neg_add_cancel _
    exact hN0 ((smul_eq_zero.1 h2).resolve_left two_ne_zero)
  let X : TopCat.{0} := TopCat.of (Metric.sphere (0 : E) 1)
  let S : Set X := {N}ᶜ
  let T : Set X := {-N}ᶜ
  let : Fact (Module.finrank ℝ E = (d - 1) + 1) := ⟨by simp [E]; omega⟩
  have hF : Module.finrank ℝ (ℝ ∙ (N : E))ᗮ = d - 1 :=
    Submodule.finrank_orthogonal_span_singleton hN0
  let eS : S ≃ₜ (ℝ ∙ (N : E))ᗮ :=
    (Homeomorph.setCongr (stereographic_source hN).symm).trans
      ((stereographic hN).toHomeomorphSourceTarget.trans
        ((Homeomorph.setCongr (stereographic_target hN)).trans (Homeomorph.Set.univ _)))
  let eT : T ≃ₜ (ℝ ∙ ((-N : Metric.sphere (0 : E) 1) : E))ᗮ :=
    (Homeomorph.setCongr (stereographic_source hN').symm).trans
      ((stereographic hN').toHomeomorphSourceTarget.trans
        ((Homeomorph.setCongr (stereographic_target hN')).trans (Homeomorph.Set.univ _)))
  have hcS : ContractibleSpace S := eS.contractibleSpace
  have hcT : ContractibleSpace T := eT.contractibleSpace
  have hnegS : -N ∈ S := hneg
  have hzero : eS ⟨-N, hnegS⟩ = 0 := stereographic_apply_neg N
  have hiff : ∀ x : S, x.1 ∈ T ↔ eS x ∈ ({0}ᶜ : Set (ℝ ∙ (N : E))ᗮ) := by
    intro x
    constructor
    · intro hx h0
      exact hx (congrArg Subtype.val (eS.injective (h0.trans hzero.symm)))
    · intro hx hxT
      exact hx (by rw [show x = ⟨-N, hnegS⟩ from Subtype.ext hxT]; exact hzero)
  let eST : {x : S | x.1 ∈ T} ≃ₜ ({0}ᶜ : Set (ℝ ∙ (N : E))ᗮ) := eS.subtype hiff
  let eNested : {x : X | x ∈ Set.inter S T} ≃ₜ {x : S | x.1 ∈ T} := {
    toEquiv := Equiv.Set.sep S (· ∈ T)
    continuous_toFun := by
      change Continuous (fun x : {x : X | x ∈ Set.inter S T} =>
        (⟨⟨x, x.2.1⟩, x.2.2⟩ : {x : S | x.1 ∈ T}))
      fun_prop
    continuous_invFun := by
      change Continuous (fun x : {x : S | x.1 ∈ T} =>
        (⟨x.1.1, ⟨x.1.2, x.2⟩⟩ : {x : X | x ∈ Set.inter S T}))
      fun_prop }
  let eI := eNested.trans eST
  have hcover : S ∪ T = Set.univ := by
    refine Set.eq_univ_of_forall fun x => ?_
    by_cases hx : x = N
    · exact Or.inr (by rw [hx]; exact fun h => hneg h.symm)
    · exact Or.inl hx
  let hU : IsOpen S := isOpen_compl_singleton
  let hV : IsOpen T := isOpen_compl_singleton
  have hpieces (j : ℕ) (hj : j ≠ 0) :
      IsZero ((TopCat.toSSet.obj (TopCat.of S)).homology (AddCommGrpCat.of ℤ) j ⊞
        (TopCat.toSSet.obj (TopCat.of T)).homology (AddCommGrpCat.of ℤ) j) :=
    (biprod_isZero_iff _ _).2
      ⟨hContractible S hcS j hj, hContractible T hcT j hj⟩
  let δ := TopCat.mayerVietorisδ (AddCommGrpCat.of ℤ) hU hV hcover
    k (k - 1) (by omega)
  have hmono : Mono δ := by
    let c : ShortComplex AddCommGrpCat := ShortComplex.mk
      (SSet.mayerVietorisFromBiprod (AddCommGrpCat.of ℤ)
        (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal S)))
        (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal T))) k) δ
      (TopCat.mayerVietorisFromBiprod_δ (AddCommGrpCat.of ℤ) hU hV hcover
        k (k - 1) (by omega))
    have hc : c.Exact := TopCat.mayerVietoris_exact₃ (AddCommGrpCat.of ℤ)
      hU hV hcover k (k - 1) (by omega)
    exact hc.mono_g ((hpieces k hk0).eq_of_src _ _)
  have hepi : Epi δ := by
    let c : ShortComplex AddCommGrpCat := ShortComplex.mk δ
      (SSet.mayerVietorisToBiprod (AddCommGrpCat.of ℤ)
        (TopCat.toSSet.map (TopCat.ofHom
          (ContinuousMap.inclusion (Set.inter_subset_left (s := S) (t := T)))))
        (TopCat.toSSet.map (TopCat.ofHom
          (ContinuousMap.inclusion (Set.inter_subset_right (s := S) (t := T))))) (k - 1))
      (TopCat.mayerVietorisδ_toBiprod (AddCommGrpCat.of ℤ) hU hV hcover
        k (k - 1) (by omega))
    have hc : c.Exact := TopCat.mayerVietoris_exact₁ (AddCommGrpCat.of ℤ)
      hU hV hcover k (k - 1) (by omega)
    exact hc.epi_f ((hpieces (k - 1) hkm0).eq_of_tgt _ _)
  let : IsIso δ := isIso_of_mono_of_epi δ
  let hMV : IntegralSingularHomology k (Metric.sphere (0 : E) 1) ≃+
      IntegralSingularHomology (k - 1) (Set.inter S T) :=
    (asIso δ).addCommGroupIsoToAddEquiv
  let eF : (ℝ ∙ (N : E))ᗮ ≃L[ℝ] (Fin (d - 1) → ℝ) :=
    ContinuousLinearEquiv.ofFinrankEq (by simpa using hF)
  let eComp : ({0}ᶜ : Set (ℝ ∙ (N : E))ᗮ) ≃ₜ
      ({0}ᶜ : Set (Fin (d - 1) → ℝ)) := eF.toHomeomorph.subtype (by
    intro x
    change x ≠ 0 ↔ eF x ≠ 0
    exact eF.map_ne_zero_iff.symm)
  let hRadial : ContinuousMap.HomotopyEquiv (Metric.sphere (0 : Fin (d - 1) → ℝ) 1)
      (Set.univ \ {0} : Set (Fin (d - 1) → ℝ)) :=
    (starConvex_univ (𝕜 := ℝ) (0 : Fin (d - 1) → ℝ)).sphereHomotopyEquiv
      (by norm_num : (0 : ℝ) < 1) (Set.subset_univ _)
  let eDiff : (Set.univ \ {0} : Set (Fin (d - 1) → ℝ)) ≃ₜ
      ({0}ᶜ : Set (Fin (d - 1) → ℝ)) := Homeomorph.setCongr
        (Set.compl_eq_univ_sdiff (s := ({0} : Set (Fin (d - 1) → ℝ)))).symm
  let hEquator : ContinuousMap.HomotopyEquiv (Set.inter S T)
      (Metric.sphere (0 : Fin (d - 1) → ℝ) 1) :=
    ((eI.trans eComp).toHomotopyEquiv.trans eDiff.symm.toHomotopyEquiv).trans hRadial.symm
  obtain ⟨hCube⟩ := cubeBoundaryHomeomorphicToEuclideanUnitSphere d
  let hSource := integralSingularHomologyEquivOfHomotopyEquiv k hCube.toHomotopyEquiv
  let hTarget := integralSingularHomologyEquivOfHomotopyEquiv (k - 1) hEquator
  exact ⟨(hSource.trans hMV).trans hTarget⟩

/-- The top-degree integral singular homology of the product max-norm unit sphere in `Fin d → ℝ`
is additively equivalent to the integers. -/
@[blueprint "ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.poincare_cup_product_nondegenerate.oriented_fundamental_class_normalization.local_field_orientation_generator.integral_local_homology_vanishes_below.euclidean_integral_local_homology_vanishes_below.integral_punctured_homology_below_dimension.integral_unit_sphere_homology_vanishes_below_dimension.euclidean_unit_sphere_integral_homology_computation.top_degree.cube_boundary_top_integral_homology"]
theorem cubeBoundaryIntegralHomology_topDegree (d k : ℕ) (hd : 2 ≤ d) (hk : k + 1 = d) :
    Nonempty (AlgebraicTopology.Singular.IntegralSingularHomology k
      (Metric.sphere (0 : Fin d → ℝ) 1) ≃+ ℤ) := by
  have hgen : ∀ n : ℕ, 2 ≤ n → ∀ j : ℕ, j + 1 = n →
      Nonempty (AlgebraicTopology.Singular.IntegralSingularHomology j
        (Metric.sphere (0 : Fin n → ℝ) 1) ≃+ ℤ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
        intro hn j hj
        by_cases hn2 : n = 2
        · subst n
          have hj1 : j = 1 := by omega
          subst j
          exact cubeBoundaryIntegralHomology_squareBase
        · have hn3 : 2 < n := by omega
          have hnprev : 2 ≤ n - 1 := by omega
          have hjprev : (j - 1) + 1 = n - 1 := by omega
          obtain ⟨hstep⟩ := cubeBoundaryIntegralHomology_mayerVietorisStep n j hn3 hj
          obtain ⟨hprev⟩ := ih (n - 1) (by omega) hnprev (j - 1) hjprev
          exact ⟨hstep.trans hprev⟩
  exact hgen d hd k hk

/-- The top-degree integral singular homology of the Euclidean unit sphere is isomorphic to
the integers. -/
@[blueprint "ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.poincare_cup_product_nondegenerate.oriented_fundamental_class_normalization.local_field_orientation_generator.integral_local_homology_vanishes_below.euclidean_integral_local_homology_vanishes_below.integral_punctured_homology_below_dimension.integral_unit_sphere_homology_vanishes_below_dimension.euclidean_unit_sphere_integral_homology_computation.top_degree"]
theorem euclideanUnitSphereHomology_topDegree (d k : ℕ) (hd : 2 ≤ d) (hk : k + 1 = d) :
    Nonempty (Homology ℤ (TopCat.of (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)) k ≅
      ModuleCat.of ℤ ℤ) := by
  let : CategoryTheory.Limits.HasCoproducts.{0} (ModuleCat.{0} ℤ) :=
    ⟨fun I => ModuleCat.hasColimitsOfShape ℤ (CategoryTheory.Discrete I)⟩
  obtain ⟨hhomeo⟩ := cubeBoundaryHomeomorphicToEuclideanUnitSphere d
  obtain ⟨hboundary⟩ := cubeBoundaryIntegralHomology_topDegree d k hd hk
  let hcomparison := HodgeAtoms.IntegralKronecker.homologyComparison
    (TopCat.of (Metric.sphere (0 : Fin d → ℝ) 1)) k
  let hadd : Homology ℤ (TopCat.of (Metric.sphere (0 : Fin d → ℝ) 1)) k ≃+ ℤ :=
    hcomparison.symm.trans hboundary
  let hlinear : Homology ℤ (TopCat.of (Metric.sphere (0 : Fin d → ℝ) 1)) k ≃ₗ[ℤ] ℤ :=
    hadd.toIntLinearEquiv
  let hcube : Homology ℤ (TopCat.of (Metric.sphere (0 : Fin d → ℝ) 1)) k ≅
      ModuleCat.of ℤ ℤ := hlinear.toModuleIso
  let F := (AlgebraicTopology.singularHomologyFunctor (ModuleCat ℤ) k).obj
    (ModuleCat.of ℤ ℤ)
  have hspace : Homology ℤ (TopCat.of (Metric.sphere (0 : Fin d → ℝ) 1)) k ≅
      Homology ℤ (TopCat.of (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)) k :=
    F.mapIso (TopCat.isoOfHomeo hhomeo)
  exact ⟨hspace.symm.trans hcube⟩

/-- In every positive degree other than the top degree, the integral singular homology of the
Euclidean unit sphere is isomorphic to the zero integer module. -/
@[blueprint "ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.poincare_cup_product_nondegenerate.oriented_fundamental_class_normalization.local_field_orientation_generator.integral_local_homology_vanishes_below.euclidean_integral_local_homology_vanishes_below.integral_punctured_homology_below_dimension.integral_unit_sphere_homology_vanishes_below_dimension.euclidean_unit_sphere_integral_homology_computation.other_degree"]
theorem euclideanUnitSphereHomology_otherDegree (d k : ℕ) (hd : 2 ≤ d) (hk0 : k ≠ 0)
    (hktop : k + 1 ≠ d) :
    Nonempty (Homology ℤ (TopCat.of (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)) k ≅
      ModuleCat.of ℤ (ZMod 1)) := by
  let : CategoryTheory.Limits.HasCoproducts.{0} AddCommGrpCat.{0} :=
    ⟨fun _ => AddCommGrpCat.hasColimitsOfShape⟩
  let : CategoryTheory.Limits.HasCoproducts.{0} (ModuleCat.{0} ℤ) :=
    ⟨fun I => ModuleCat.hasColimitsOfShape ℤ (CategoryTheory.Discrete I)⟩
  have hContractible (Y : Type) [TopologicalSpace Y] (hc : ContractibleSpace Y)
      (k : ℕ) (hk : k ≠ 0) : IsZero (Homology ℤ (TopCat.of Y) k) := by
    let e := hc.hequiv_unit'.some
    let F := (AlgebraicTopology.singularHomologyFunctor AddCommGrpCat k).obj
      (AddCommGrpCat.of ℤ)
    let f : TopCat.of Y ⟶ TopCat.of Unit := TopCat.ofHom e.toFun
    let g : TopCat.of Unit ⟶ TopCat.of Y := TopCat.ofHom e.invFun
    let i : F.obj (TopCat.of Y) ≅ F.obj (TopCat.of Unit) :=
      Iso.mk (F.map f) (F.map g) (by
        rw [← F.map_comp, ← F.map_id]
        exact TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor
          e.left_inv.some (AddCommGrpCat.of ℤ) k) (by
        rw [← F.map_comp, ← F.map_id]
        exact TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor
          e.right_inv.some (AddCommGrpCat.of ℤ) k)
    have hIntegral :=
      (AlgebraicTopology.isZero_singularHomologyFunctor_of_totallyDisconnectedSpace
        AddCommGrpCat k (AddCommGrpCat.of ℤ) (TopCat.of Unit) hk).of_iso i
    have hIntegralSub : Subsingleton
        (AlgebraicTopology.Singular.IntegralSingularHomology k Y) := by
      change Subsingleton ↑(F.obj (TopCat.of Y))
      exact (AddCommGrpCat.isZero_iff_subsingleton).mp hIntegral
    exact ModuleCat.isZero_iff_subsingleton.mpr
      ((Equiv.subsingleton_congr
        (HodgeAtoms.IntegralKronecker.homologyComparison (TopCat.of Y) k).toEquiv).mp
          hIntegralSub)
  have hComplement (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] (k : ℕ)
      (h : IsZero (Homology ℤ (TopCat.of (Metric.sphere (0 : F) 1)) k)) :
      IsZero (Homology ℤ (TopCat.of ({0}ᶜ : Set F)) k) := by
    have hne : ∀ y : ({0}ᶜ : Set F), ‖(y : F)‖ ≠ 0 := fun y => norm_ne_zero_iff.2 y.2
    let f : C(({0}ᶜ : Set F), Metric.sphere (0 : F) 1) :=
      ⟨fun y => ⟨‖(y : F)‖⁻¹ • (y : F), by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm]
        exact inv_mul_cancel₀ (hne y)⟩, by
        refine Continuous.subtype_mk ?_ _
        exact ((continuous_subtype_val.norm).inv₀ hne).smul continuous_subtype_val⟩
    let g : C(Metric.sphere (0 : F) 1, ({0}ᶜ : Set F)) :=
      ⟨fun x => ⟨(x : F), ne_zero_of_mem_unit_sphere x⟩, by fun_prop⟩
    have hpos : ∀ (t : unitInterval) (y : ({0}ᶜ : Set F)),
        0 < (1 - (t : ℝ)) * ‖(y : F)‖⁻¹ + t := by
      intro t y
      have h1 : 0 ≤ 1 - (t : ℝ) := sub_nonneg.2 t.2.2
      have h3 : 0 < ‖(y : F)‖⁻¹ := inv_pos.2 (norm_pos_iff.2 y.2)
      rcases t.2.1.eq_or_lt with h0 | h0
      · rw [← h0]
        simpa using h3
      · have := mul_nonneg h1 h3.le
        linarith
    let H : ContinuousMap.Homotopy (g.comp f) (ContinuousMap.id _) :=
      { toFun := fun p => ⟨((1 - (p.1 : ℝ)) * ‖(p.2 : F)‖⁻¹ + p.1) • (p.2 : F),
          smul_ne_zero (hpos p.1 p.2).ne' p.2.2⟩
        continuous_toFun := by
          refine Continuous.subtype_mk ?_ _
          have hn : Continuous fun p : unitInterval × ({0}ᶜ : Set F) => ‖(p.2 : F)‖⁻¹ :=
            Continuous.inv₀ (by fun_prop) (fun p => hne p.2)
          fun_prop
        map_zero_left := fun y => by
          apply Subtype.ext
          simp [f, g]
        map_one_left := fun y => by
          apply Subtype.ext
          simp }
    let Fh := (AlgebraicTopology.singularHomologyFunctor (ModuleCat ℤ) k).obj
      (ModuleCat.of ℤ ℤ)
    let f' : TopCat.of ({0}ᶜ : Set F) ⟶ TopCat.of (Metric.sphere (0 : F) 1) :=
      TopCat.ofHom f
    let g' : TopCat.of (Metric.sphere (0 : F) 1) ⟶ TopCat.of ({0}ᶜ : Set F) :=
      TopCat.ofHom g
    have hi : Homology ℤ (TopCat.of ({0}ᶜ : Set F)) k ≅
        Homology ℤ (TopCat.of (Metric.sphere (0 : F) 1)) k :=
      Iso.mk (Fh.map f') (Fh.map g') (by
        rw [← Fh.map_comp, ← Fh.map_id]
        exact TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor
          H (ModuleCat.of ℤ ℤ) k) (by
        rw [← Fh.map_comp, ← Fh.map_id]
        have hfg : g' ≫ f' = 𝟙 _ := by
          ext x
          change ‖(x : F)‖⁻¹ • (x : F) = (x : F)
          rw [norm_eq_of_mem_sphere x]
          simp
        rw [hfg])
    exact h.of_iso hi
  have hsphere (m : ℕ) :
      ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E],
        Module.finrank ℝ E = m → ∀ k : ℕ, k ≠ 0 → k + 1 ≠ m →
        IsZero (Homology ℤ (TopCat.of (Metric.sphere (0 : E) 1)) k) := by
    induction m with
    | zero =>
      intro E _ _ _ hE k hk _
      have hsub : Subsingleton E := Module.finrank_zero_iff.1 hE
      have hempty : IsEmpty (Metric.sphere (0 : E) 1) := ⟨fun x => by
        have hx := norm_eq_of_mem_sphere x
        rw [Subsingleton.elim (x : E) 0] at hx
        simp at hx⟩
      exact AlgebraicTopology.isZero_singularHomologyFunctor_of_totallyDisconnectedSpace
        (ModuleCat (R := ℤ)) k (ModuleCat.of ℤ ℤ)
        (TopCat.of (Metric.sphere (0 : E) 1)) hk
    | succ m ih =>
      intro E _ _ _ hE k hk hkm
      obtain ⟨v, hv⟩ := Module.finrank_pos_iff_exists_ne_zero.1
        (by omega : 0 < Module.finrank ℝ E)
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · have hfin : (Metric.sphere (0 : E) 1).Finite := by
          refine (((Set.finite_singleton ‖v‖⁻¹).union (Set.finite_singleton (-‖v‖⁻¹))).image
            (fun c : ℝ => c • v)).subset ?_
          intro x hx
          obtain ⟨c, rfl⟩ := exists_smul_eq_of_finrank_eq_one hE hv x
          have hc : |c| * ‖v‖ = 1 := by simpa [norm_smul] using hx
          have hc' : |c| = ‖v‖⁻¹ := eq_inv_of_mul_eq_one_left hc
          refine ⟨c, ?_, rfl⟩
          rcases abs_choice c with h | h
          · exact Or.inl (h.symm.trans hc')
          · exact Or.inr (neg_eq_iff_eq_neg.1 (h.symm.trans hc'))
        have : Finite (Metric.sphere (0 : E) 1) := hfin.to_subtype
        exact AlgebraicTopology.isZero_singularHomologyFunctor_of_totallyDisconnectedSpace
          (ModuleCat (R := ℤ)) k (ModuleCat.of ℤ ℤ)
          (TopCat.of (Metric.sphere (0 : E) 1)) hk
      · let N : Metric.sphere (0 : E) 1 := ⟨‖v‖⁻¹ • v, by
          rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm]
          exact inv_mul_cancel₀ (norm_ne_zero_iff.2 hv)⟩
        have hN : ‖(N : E)‖ = 1 := norm_eq_of_mem_sphere N
        have hN' : ‖((-N : Metric.sphere (0 : E) 1) : E)‖ = 1 := norm_eq_of_mem_sphere (-N)
        have hN0 : (N : E) ≠ 0 := ne_zero_of_mem_unit_sphere N
        have hneg : -N ≠ N := by
          intro h
          have h' : -(N : E) = N := congrArg Subtype.val h
          have h2 : (2 : ℝ) • (N : E) = 0 := by
            rw [two_smul]
            nth_rewrite 1 [← h']
            exact neg_add_cancel _
          exact hN0 ((smul_eq_zero.1 h2).resolve_left two_ne_zero)
        let X : TopCat.{0} := TopCat.of (Metric.sphere (0 : E) 1)
        let S : Set X := {N}ᶜ
        let T : Set X := {-N}ᶜ
        have : Fact (Module.finrank ℝ E = m + 1) := ⟨hE⟩
        have hF : Module.finrank ℝ (ℝ ∙ (N : E))ᗮ = m :=
          Submodule.finrank_orthogonal_span_singleton hN0
        let eS : S ≃ₜ (ℝ ∙ (N : E))ᗮ :=
          (Homeomorph.setCongr (stereographic_source hN).symm).trans
            ((stereographic hN).toHomeomorphSourceTarget.trans
              ((Homeomorph.setCongr (stereographic_target hN)).trans (Homeomorph.Set.univ _)))
        let eT : T ≃ₜ (ℝ ∙ ((-N : Metric.sphere (0 : E) 1) : E))ᗮ :=
          (Homeomorph.setCongr (stereographic_source hN').symm).trans
            ((stereographic hN').toHomeomorphSourceTarget.trans
              ((Homeomorph.setCongr (stereographic_target hN')).trans (Homeomorph.Set.univ _)))
        have hcS : ContractibleSpace S := eS.contractibleSpace
        have hcT : ContractibleSpace T := eT.contractibleSpace
        have hnegS : -N ∈ S := hneg
        have hzero : eS ⟨-N, hnegS⟩ = 0 := stereographic_apply_neg N
        have hiff : ∀ x : S, x.1 ∈ T ↔ eS x ∈ ({0}ᶜ : Set (ℝ ∙ (N : E))ᗮ) := by
          intro x
          constructor
          · intro hx h0
            exact hx (congrArg Subtype.val (eS.injective (h0.trans hzero.symm)))
          · intro hx hxT
            exact hx (by rw [show x = ⟨-N, hnegS⟩ from Subtype.ext hxT]; exact hzero)
        let eST : {x : S | x.1 ∈ T} ≃ₜ ({0}ᶜ : Set (ℝ ∙ (N : E))ᗮ) := eS.subtype hiff
        let eNested : {x : X | x ∈ Set.inter S T} ≃ₜ {x : S | x.1 ∈ T} := {
          toFun := fun x => ⟨⟨x, x.2.1⟩, x.2.2⟩
          invFun := fun x => ⟨x.1.1, ⟨x.1.2, x.2⟩⟩
          left_inv := by intro x; cases x; rfl
          right_inv := by intro x; cases x; rfl
          continuous_toFun := by fun_prop
          continuous_invFun := by fun_prop }
        let eI := eNested.trans eST
        have hcover : S ∪ T = Set.univ := by
          refine Set.eq_univ_of_forall fun x => ?_
          by_cases hx : x = N
          · exact Or.inr (by rw [hx]; exact fun h => hneg h.symm)
          · exact Or.inl hx
        let hU : IsOpen S := isOpen_compl_singleton
        let hV : IsOpen T := isOpen_compl_singleton
        have hPathS : PathConnectedSpace S :=
          @ContractibleSpace.instPathConnectedSpace S _ hcS
        have hOverlapZero : ∀ j : ℕ, 0 < j → j + 1 ≠ m →
            IsZero (Homology ℤ (TopCat.of (Set.inter S T)) j) := by
          intro j hj hjm
          have hSphere : IsZero (Homology ℤ
              (TopCat.of (Metric.sphere (0 : (ℝ ∙ (N : E))ᗮ) 1)) j) :=
            ih (ℝ ∙ (N : E))ᗮ hF j hj.ne' hjm
          have hComp := hComplement (ℝ ∙ (N : E))ᗮ j hSphere
          exact hComp.of_iso (((AlgebraicTopology.singularHomologyFunctor
            (ModuleCat ℤ) j).obj (ModuleCat.of ℤ ℤ)).mapIso (TopCat.isoOfHomeo eI))
        have hdeltaZero :
            TopCat.mayerVietorisδ (ModuleCat.of ℤ ℤ) hU hV hcover k (k - 1) (by omega) = 0 := by
          let g := SSet.mayerVietorisToBiprod (ModuleCat.of ℤ ℤ)
            (TopCat.toSSet.map (TopCat.ofHom
              (ContinuousMap.inclusion (Set.inter_subset_left (s := S) (t := T)))))
            (TopCat.toSSet.map (TopCat.ofHom
              (ContinuousMap.inclusion (Set.inter_subset_right (s := S) (t := T))))) (k - 1)
          let h1 := TopCat.mayerVietoris_exact₁ (ModuleCat.of ℤ ℤ) hU hV hcover
            k (k - 1) (by omega)
          have hg : Mono g := by
            by_cases hOne : k = 1
            · subst k
              have hm2 : 2 ≤ m := by omega
              have hPathIntersection : PathConnectedSpace (Set.inter S T) := by
                have hrank : 1 < Module.rank ℝ (ℝ ∙ (N : E))ᗮ :=
                  Module.one_lt_rank_of_one_lt_finrank (by
                    rw [hF]
                    exact lt_of_lt_of_le (by decide : 1 < 2) hm2)
                let : PathConnectedSpace ({0}ᶜ : Set (ℝ ∙ (N : E))ᗮ) :=
                  isPathConnected_iff_pathConnectedSpace.mp
                    (isPathConnected_compl_singleton_of_one_lt_rank hrank 0)
                exact eI.symm.surjective.pathConnectedSpace eI.symm.continuous
              have hi : IsIso (SSet.homologyMap
                  (TopCat.toSSet.map (TopCat.ofHom
                    (ContinuousMap.inclusion (Set.inter_subset_left (s := S) (t := T)))))
                  (ModuleCat.of ℤ ℤ) 0) := by
                change IsIso (((AlgebraicTopology.singularHomologyFunctor
                    (ModuleCat ℤ) 0).obj (ModuleCat.of ℤ ℤ)).map
                    (TopCat.ofHom (ContinuousMap.inclusion
                      (Set.inter_subset_left (s := S) (t := T)))))
                exact @TopCat.singularHomologyMap_zero_isIso (ModuleCat ℤ)
                  _ _ _ _ (TopCat.of (Set.inter S T)) (TopCat.of S)
                  hPathIntersection hPathS
                  (TopCat.ofHom (ContinuousMap.inclusion
                    (Set.inter_subset_left (s := S) (t := T))))
                  (ModuleCat.of ℤ ℤ)
              exact mono_of_mono_fac (SSet.mayerVietorisToBiprod_fst
                (ModuleCat.of ℤ ℤ)
                (TopCat.toSSet.map (TopCat.ofHom
                  (ContinuousMap.inclusion (Set.inter_subset_left (s := S) (t := T)))))
                (TopCat.toSSet.map (TopCat.ofHom
                  (ContinuousMap.inclusion (Set.inter_subset_right (s := S) (t := T))))) 0)
            · have hz := hOverlapZero (k - 1) (by omega) (by omega)
              have hz' : IsZero ((TopCat.toSSet.obj
                  (TopCat.of (Set.inter S T))).homology
                    (ModuleCat.of ℤ ℤ) (k - 1)) := hz
              apply Preadditive.mono_of_cancel_zero
              intro A a _
              exact hz'.eq_of_tgt a 0
          exact h1.mono_g_iff.mp hg
        let c3 : ShortComplex (ModuleCat ℤ) := ShortComplex.mk
          (SSet.mayerVietorisFromBiprod (ModuleCat.of ℤ ℤ)
            (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal S)))
            (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal T))) k)
          (TopCat.mayerVietorisδ (ModuleCat.of ℤ ℤ) hU hV hcover k (k - 1) (by omega))
          (TopCat.mayerVietorisFromBiprod_δ (ModuleCat.of ℤ ℤ) hU hV hcover
            k (k - 1) (by omega))
        have hMV3 : c3.Exact :=
          TopCat.mayerVietoris_exact₃ (ModuleCat.of ℤ ℤ) hU hV hcover
            k (k - 1) (by omega)
        have hpieces : IsZero c3.X₁ := by
          change IsZero ((TopCat.toSSet.obj (TopCat.of S)).homology
              (ModuleCat.of ℤ ℤ) k ⊞
            (TopCat.toSSet.obj (TopCat.of T)).homology (ModuleCat.of ℤ ℤ) k)
          have hSZero : IsZero ((TopCat.toSSet.obj (TopCat.of S)).homology
              (ModuleCat.of ℤ ℤ) k) := hContractible S hcS k hk
          have hTZero : IsZero ((TopCat.toSSet.obj (TopCat.of T)).homology
              (ModuleCat.of ℤ ℤ) k) := hContractible T hcT k hk
          exact (biprod_isZero_iff _ _).2 ⟨hSZero, hTZero⟩
        have hfzero : c3.f = 0 := hpieces.eq_of_src _ _
        have hmono : Mono c3.g := hMV3.mono_g hfzero
        have hgzero : c3.g = 0 := hdeltaZero
        have hX : IsZero c3.X₂ := hMV3.isZero_X₂ hfzero hgzero
        change IsZero (Homology ℤ (TopCat.of (Metric.sphere (0 : E) 1)) k)
        exact hX
  have hE : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := by simp
  have _hd : 2 ≤ d := hd
  have hz : IsZero (Homology ℤ
      (TopCat.of (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)) k) :=
    hsphere d (EuclideanSpace ℝ (Fin d)) hE k hk0 hktop
  have hmod : IsZero (ModuleCat.of ℤ (ZMod 1)) := by
    rw [ModuleCat.isZero_iff_subsingleton]
    exact (ZMod.subsingleton_iff).2 rfl
  exact ⟨hz.iso hmod⟩

/-- The integral singular homology of the Euclidean unit sphere in dimension `d ≥ 2` is
`ℤ` in degrees zero and `d - 1`, and is zero in every other degree. -/
@[blueprint "ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.poincare_cup_product_nondegenerate.oriented_fundamental_class_normalization.local_field_orientation_generator.integral_local_homology_vanishes_below.euclidean_integral_local_homology_vanishes_below.integral_punctured_homology_below_dimension.integral_unit_sphere_homology_vanishes_below_dimension.euclidean_unit_sphere_integral_homology_computation"]
theorem euclideanUnitSphereHomology_isomorphic (d k : ℕ) (hd : 2 ≤ d) :
    Nonempty (Homology ℤ (TopCat.of (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)) k ≅
      if k = 0 ∨ k + 1 = d then ModuleCat.of ℤ ℤ else ModuleCat.of ℤ (ZMod 1)) := by
  classical
  by_cases hk0 : k = 0
  · simpa [hk0] using euclideanUnitSphereHomology_degreeZero d hd
  · by_cases hktop : k + 1 = d
    · simpa [hk0, hktop] using euclideanUnitSphereHomology_topDegree d k hd hktop
    · simpa [hk0, hktop] using euclideanUnitSphereHomology_otherDegree d k hd hk0 hktop

/-- For all `d k : ℕ` with `k ≠ 0` and `k + 1 < d`, the integral singular homology in degree
`k` of the unit sphere in `ℝ^d` is zero. -/
@[blueprint "ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.poincare_cup_product_nondegenerate.oriented_fundamental_class_normalization.local_field_orientation_generator.integral_local_homology_vanishes_below.euclidean_integral_local_homology_vanishes_below.integral_punctured_homology_below_dimension.integral_unit_sphere_homology_vanishes_below_dimension"]
theorem integralUnitSphereHomology_isZero_of_lt (d k : ℕ) (hk : k ≠ 0)
    (hlt : k + 1 < d) :
    IsZero (Homology ℤ (TopCat.of (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)) k) := by
  let : CategoryTheory.Limits.HasCoproducts.{0} (ModuleCat.{0} ℤ) :=
    ⟨fun I => ModuleCat.hasColimitsOfShape ℤ (CategoryTheory.Discrete I)⟩
  have hd : 2 ≤ d := by omega
  have hktop : k + 1 ≠ d := by omega
  obtain ⟨hcompute⟩ := euclideanUnitSphereHomology_otherDegree d k hd hk hktop
  have hzero : IsZero (ModuleCat.of ℤ (ZMod 1)) := by
    rw [ModuleCat.isZero_iff_subsingleton]
    exact (ZMod.subsingleton_iff).2 rfl
  exact IsZero.of_iso hzero hcompute

/-- The punctured real coordinate space and its unit sphere have isomorphic integral singular
homology in every degree. -/
@[blueprint "ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.poincare_cup_product_nondegenerate.oriented_fundamental_class_normalization.local_field_orientation_generator.integral_local_homology_vanishes_below.euclidean_integral_local_homology_vanishes_below.integral_punctured_homology_below_dimension.integral_punctured_homology_iso_unit_sphere"]
theorem integralPuncturedHomology_iso_unitSphere (d k : ℕ) (hd : 0 < d) :
    Nonempty (Homology ℤ (TopCat.of (Metric.sphere (0 : Fin d → ℝ) 1)) k ≅
      Homology ℤ (puncturedPair ℝ d).snd k) := by
  let : CategoryTheory.Limits.HasCoproducts.{0} (ModuleCat.{0} ℤ) :=
    ⟨fun I => ModuleCat.hasColimitsOfShape ℤ (CategoryTheory.Discrete I)⟩
  let _hd := hd
  let e : ContinuousMap.HomotopyEquiv (Metric.sphere (0 : Fin d → ℝ) 1)
      (puncturedPair ℝ d).snd :=
    (TauCeti.complSingletonHomotopyEquivSphere (0 : Fin d → ℝ)).symm
  let F := (AlgebraicTopology.singularHomologyFunctor (ModuleCat ℤ) k).obj
    (ModuleCat.of ℤ ℤ)
  let f : TopCat.of (Metric.sphere (0 : Fin d → ℝ) 1) ⟶
      TopCat.of (puncturedPair ℝ d).snd := TopCat.ofHom e.toFun
  let g : TopCat.of (puncturedPair ℝ d).snd ⟶
      TopCat.of (Metric.sphere (0 : Fin d → ℝ) 1) := TopCat.ofHom e.invFun
  refine ⟨CategoryTheory.Iso.mk (F.map f) (F.map g) ?_ ?_⟩
  · rw [← F.map_comp, ← F.map_id]
    exact TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor
      e.left_inv.some (ModuleCat.of ℤ ℤ) k
  · rw [← F.map_comp, ← F.map_id]
    exact TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor
      e.right_inv.some (ModuleCat.of ℤ ℤ) k

/-- Integral singular homology of punctured Euclidean space vanishes in positive degrees below
the dimension of its deformation-retract sphere. -/
@[blueprint "ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.poincare_cup_product_nondegenerate.oriented_fundamental_class_normalization.local_field_orientation_generator.integral_local_homology_vanishes_below.euclidean_integral_local_homology_vanishes_below.integral_punctured_homology_below_dimension"]
theorem integralPuncturedHomology_isZero_of_lt (d k : ℕ) (hk : k ≠ 0)
    (hlt : k + 1 < d) :
    IsZero (Homology ℤ (puncturedPair ℝ d).snd k) := by
  let : CategoryTheory.Limits.HasCoproducts.{0} (ModuleCat.{0} ℤ) :=
    ⟨fun I => ModuleCat.hasColimitsOfShape ℤ (CategoryTheory.Discrete I)⟩
  have hd : 0 < d := by omega
  obtain ⟨hiso⟩ := integralPuncturedHomology_iso_unitSphere d k hd
  obtain ⟨hhomeo⟩ := cubeBoundaryHomeomorphicToEuclideanUnitSphere d
  let F := (AlgebraicTopology.singularHomologyFunctor (ModuleCat ℤ) k).obj
    (ModuleCat.of ℤ ℤ)
  have hspace : Homology ℤ (TopCat.of (Metric.sphere (0 : Fin d → ℝ) 1)) k ≅
      Homology ℤ (TopCat.of (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)) k :=
    F.mapIso (TopCat.isoOfHomeo hhomeo)
  exact IsZero.of_iso (integralUnitSphereHomology_isZero_of_lt d k hk hlt)
    (hiso.symm.trans hspace)

/-- Integral local relative homology of positive-dimensional Euclidean space vanishes below
the dimension: for every `n ≥ 1` and `p : ℝⁿ`,
`H_{n-1}(ℝⁿ, ℝⁿ ∖ {p}; ℤ) = 0`. -/
@[blueprint "ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.poincare_cup_product_nondegenerate.oriented_fundamental_class_normalization.local_field_orientation_generator.integral_local_homology_vanishes_below.euclidean_integral_local_homology_vanishes_below"]
theorem integralEuclideanLocalHomology_isZero_pred (n : ℕ) (hn : 1 ≤ n)
    (p : Fin n → ℝ) :
    IsZero (RelativeHomology ℤ (pointComplementPair p) (n - 1)) := by
  let : CategoryTheory.Limits.HasCoproducts.{0} (ModuleCat.{0} ℤ) :=
    ⟨fun I => ModuleCat.hasColimitsOfShape ℤ (CategoryTheory.Discrete I)⟩
  exact IsZero.of_iso
    (TauCeti.isZero_singularHomology_complSingleton_of_ne (ModuleCat.of ℤ ℤ)
      (OpenPartialHomeomorph.refl (Fin n → ℝ)) (Set.mem_univ p)
      (Module.finrank_fin_fun ℝ) (show n - 1 ≠ n by omega))
    (relativeHomologyTauCetiIso ℤ (pointComplementPair p) (n - 1))

end HodgeAtoms
