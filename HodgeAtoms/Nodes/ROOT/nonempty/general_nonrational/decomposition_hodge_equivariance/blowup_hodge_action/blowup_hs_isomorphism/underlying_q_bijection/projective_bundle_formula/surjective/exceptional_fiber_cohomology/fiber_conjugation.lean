module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.projective_bundle_formula.surjective.exceptional_fiber_cohomology.exceptional_fiber_complex_model_spec.api
public import HodgeAtoms.Nodes.def.iritani.master_curve_coordinate_equiv.projective_line_coordinates.weight_one_hyperplane
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.integral_coefficient_map.ulift_comparison
public import HodgeAtoms.Nodes.def.singular_cohomology_coefficient_change.naturality
public import HodgeAtoms.Nodes.def.singular_cohomology_coefficient_change.ulift_naturality
public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Conjugation
public import TauCeti.Geometry.Manifold.Projectivization.LineBundle
public import SymplecticGeometry.Topology.VectorBundle.Orientation.Complex.Tensor

public section

open AlgebraicGeometry CategoryTheory Bundle

namespace HodgeAtoms

/-- Conjugation on linear projectivization, transported from conjugation on the
unit-sphere quotient model. -/
noncomputable def exceptionalFiberProjectivizationConjugation (k : ℕ) :
    Projectivization ℂ (Fin (k + 2) → ℂ) ≃ₜ Projectivization ℂ (Fin (k + 2) → ℂ) :=
  (TauCeti.ComplexProjectiveSpace.homeomorphProjectivization (k + 1)).symm.trans
    ((⟨⟨TauCeti.ComplexProjectiveSpace.conjugation (k + 1),
        TauCeti.ComplexProjectiveSpace.conjugation (k + 1),
        TauCeti.ComplexProjectiveSpace.conjugation_involutive,
        TauCeti.ComplexProjectiveSpace.conjugation_involutive⟩,
      (TauCeti.ComplexProjectiveSpace.contMDiff_conjugation (r := 0)).continuous,
      (TauCeti.ComplexProjectiveSpace.contMDiff_conjugation (r := 0)).continuous⟩ :
      TauCeti.ComplexProjectiveSpace (k + 1) ≃ₜ TauCeti.ComplexProjectiveSpace (k + 1)).trans
      (TauCeti.ComplexProjectiveSpace.homeomorphProjectivization (k + 1)))

/-- Conjugation on linear projectivization sends a homogeneous-coordinate point to the
point with conjugate coordinates. -/
theorem exceptionalFiberProjectivizationConjugation_mk (k : ℕ)
    (v : Fin (k + 2) → ℂ) (hv : v ≠ 0) :
    exceptionalFiberProjectivizationConjugation k (Projectivization.mk ℂ v hv) =
      Projectivization.mk ℂ (star v) (star_ne_zero.mpr hv) := by
  classical
  let w : EuclideanSpace ℂ (Fin (k + 2)) := WithLp.toLp 2 v
  have hw : w ≠ 0 := by
    intro h0
    apply hv
    have : (WithLp.ofLp w : Fin (k + 2) → ℂ) = 0 := by rw [h0]; rfl
    simpa [w] using this
  have hnorm : (‖w‖ : ℂ) ≠ 0 := by
    exact_mod_cast (norm_ne_zero_iff.mpr hw)
  have h1 : (TauCeti.ComplexProjectiveSpace.homeomorphProjectivization (k + 1)).symm
        (Projectivization.mk ℂ v hv) =
      TauCeti.ComplexProjectiveSpace.mk (k + 1)
        ⟨(‖w‖ : ℂ)⁻¹ • w, by
          rw [Metric.mem_sphere, dist_zero_right, norm_smul]
          simp [norm_inv, Complex.norm_real, abs_of_nonneg (norm_nonneg w),
            inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]⟩ := by
    apply (TauCeti.ComplexProjectiveSpace.homeomorphProjectivization (k + 1)).toEquiv.injective
    show (TauCeti.ComplexProjectiveSpace.homeomorphProjectivization (k + 1))
        ((TauCeti.ComplexProjectiveSpace.homeomorphProjectivization (k + 1)).symm
          (Projectivization.mk ℂ v hv)) =
      (TauCeti.ComplexProjectiveSpace.homeomorphProjectivization (k + 1))
        (TauCeti.ComplexProjectiveSpace.mk (k + 1)
          ⟨(‖w‖ : ℂ)⁻¹ • w, by
            rw [Metric.mem_sphere, dist_zero_right, norm_smul]
            simp [norm_inv, Complex.norm_real, abs_of_nonneg (norm_nonneg w),
              inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]⟩)
    rw [Homeomorph.apply_symm_apply,
      TauCeti.ComplexProjectiveSpace.homeomorphProjectivization_mk]
    exact (Projectivization.mk_eq_mk_iff' ℂ v ((‖w‖ : ℂ)⁻¹ • v)
      hv (smul_ne_zero (inv_ne_zero hnorm) hv)).2
      ⟨(‖w‖ : ℂ), by rw [smul_smul, mul_inv_cancel₀ hnorm, one_smul]⟩
  have h2 : exceptionalFiberProjectivizationConjugation k (Projectivization.mk ℂ v hv) =
      Projectivization.mk ℂ (star ((‖w‖ : ℂ)⁻¹ • v))
        (star_ne_zero.mpr (smul_ne_zero (inv_ne_zero hnorm) hv)) := by
    show (TauCeti.ComplexProjectiveSpace.homeomorphProjectivization (k + 1))
        (TauCeti.ComplexProjectiveSpace.conjugation (k + 1)
          ((TauCeti.ComplexProjectiveSpace.homeomorphProjectivization (k + 1)).symm
            (Projectivization.mk ℂ v hv))) = _
    rw [h1]
    exact TauCeti.ComplexProjectiveSpace.homeomorphProjectivization_conjugation_mk _
  have hstar : star ((‖w‖ : ℂ)⁻¹ • v) = (‖w‖ : ℂ)⁻¹ • star v := by
    funext i
    simp [Pi.star_apply, Pi.smul_apply, smul_eq_mul, Complex.star_def, map_mul,
      Complex.conj_ofReal]
  rw [h2]
  exact (Projectivization.mk_eq_mk_iff' ℂ (star ((‖w‖ : ℂ)⁻¹ • v)) (star v)
    (star_ne_zero.mpr (smul_ne_zero (inv_ne_zero hnorm) hv)) (star_ne_zero.mpr hv)).2
    ⟨(‖w‖ : ℂ)⁻¹, hstar.symm⟩

/-- Let `k` be a natural number and `n` be an integer. Let `x` be a point of the
projectivization of `C^(k+2)`, that is `P^(k+1)(C)`, and let `i` and `j` be elements of
`Fin (k+2)`. Let `xconj` be the image of `x` under conjugation on that projectivization.
Then `xconj` lies in the standard affine chart indexed by `i` if and only if `x` lies in
that chart, and the degree-`n` twist transition function with indices `i` and `j` at
`xconj` is the complex conjugate of the degree-`n` twist transition function with
indices `i` and `j` at `x`. -/
theorem exceptionalFiberConjugation_twistTransition (k : ℕ) (n : ℤ)
    (x : Projectivization ℂ (Fin (k + 2) → ℂ)) (i j : Fin (k + 2)) :
    (exceptionalFiberProjectivizationConjugation k x ∈ Projectivization.affineOpen i ↔
      x ∈ Projectivization.affineOpen i) ∧
    Projectivization.twistTransition n i j (exceptionalFiberProjectivizationConjugation k x) =
      star (Projectivization.twistTransition n i j x) := by
  refine ⟨?_, ?_⟩
  · conv_lhs => rw [← Projectivization.mk_rep x]
    rw [exceptionalFiberProjectivizationConjugation_mk,
      Projectivization.mk_mem_affineOpen_iff, Projectivization.mem_affineOpen_iff]
    simp [Pi.star_apply, star_ne_zero]
  · conv_lhs => rw [← Projectivization.mk_rep x]
    conv_rhs => rw [← Projectivization.mk_rep x]
    rw [exceptionalFiberProjectivizationConjugation_mk, Projectivization.twistTransition_mk,
      Projectivization.twistTransition_mk]
    simp [Pi.star_apply, star_zpow₀, star_div₀]

/-- The pullback of `𝒪(1)` along conjugation on linear projectivization is `𝒪(-1)`, by
the fibrewise map scaling chart coordinates by the squared modulus of the chart
coordinate. -/
theorem exceptionalFiberConjTwistEquiv (k : ℕ) :
    ∃ φ : ∀ x : Projectivization ℂ (Fin (k + 2) → ℂ),
        (((exceptionalFiberProjectivizationConjugation k).toContinuousMap *ᵖ
          (Projectivization.twistCore (n := k + 1) 1).Fiber) x) ≃L[ℂ]
          (Projectivization.twistCore (n := k + 1) (-1)).Fiber x,
      Continuous fun v : TotalSpace ℂ
          ((exceptionalFiberProjectivizationConjugation k).toContinuousMap *ᵖ
            (Projectivization.twistCore (n := k + 1) 1).Fiber) =>
        TotalSpace.mk' ℂ v.proj (φ v.proj v.snd) := by
  classical
  let CJ := exceptionalFiberProjectivizationConjugation k
  let Z1 := Projectivization.twistCore (𝕜 := ℂ) (n := k + 1) 1
  let Zm1 := Projectivization.twistCore (𝕜 := ℂ) (n := k + 1) (-1)
  have hCJmem : ∀ (x : Projectivization ℂ (Fin (k + 2) → ℂ)) (i : Fin (k + 2)),
      CJ x ∈ Projectivization.affineOpen i ↔ x ∈ Projectivization.affineOpen i := by
    intro x i
    conv_lhs => rw [← Projectivization.mk_rep x]
    rw [exceptionalFiberProjectivizationConjugation_mk,
      Projectivization.mk_mem_affineOpen_iff, Projectivization.mem_affineOpen_iff]
    simp [Pi.star_apply, star_ne_zero]
  let a : Fin (k + 2) → Projectivization ℂ (Fin (k + 2) → ℂ) → ℂ :=
    fun i x => ((‖x.rep i‖ ^ 2 / ∑ j, ‖x.rep j‖ ^ 2 : ℝ) : ℂ)
  have hsumne : ∀ x : Projectivization ℂ (Fin (k + 2) → ℂ),
      (∑ j, ‖x.rep j‖ ^ 2) ≠ 0 := by
    intro x
    apply ne_of_gt
    obtain ⟨j, hj⟩ : ∃ j, x.rep j ≠ 0 := by
      by_contra hcon
      push_neg at hcon
      exact x.rep_ne_zero (funext hcon)
    exact Finset.sum_pos' (fun j _ => sq_nonneg _) ⟨j, Finset.mem_univ j,
      pow_pos (norm_pos_iff.mpr hj) 2⟩
  have ha_cont : ∀ i, ContinuousOn (a i) (Projectivization.affineOpen i) := by
    intro i
    have hratio : ∀ j, ContinuousOn
        (fun x : Projectivization ℂ (Fin (k + 2) → ℂ) => x.rep j / x.rep i)
        (Projectivization.affineOpen i) := by
      intro j
      have hcont : ContinuousOn (fun x : Projectivization ℂ (Fin (k + 2) → ℂ) =>
            Fin.insertNth (α := fun _ : Fin (k + 2) => ℂ) i (1 : ℂ)
              ((Projectivization.affineChart i) x))
          (Projectivization.affineOpen i) :=
        ContinuousOn.finInsertNth (X := fun _ : Fin (k + 2) => ℂ)
          (f := fun _ : Projectivization ℂ (Fin (k + 2) → ℂ) => (1 : ℂ))
          (g := fun x => (Projectivization.affineChart i) x) i continuousOn_const
          (Projectivization.continuousOn_affineChart i)
      apply ContinuousOn.congr ((continuous_apply j).comp_continuousOn hcont)
      intro x hx
      exact Projectivization.rep_div_rep_eq_insertNth_affineChart j hx
    have hsumcont : ContinuousOn
        (fun x : Projectivization ℂ (Fin (k + 2) → ℂ) => ∑ j, ‖x.rep j / x.rep i‖ ^ 2)
        (Projectivization.affineOpen i) :=
      continuousOn_finsetSum _ fun j _ => (hratio j).norm.pow 2
    apply ContinuousOn.congr
      (Complex.continuous_ofReal.comp_continuousOn
        (hsumcont.inv₀ (fun x hx => by
          have hle : (‖x.rep i / x.rep i‖ ^ 2) ≤ ∑ j, ‖x.rep j / x.rep i‖ ^ 2 :=
            Finset.single_le_sum (fun j _ => sq_nonneg (‖x.rep j / x.rep i‖)) (Finset.mem_univ i)
          have hi0 : x.rep i ≠ 0 := (Projectivization.mem_affineOpen_iff i x).mp hx
          rw [div_self hi0, norm_one, one_pow] at hle
          exact ne_of_gt (lt_of_lt_of_le one_pos hle))))
    intro x hx
    have hi0 : x.rep i ≠ 0 := (Projectivization.mem_affineOpen_iff i x).mp hx
    have hSrpos : (0 : ℝ) < ∑ j, ‖x.rep j / x.rep i‖ ^ 2 :=
      Finset.sum_pos' (fun j _ => sq_nonneg _) ⟨i, Finset.mem_univ i, by
        rw [div_self hi0, norm_one, one_pow]; exact one_pos⟩
    have hsum : (∑ j, ‖x.rep j‖ ^ 2) =
        ‖x.rep i‖ ^ 2 * ∑ j, ‖x.rep j / x.rep i‖ ^ 2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [norm_div, div_pow, mul_div_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hi0))]
    have hreal : (‖x.rep i‖ ^ 2 / ∑ j, ‖x.rep j‖ ^ 2 : ℝ) =
        (∑ j, ‖x.rep j / x.rep i‖ ^ 2)⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      rw [hsum]
      field_simp [pow_ne_zero 2 (norm_ne_zero_iff.mpr hi0), ne_of_gt hSrpos]
    exact congrArg Complex.ofReal hreal
  let s : Projectivization ℂ (Fin (k + 2) → ℂ) → ℂ := fun x =>
    a (Zm1.indexAt x) x *
      Projectivization.twistTransition 1 (Z1.indexAt (CJ x)) (Zm1.indexAt x) (CJ x)
  have hs_ne : ∀ x, s x ≠ 0 := by
    intro x
    have h1 : a (Zm1.indexAt x) x ≠ 0 := by
      apply Complex.ofReal_ne_zero.mpr
      apply div_ne_zero (pow_ne_zero 2 (norm_ne_zero_iff.mpr
        (Projectivization.rep_indexAt_twistCore_ne_zero _ _))) (hsumne x)
    have h2 : Projectivization.twistTransition 1 (Z1.indexAt (CJ x)) (Zm1.indexAt x) (CJ x) ≠ 0 := by
      rw [(exceptionalFiberConjugation_twistTransition k 1 x (Z1.indexAt (CJ x)) (Zm1.indexAt x)).2]
      apply star_ne_zero.mpr
      rw [Projectivization.twistTransition_def]
      apply zpow_ne_zero
      have hmemCJ : CJ x ∈ Projectivization.affineOpen (Z1.indexAt (CJ x)) := by
        have h2 := Z1.mem_baseSet_at (CJ x)
        rwa [Projectivization.twistCore_baseSet] at h2
      have hnum : x.rep (Z1.indexAt (CJ x)) ≠ 0 :=
        (Projectivization.mem_affineOpen_iff _ _).mp ((hCJmem x _).mp hmemCJ)
      apply div_ne_zero hnum ?_
      have hmem : x ∈ Projectivization.affineOpen (Zm1.indexAt x) := by
        have h2 := Zm1.mem_baseSet_at x
        rwa [Projectivization.twistCore_baseSet] at h2
      exact (Projectivization.mem_affineOpen_iff _ _).mp hmem
    exact mul_ne_zero h1 h2
  let φ : ∀ x : Projectivization ℂ (Fin (k + 2) → ℂ),
      ((CJ.toContinuousMap *ᵖ Z1.Fiber) x) ≃L[ℂ] (Zm1.Fiber x) := fun x =>
    { toLinearEquiv := (Units.mk0 (s x) (hs_ne x)) • (LinearEquiv.refl ℂ ℂ)
      continuous_toFun := by
        show Continuous (fun z : ℂ => (s x) * z)
        exact continuous_const.mul continuous_id
      continuous_invFun := by
        show Continuous (fun z : ℂ => (s x)⁻¹ * z)
        exact continuous_const.mul continuous_id }
  refine ⟨φ, ?_⟩
  let eE : Fin (k + 2) → Trivialization ℂ (π ℂ ((CJ.toContinuousMap *ᵖ Z1.Fiber))) :=
    fun i => (Z1.localTriv i).pullback CJ.toContinuousMap
  let eF : Fin (k + 2) → Trivialization ℂ (π ℂ Zm1.Fiber) := fun i => Zm1.localTriv i
  have heEbase : ∀ i, (eE i).baseSet = Projectivization.affineOpen i := by
    intro i
    ext x
    simp only [eE, Trivialization.pullback_baseSet, Projectivization.twistCore_localTriv_baseSet,
      Set.mem_preimage]
    have hbase : (Z1.localTriv i).baseSet = Projectivization.affineOpen i :=
      Projectivization.twistCore_localTriv_baseSet 1 i
    rw [hbase]
    exact hCJmem x i
  have hscalar : ∀ (x : Projectivization ℂ (Fin (k + 2) → ℂ)) (i : Fin (k + 2)),
      x ∈ Projectivization.affineOpen i →
      Projectivization.twistTransition (-1) (Zm1.indexAt x) i x * s x =
        a i x * Projectivization.twistTransition 1 (Z1.indexAt (CJ x)) i (CJ x) := by
    intro x i hx
    have hRu : x.rep (Zm1.indexAt x) ≠ 0 :=
      Projectivization.rep_indexAt_twistCore_ne_zero _ _
    have hRi : x.rep i ≠ 0 := (Projectivization.mem_affineOpen_iff i x).mp hx
    have hRe : x.rep (Z1.indexAt (CJ x)) ≠ 0 := by
      have hmem : CJ x ∈ Projectivization.affineOpen (Z1.indexAt (CJ x)) := by
        have h2 := Z1.mem_baseSet_at (CJ x)
        rwa [Projectivization.twistCore_baseSet] at h2
      have hmemx : x ∈ Projectivization.affineOpen (Z1.indexAt (CJ x)) :=
        (hCJmem x _).mp hmem
      exact (Projectivization.mem_affineOpen_iff _ _).mp hmemx
    have hstar : ∀ z : ℂ, z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
      intro z
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    show Projectivization.twistTransition (-1) (Zm1.indexAt x) i x *
        (a (Zm1.indexAt x) x *
          Projectivization.twistTransition 1 (Z1.indexAt (CJ x)) (Zm1.indexAt x) (CJ x)) =
      a i x * Projectivization.twistTransition 1 (Z1.indexAt (CJ x)) i (CJ x)
    rw [(exceptionalFiberConjugation_twistTransition k 1 x (Z1.indexAt (CJ x)) (Zm1.indexAt x)).2,
      (exceptionalFiberConjugation_twistTransition k 1 x (Z1.indexAt (CJ x)) i).2,
      Projectivization.twistTransition_def, Projectivization.twistTransition_def,
      Projectivization.twistTransition_def]
    simp only [zpow_neg, zpow_one]
    have hS : ((∑ j, ‖x.rep j‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (hsumne x)
    have ha_u : a (Zm1.indexAt x) x =
        ((‖x.rep (Zm1.indexAt x)‖ ^ 2 / ∑ j, ‖x.rep j‖ ^ 2 : ℝ) : ℂ) := rfl
    have ha_i : a i x =
        ((‖x.rep i‖ ^ 2 / ∑ j, ‖x.rep j‖ ^ 2 : ℝ) : ℂ) := rfl
    rw [ha_u, ha_i]
    simp only [star_div, star_mul, star_inv, star_inv₀, Complex.ofReal_div, Complex.ofReal_pow]
    field_simp [hRu, hRi, hRe, star_ne_zero.mpr hRu, star_ne_zero.mpr hRi,
      star_ne_zero.mpr hRe, hS]
    have e1 : x.rep i * star (x.rep i) = ((‖x.rep i‖ ^ 2 : ℝ) : ℂ) := hstar _
    have e2 : x.rep (Zm1.indexAt x) * star (x.rep (Zm1.indexAt x)) =
        ((‖x.rep (Zm1.indexAt x)‖ ^ 2 : ℝ) : ℂ) := hstar _
    simp only [← Complex.ofReal_pow]
    rw [← e1, ← e2]
    have hcu : star (x.rep (Zm1.indexAt x)) ≠ 0 := star_ne_zero.mpr hRu
    have hci : star (x.rep i) ≠ 0 := star_ne_zero.mpr hRi
    simp only [Complex.star_def] at hcu hci
    simp only [Complex.star_def, map_div₀]
    field_simp [hRu, hRi, hcu, hci] <;> ring
  have key : ∀ i, ∀ w : TotalSpace ℂ ((CJ.toContinuousMap *ᵖ Z1.Fiber)),
      w.proj ∈ Projectivization.affineOpen i →
      (eF i) ⟨w.proj, φ w.proj w.snd⟩ = ⟨w.proj, a i w.proj * ((eE i) w).2⟩ := by
    intro i w hw
    apply Prod.ext
    · rfl
    have heFsnd : ((eF i) ⟨w.proj, φ w.proj w.snd⟩).2 =
        Projectivization.twistTransition (-1) (Zm1.indexAt w.proj) i w.proj *
          (show ℂ from (φ w.proj) w.snd) :=
      Projectivization.twistCore_localTriv_apply (-1) i
        (fun _ => (show ℂ from (φ w.proj) w.snd)) w.proj
    have hφsnd : (show ℂ from (φ w.proj) w.snd) = s w.proj * (show ℂ from w.snd) := by
      show ((Units.mk0 (s w.proj) (hs_ne w.proj) • LinearEquiv.refl ℂ ℂ) w.snd : ℂ) =
        s w.proj * (show ℂ from w.snd)
      rfl
    have heEsnd : ((eE i) w).2 =
        Projectivization.twistTransition 1 (Z1.indexAt (CJ w.proj)) i (CJ w.proj) *
          (show ℂ from w.snd) :=
      Projectivization.twistCore_localTriv_apply 1 i (fun _ => (show ℂ from w.snd))
        (CJ w.proj)
    rw [heFsnd, hφsnd, heEsnd, ← mul_assoc, hscalar w.proj i hw, mul_assoc]
  refine continuous_iff_continuousAt.mpr fun v => ?_
  let i := Zm1.indexAt v.proj
  have hv : v.proj ∈ Projectivization.affineOpen i := by
    have h2 := Zm1.mem_baseSet_at v.proj
    rwa [Projectivization.twistCore_baseSet] at h2
  have hproj : Continuous fun w : TotalSpace ℂ ((CJ.toContinuousMap *ᵖ Z1.Fiber)) => w.proj :=
    FiberBundle.continuous_proj _ _
  refine (eF i).continuousAt_of_comp_left hproj.continuousAt (by
      rw [Projectivization.twistCore_localTriv_baseSet]; exact hv) ?_
  have hcont : ContinuousAt
      (fun w : TotalSpace ℂ ((CJ.toContinuousMap *ᵖ Z1.Fiber)) =>
        (⟨w.proj, a i w.proj * ((eE i) w).2⟩ :
          Projectivization ℂ (Fin (k + 2) → ℂ) × ℂ)) v := by
    apply ContinuousAt.prodMk hproj.continuousAt
    apply ContinuousAt.mul
    · exact ((ha_cont i).continuousAt
        ((Projectivization.isOpen_affineOpen i).mem_nhds hv)).comp hproj.continuousAt
    · exact continuousAt_snd.comp ((eE i).continuousAt (by
        rw [Trivialization.mem_source, heEbase]; exact hv))
  refine hcont.congr ?_
  filter_upwards [hproj.continuousAt.preimage_mem_nhds
    ((Projectivization.isOpen_affineOpen i).mem_nhds hv)] with w hw
  exact (key i w hw).symm

end HodgeAtoms
