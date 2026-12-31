module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold
import Mathlib.RingTheory.Unramified.LocalRing

public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace

attribute [local instance] AlgebraicGeometry.overSpecAlgebra

namespace HodgeAtoms

/-- If a regular function `c` on an open neighborhood `W` of a complex point `u` on a smooth
complex scheme `U` of relative dimension `n` vanishes at `u` and has zero complex Fréchet
derivative in `localChart U n u` at `u`, then its germ in `O_{U, u}` lies in `𝔪²`. -/
@[blueprint "smooth_evaluate_fderiv_zero_mem_maximalIdeal_sq"]
theorem smooth_evaluate_fderiv_zero_mem_maximalIdeal_sq
    (n : ℕ) (U : Over (Spec ↧ℂ)) [SmoothOfRelativeDimension n U.hom]
    (u : ComplexPoint U) (W : U.left.Opens) (huW : u.underlying ∈ W)
    (c : Γ(U.left, W))
    (hzero : Point.evaluate W c u = 0)
    (hfderiv : fderiv ℂ (fun y : Fin n → ℂ =>
        Point.evaluate W c ((localChart U n u).symm y))
      (localChart U n u u) = 0) :
    U.left.presheaf.germ W u.underlying huW c ∈
      (IsLocalRing.maximalIdeal (U.left.presheaf.stalk u.underlying)) ^ 2 := by
  let eU := localChart U n u
  let p₀ : Fin n → ℂ := eU u
  let F : (Fin n → ℂ) → ℂ := fun y => Point.evaluate W c (eU.symm y)
  let R := U.left.presheaf.stalk u.underlying
  let c_germ : R := U.left.presheaf.germ W u.underlying huW c
  have hp₀_target : p₀ ∈ eU.target := eU.map_source (mem_localChart_source U n u)
  let D := ComplexPoint.localEtaleCoordinates U n u
  let S_aff := Γ(U.left, D.neighborhood)
  let P_aff : Ideal S_aff := (D.isAffine.primeIdealOf ⟨u.underlying, D.mem⟩).asIdeal
  let R_poly := MvPolynomial (Fin n) ℂ
  let : Algebra R_poly S_aff := D.coordinateAlgHom.toRingHom.toAlgebra
  let : Algebra.Etale R_poly S_aff := RingHom.etale_algebraMap.mp D.etale
  let q_poly : Ideal R_poly := P_aff.under R_poly
  have hP_aff_ker : P_aff = RingHom.ker (Point.evaluationHom D.neighborhood ⟨u, D.mem⟩).hom := by
    ext r
    rw [RingHom.mem_ker, Point.evaluationHom_apply]
    constructor
    · intro hr
      by_contra hne
      exact (D.isAffine.mem_basicOpen_iff_notMem_primeIdealOf ⟨u.underlying, D.mem⟩ r).mp
        ((Point.mem_overOpen_basicOpen_iff_evaluate_ne_zero (X := U) (U := D.neighborhood)
          r u D.mem).mpr hne) hr
    · intro hr0
      by_contra hnot
      exact (Point.mem_overOpen_basicOpen_iff_evaluate_ne_zero (X := U) (U := D.neighborhood)
        r u D.mem).mp
        ((D.isAffine.mem_basicOpen_iff_notMem_primeIdealOf ⟨u.underlying, D.mem⟩ r).mpr hnot) hr0
  have hev_Xm : ∀ (w : ComplexPoint U) (hw : w ∈ Point.overOpen D.neighborhood) (m : Fin n),
      Point.evaluate D.neighborhood (D.coordinateAlgHom (MvPolynomial.X m)) w =
        D.ambientAnalyticCoordinates ⟨w, hw⟩ m := by
    intro w hw m
    let w' := (ComplexPoint.openHomeomorph U D.neighborhood).symm ⟨w, hw⟩
    have hw'_map : Point.map (ComplexPoint.openInclusion U D.neighborhood) w' = w :=
      congrArg Subtype.val ((ComplexPoint.openHomeomorph U D.neighborhood).apply_symm_apply ⟨w, hw⟩)
    have h1 : Point.evaluate D.neighborhood (D.coordinateAlgHom (MvPolynomial.X m)) w =
        Point.evaluate (D.neighborhood.ι ⁻¹ᵁ D.neighborhood)
          (D.neighborhood.ι.app D.neighborhood (D.coordinateAlgHom (MvPolynomial.X m))) w' := by
      rw [← hw'_map, Point.evaluate_map]
      rfl
    have h2 : Point.evaluate (D.neighborhood.ι ⁻¹ᵁ D.neighborhood)
          (D.neighborhood.ι.app D.neighborhood (D.coordinateAlgHom (MvPolynomial.X m))) w' =
        Point.evaluate ⊤ (D.coordinateRingHomOnOpen (MvPolynomial.X m)) w' := by
      have hres := Point.evaluate_res (X := ComplexPoint.openScheme U D.neighborhood)
        (U := D.neighborhood.ι ⁻¹ᵁ D.neighborhood) (V := ⊤) D.neighborhood.ι_preimage_self.ge
        (D.neighborhood.ι.app D.neighborhood (D.coordinateAlgHom (MvPolynomial.X m))) w' trivial
      rw [hres]
      congr 1
      have hmap_eq : D.neighborhood.ι.appLE D.neighborhood ⊤ D.neighborhood.ι_preimage_self.ge =
          D.neighborhood.topIso.inv := by
        rw [Scheme.Opens.ι_appLE, Scheme.Opens.topIso_inv]
        exact congrArg U.left.presheaf.map (Subsingleton.elim _ _)
      exact ConcreteCategory.congr_hom hmap_eq (D.coordinateAlgHom (MvPolynomial.X m))
    rw [h1, h2, ← D.analyticCoordinates_apply_eq_evaluate w' m]
    rfl
  have hev_C : ∀ (w : ComplexPoint U) (hw : w ∈ Point.overOpen D.neighborhood) (a : ℂ),
      Point.evaluate D.neighborhood (D.coordinateAlgHom (MvPolynomial.C a)) w = a := by
    intro w hw a
    have hC : D.coordinateAlgHom (MvPolynomial.C a) = algebraMap ℂ S_aff a :=
      D.coordinateAlgHom.commutes a
    rw [hC]
    let fU : U ⟶ Over.mk (𝟙 (Spec ↧ℂ)) := Over.homMk U.hom (Category.comp_id _)
    have hmap := Point.evaluate_map fU ⊤ ((Scheme.ΓSpecIso ↧ℂ).inv a) w
    have hle : D.neighborhood ≤ U.hom ⁻¹ᵁ (⊤ : (Spec ↧ℂ).Opens) := fun _ _ => trivial
    have hres := Point.evaluate_res (X := U) (U := U.hom ⁻¹ᵁ ⊤) (V := D.neighborhood) hle
      (U.hom.app ⊤ ((Scheme.ΓSpecIso ↧ℂ).inv a)) w hw
    have hpt : Point.map fU w = 𝟙 (Over.mk (𝟙 (Spec ↧ℂ))) := Over.OverMorphism.ext (Over.w w)
    have hcomp : U.hom.appLE ⊤ D.neighborhood hle ((Scheme.ΓSpecIso ↧ℂ).inv a) =
        U.left.presheaf.map (homOfLE hle).op (U.hom.app ⊤ ((Scheme.ΓSpecIso ↧ℂ).inv a)) := rfl
    change Point.evaluate D.neighborhood
      (U.hom.appLE ⊤ D.neighborhood hle ((Scheme.ΓSpecIso ↧ℂ).inv a)) w = a
    rw [hcomp, ← hres]
    change Point.evaluate (fU.left ⁻¹ᵁ ⊤) (fU.left.app ⊤ ((Scheme.ΓSpecIso ↧ℂ).inv a)) w = a
    rw [← hmap, hpt]
    rw [ComplexPoint.evaluate_top_eq_appTop]
    simp
  let t_poly : Fin n → R_poly := fun m => MvPolynomial.X m - MvPolynomial.C (p₀ m)
  have hq_poly_eq : q_poly = Ideal.span (Set.range t_poly) := by
    have hev_eq : (Point.evaluationHom D.neighborhood ⟨u, D.mem⟩).hom.comp
        D.coordinateAlgHom.toRingHom = (MvPolynomial.aeval p₀).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro a
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          MvPolynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply]
        rw [Point.evaluationHom_apply]
        exact hev_C u D.mem a
      · intro m
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          MvPolynomial.aeval_X]
        rw [Point.evaluationHom_apply, hev_Xm u D.mem m]
        exact (congrFun (localChart_apply_of_mem U n u u (mem_localChart_source U n u)) m).symm
    have hq_ker : q_poly = RingHom.ker (MvPolynomial.aeval p₀).toRingHom := by
      ext f
      change D.coordinateAlgHom f ∈ P_aff ↔ MvPolynomial.aeval p₀ f = 0
      rw [hP_aff_ker, RingHom.mem_ker]
      have h := congrFun (congrArg DFunLike.coe hev_eq) f
      simpa using Iff.intro (fun h0 => h.symm.trans h0) (fun h0 => h.trans h0)
    rw [hq_ker]
    apply le_antisymm
    · intro f hf
      rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hf
      let shift : R_poly →ₐ[ℂ] R_poly :=
        MvPolynomial.aeval (fun m : Fin n => MvPolynomial.X m + MvPolynomial.C (p₀ m))
      let unshift : R_poly →ₐ[ℂ] R_poly := MvPolynomial.aeval t_poly
      have hcomp : unshift.comp shift = AlgHom.id ℂ R_poly := by
        apply MvPolynomial.algHom_ext
        intro m
        dsimp only [R_poly, shift, unshift, t_poly]
        simp
      have hf_eq : f = unshift (shift f) := by
        simpa using (congrFun (congrArg DFunLike.coe hcomp) f).symm
      have hconst : MvPolynomial.constantCoeff (shift f) = 0 := by
        have h0 : MvPolynomial.aeval (0 : Fin n → ℂ) (shift f) = MvPolynomial.aeval p₀ f := by
          have hcomp0 : (MvPolynomial.aeval (0 : Fin n → ℂ)).comp shift = MvPolynomial.aeval p₀ := by
            apply MvPolynomial.algHom_ext
            intro m
            dsimp only [R_poly, shift]
            simp
          exact congrFun (congrArg DFunLike.coe hcomp0) f
        have h0' : MvPolynomial.constantCoeff (shift f) = MvPolynomial.aeval (0 : Fin n → ℂ) (shift f) := by
          simp [MvPolynomial.aeval_zero]
        rw [h0', h0, hf]
      rw [hf_eq]
      have hmem_X : shift f ∈ Ideal.span (Set.range (MvPolynomial.X : Fin n → R_poly)) := by
        rw [MvPolynomial.as_sum (shift f)]
        refine Ideal.sum_mem _ fun d _ => ?_
        by_cases hd0 : d = 0
        · subst hd0
          rw [← MvPolynomial.constantCoeff_eq, hconst, MvPolynomial.monomial_zero', map_zero]
          exact Ideal.zero_mem _
        · obtain ⟨m, hm⟩ : ∃ m : Fin n, d m ≠ 0 := by
            by_contra hall
            push Not at hall
            exact hd0 (Finsupp.ext hall)
          have hd_split : d = Finsupp.single m 1 + (d - Finsupp.single m 1) := by
            ext j
            by_cases hjm : j = m
            · subst hjm; simp [Nat.one_le_iff_ne_zero.mpr hm]
            · simp only [Finsupp.add_apply, Finsupp.tsub_apply]
              rw [Finsupp.single_eq_of_ne hjm]
              simp
          have hmon : MvPolynomial.monomial d ((shift f).coeff d) =
              MvPolynomial.X m * MvPolynomial.monomial (d - Finsupp.single m 1)
                ((shift f).coeff d) := by
            rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul, ← hd_split]
          rw [hmon]
          exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨m, rfl⟩)
      have hmap := Ideal.mem_map_of_mem unshift.toRingHom hmem_X
      rw [Ideal.map_span] at hmap
      refine Ideal.span_le.mpr ?_ hmap
      rintro _ ⟨_, ⟨m, rfl⟩, rfl⟩
      exact Ideal.subset_span ⟨m, by dsimp only [R_poly, unshift]; simp⟩
    · rw [Ideal.span_le]
      rintro _ ⟨m, rfl⟩
      dsimp only [R_poly, t_poly]
      simp
  let t_sec : Fin n → S_aff := fun m => D.coordinateAlgHom (t_poly m)
  have hmax_span : IsLocalRing.maximalIdeal R =
      Ideal.span (Set.range fun m : Fin n =>
        U.left.presheaf.germ D.neighborhood u.underlying D.mem (t_sec m)) := by
    let : q_poly.IsPrime := Ideal.IsPrime.comap (algebraMap R_poly S_aff)
    let : P_aff.LiesOver q_poly := ⟨rfl⟩
    let : Algebra (Localization.AtPrime q_poly) (Localization.AtPrime P_aff) :=
      Localization.AtPrime.algebraOfLiesOver q_poly P_aff
    have : Algebra.FormallyEtale R_poly (Localization.AtPrime P_aff) := inferInstance
    have : Algebra.FormallyEtale (Localization.AtPrime q_poly) (Localization.AtPrime P_aff) :=
      Algebra.FormallyEtale.localization_base q_poly.primeCompl
    have : Algebra.FormallyUnramified (Localization.AtPrime q_poly) (Localization.AtPrime P_aff) :=
      inferInstance
    have : Algebra.EssFiniteType R_poly S_aff := Algebra.EssFiniteType.of_finiteType R_poly S_aff
    have : Algebra.EssFiniteType S_aff (Localization.AtPrime P_aff) :=
      Algebra.EssFiniteType.of_isLocalization _ P_aff.primeCompl
    have : Algebra.EssFiniteType R_poly (Localization.AtPrime P_aff) :=
      Algebra.EssFiniteType.comp _ S_aff _
    have : Algebra.EssFiniteType (Localization.AtPrime q_poly) (Localization.AtPrime P_aff) :=
      Algebra.EssFiniteType.of_comp R_poly _ _
    have hloc_max : IsLocalRing.maximalIdeal (Localization.AtPrime P_aff) =
        (IsLocalRing.maximalIdeal (Localization.AtPrime q_poly)).map
          (algebraMap (Localization.AtPrime q_poly) (Localization.AtPrime P_aff)) :=
      (Algebra.FormallyUnramified.map_maximalIdeal (R := Localization.AtPrime q_poly)
        (S := Localization.AtPrime P_aff)).symm
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal q_poly (Localization.AtPrime q_poly),
      Ideal.map_map, ← IsScalarTower.algebraMap_eq R_poly (Localization.AtPrime q_poly) (Localization.AtPrime P_aff),
      hq_poly_eq, Ideal.map_span] at hloc_max
    let : Algebra S_aff R := TopCat.Presheaf.algebra_section_stalk U.left.presheaf ⟨u.underlying, D.mem⟩
    let : IsLocalization.AtPrime R P_aff := D.isAffine.isLocalization_stalk ⟨u.underlying, D.mem⟩
    let eR : Localization.AtPrime P_aff ≃+* R :=
      (IsLocalization.algEquiv P_aff.primeCompl (Localization.AtPrime P_aff) R).toRingEquiv
    have hmaxR : IsLocalRing.maximalIdeal R =
        (IsLocalRing.maximalIdeal (Localization.AtPrime P_aff)).map eR.toRingHom := by
      ext r
      rw [Ideal.mem_map_iff_of_surjective eR.toRingHom eR.surjective]
      constructor
      · intro hr
        refine ⟨eR.symm r, ?_, eR.apply_symm_apply r⟩
        rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hr ⊢
        intro hu
        exact hr (by simpa [eR.apply_symm_apply] using hu.map eR.toRingHom)
      · rintro ⟨x, hx, rfl⟩
        rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hx ⊢
        intro hu
        exact hx (by simpa [eR.symm_apply_apply] using hu.map eR.symm.toRingHom)
    have himg : ∀ m : Fin n,
        eR.toRingHom (algebraMap R_poly (Localization.AtPrime P_aff) (t_poly m)) =
          U.left.presheaf.germ D.neighborhood u.underlying D.mem (t_sec m) := by
      intro m
      rw [IsScalarTower.algebraMap_apply R_poly S_aff (Localization.AtPrime P_aff) (t_poly m)]
      exact (IsLocalization.algEquiv P_aff.primeCompl (Localization.AtPrime P_aff) R).commutes (t_sec m)
    rw [hmaxR, hloc_max, Ideal.map_span, ← Set.image_comp]
    congr 1
    ext r
    simp only [Set.mem_image, Set.mem_range, Function.comp_apply]
    constructor
    · rintro ⟨_, ⟨m, rfl⟩, rfl⟩
      exact ⟨m, (himg m).symm⟩
    · rintro ⟨m, rfl⟩
      exact ⟨t_poly m, ⟨m, rfl⟩, himg m⟩
  have hc_mem_max : c_germ ∈ IsLocalRing.maximalIdeal R := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    have hmemBasic : u ∈ Point.overOpen (U.left.basicOpen c) :=
      (U.left.mem_basicOpen' c ⟨u.underlying, huW⟩).mpr hu
    exact (Point.mem_overOpen_basicOpen_iff_evaluate_ne_zero (X := U) (U := W) c u huW).mp
      hmemBasic hzero
  rw [hmax_span] at hc_mem_max
  obtain ⟨a, ha_eq⟩ := (Submodule.mem_span_range_iff_exists_fun R).mp hc_mem_max
  have hex_sec : ∀ m : Fin n, ∃ (Vm : U.left.Opens) (hVm : u.underlying ∈ Vm)
      (am : Γ(U.left, Vm)), U.left.presheaf.germ Vm u.underlying hVm am = a m :=
    fun m => TopCat.Presheaf.exists_germ_eq U.left.presheaf (a m)
  choose Vm hVm am ham using hex_sec
  let W₁ : U.left.Opens :=
    W ⊓ D.neighborhood ⊓ ⟨⋂ m, (Vm m : Set U.left), isOpen_iInter_of_finite fun m => (Vm m).isOpen⟩
  have huW₁ : u.underlying ∈ W₁ := ⟨⟨huW, D.mem⟩, Set.mem_iInter.mpr hVm⟩
  have hW₁_W : W₁ ≤ W := inf_le_left.trans inf_le_left
  have hW₁_D : W₁ ≤ D.neighborhood := inf_le_left.trans inf_le_right
  have hW₁_Vm : ∀ m, W₁ ≤ Vm m := fun m => inf_le_right.trans fun _ hx => Set.mem_iInter.mp hx m
  let lhs₁ : Γ(U.left, W₁) := U.left.presheaf.map (homOfLE hW₁_W).op c
  let rhs₁ : Γ(U.left, W₁) := ∑ m : Fin n,
    U.left.presheaf.map (homOfLE (hW₁_Vm m)).op (am m) *
      U.left.presheaf.map (homOfLE hW₁_D).op (t_sec m)
  have hgerm_eq₁ : U.left.presheaf.germ W₁ u.underlying huW₁ lhs₁ =
      U.left.presheaf.germ W₁ u.underlying huW₁ rhs₁ := by
    rw [map_sum]
    have hL : U.left.presheaf.germ W₁ u.underlying huW₁ lhs₁ = c_germ :=
      U.left.presheaf.germ_res_apply (homOfLE hW₁_W) u.underlying huW₁ c
    rw [hL, ← ha_eq]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [map_mul, U.left.presheaf.germ_res_apply (homOfLE (hW₁_Vm m)) u.underlying huW₁ (am m),
      U.left.presheaf.germ_res_apply (homOfLE hW₁_D) u.underlying huW₁ (t_sec m), ham m, smul_eq_mul]
  obtain ⟨W₀, huW₀, iU, iV, hsec_eq⟩ :=
    TopCat.Presheaf.germ_eq U.left.presheaf u.underlying huW₁ huW₁ lhs₁ rhs₁ hgerm_eq₁
  have hW₀_le : W₀ ≤ W₁ := iU.le
  have hsec_eq' : U.left.presheaf.map (homOfLE hW₀_le).op lhs₁ =
      U.left.presheaf.map (homOfLE hW₀_le).op rhs₁ := hsec_eq
  let a₀ : Fin n → Γ(U.left, W₀) := fun m =>
    U.left.presheaf.map (homOfLE (hW₀_le.trans (hW₁_Vm m))).op (am m)
  have hF_sum : F =ᶠ[nhds p₀] fun y : Fin n → ℂ =>
      ∑ m : Fin n, Point.evaluate W₀ (a₀ m) (eU.symm y) * (y m - p₀ m) := by
    have hcont : ContinuousAt eU.symm p₀ := eU.continuousAt_symm hp₀_target
    have heU0 : eU.symm p₀ = u := eU.left_inv (mem_localChart_source U n u)
    have hW₀_ev : ∀ᶠ y in nhds p₀, eU.symm y ∈ Point.overOpen W₀ :=
      hcont ((Point.isOpen_overOpen W₀).mem_nhds (heU0.symm ▸ huW₀))
    filter_upwards [eU.open_target.mem_nhds hp₀_target, hW₀_ev] with y hyT hyW₀
    have hyD : eU.symm y ∈ Point.overOpen D.neighborhood := (hW₀_le.trans hW₁_D) hyW₀
    have hL : F y = Point.evaluate W₀ (U.left.presheaf.map (homOfLE hW₀_le).op lhs₁) (eU.symm y) := by
      dsimp only [F, lhs₁]
      rw [Point.evaluate_res (hW₀_le.trans hW₁_W) c (eU.symm y) hyW₀]
      congr 1
      rw [← Functor.map_comp_apply, ← op_comp]; rfl
    rw [hL, hsec_eq']
    rw [← Point.evaluationHom_apply W₀ ⟨eU.symm y, hyW₀⟩, map_sum, map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [map_mul, map_mul, Point.evaluationHom_apply, Point.evaluationHom_apply]
    congr 1
    · change Point.evaluate W₀ (U.left.presheaf.map (homOfLE hW₀_le).op
          (U.left.presheaf.map (homOfLE (hW₁_Vm m)).op (am m))) (eU.symm y) =
        Point.evaluate W₀ (a₀ m) (eU.symm y)
      congr 1; rw [← Functor.map_comp_apply, ← op_comp]; rfl
    · have ht_res : Point.evaluate W₀
          (U.left.presheaf.map (homOfLE hW₀_le).op
            (U.left.presheaf.map (homOfLE hW₁_D).op (t_sec m))) (eU.symm y) =
          Point.evaluate D.neighborhood (t_sec m) (eU.symm y) := by
        rw [← Functor.map_comp_apply, ← op_comp]
        exact (Point.evaluate_res (hW₀_le.trans hW₁_D) (t_sec m) (eU.symm y) hyW₀).symm
      rw [ht_res]
      dsimp only [t_sec, t_poly]
      rw [map_sub, ← Point.evaluationHom_apply D.neighborhood ⟨eU.symm y, hyD⟩, map_sub,
        Point.evaluationHom_apply, Point.evaluationHom_apply,
        hev_Xm (eU.symm y) hyD m, hev_C (eU.symm y) hyD (p₀ m)]
      have hyS : eU.symm y ∈ eU.source := eU.map_target hyT
      have hchart_y := localChart_apply_of_mem U n u (eU.symm y) hyS
      rw [← congrFun hchart_y m, eU.right_inv hyT]
  let proj : Fin n → ((Fin n → ℂ) →L[ℂ] ℂ) :=
    fun m => ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) m
  have hF_deriv_sum : HasFDerivAt F
      (∑ m : Fin n, Point.evaluate W₀ (a₀ m) u • proj m) p₀ := by
    have hsum : HasFDerivAt
        (fun y : Fin n → ℂ =>
          ∑ m : Fin n, Point.evaluate W₀ (a₀ m) (eU.symm y) * (y m - p₀ m))
        (∑ m : Fin n, Point.evaluate W₀ (a₀ m) u • proj m) p₀ := by
      refine HasFDerivAt.fun_sum fun m _ => ?_
      have hA : AnalyticAt ℂ (fun y => Point.evaluate W₀ (a₀ m) (eU.symm y)) p₀ := by
        apply analyticAt_localChart_symm_evaluate U n u hp₀_target W₀ (a₀ m)
        change eU.symm p₀ ∈ Point.overOpen W₀
        rw [eU.left_inv (mem_localChart_source U n u)]
        exact huW₀
      have hlin : HasFDerivAt (fun y : Fin n → ℂ => y m - p₀ m) (proj m) p₀ :=
        (proj m).hasFDerivAt.sub_const (p₀ m)
      have hmul := hA.differentiableAt.hasFDerivAt.fun_mul hlin
      have hA0 : Point.evaluate W₀ (a₀ m) (eU.symm p₀) = Point.evaluate W₀ (a₀ m) u := by
        rw [eU.left_inv (mem_localChart_source U n u)]
      have hmul' : HasFDerivAt
          (fun y : Fin n → ℂ => Point.evaluate W₀ (a₀ m) (eU.symm y) * (y m - p₀ m))
          (Point.evaluate W₀ (a₀ m) u • proj m) p₀ := by
        have hder : Point.evaluate W₀ (a₀ m) (eU.symm p₀) • proj m +
            (p₀ m - p₀ m) • fderiv ℂ (fun y => Point.evaluate W₀ (a₀ m) (eU.symm y)) p₀ =
            Point.evaluate W₀ (a₀ m) u • proj m := by
          ext v
          simp [hA0]
        exact hder ▸ hmul
      exact hmul'
    exact hsum.congr_of_eventuallyEq hF_sum
  have hsum_zero : (∑ m : Fin n, Point.evaluate W₀ (a₀ m) u • proj m) = 0 := by
    rw [← hF_deriv_sum.fderiv]
    exact hfderiv
  have ha_mem_max : ∀ m : Fin n, a m ∈ IsLocalRing.maximalIdeal R := by
    intro m
    have hev0 : Point.evaluate W₀ (a₀ m) u = 0 := by
      have h1 := congrArg (fun L : (Fin n → ℂ) →L[ℂ] ℂ => L (Pi.single m 1)) hsum_zero
      simp only [proj, sum_apply, smul_apply, ContinuousLinearMap.proj_apply, zero_apply,
        Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte] at h1
      exact h1
    have hgerm_a : U.left.presheaf.germ W₀ u.underlying huW₀ (a₀ m) = a m := by
      dsimp only [a₀]
      rw [U.left.presheaf.germ_res_apply (homOfLE (hW₀_le.trans (hW₁_Vm m))) u.underlying huW₀ (am m)]
      exact ham m
    rw [← hgerm_a, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    have hmemBasic : u ∈ Point.overOpen (U.left.basicOpen (a₀ m)) :=
      (U.left.mem_basicOpen' (a₀ m) ⟨u.underlying, huW₀⟩).mpr hu
    exact (Point.mem_overOpen_basicOpen_iff_evaluate_ne_zero (X := U) (U := W₀)
      (a₀ m) u huW₀).mp hmemBasic hev0
  change c_germ ∈ (IsLocalRing.maximalIdeal R) ^ 2
  rw [← ha_eq, sq]
  refine Ideal.sum_mem _ fun m _ => ?_
  rw [smul_eq_mul]
  refine Ideal.mul_mem_mul (ha_mem_max m) ?_
  rw [hmax_span]
  exact Ideal.subset_span ⟨m, rfl⟩

end HodgeAtoms
