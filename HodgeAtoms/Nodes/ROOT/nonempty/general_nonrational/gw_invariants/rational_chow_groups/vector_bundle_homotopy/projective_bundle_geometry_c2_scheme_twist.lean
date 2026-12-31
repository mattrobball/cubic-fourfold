module

public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Scheme.ProjectiveBundle.Defs
public import TauCeti.AlgebraicGeometry.LineBundle.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus
public import TauCeti.AlgebraicGeometry.Modules.Tensor.Sections
import Hironaka.Scheme.ProjectiveBundle.Affine.Map
import Hironaka.Scheme.Modules.Sections

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open TauCeti.AlgebraicGeometry
open scoped MonoidalCategory

namespace HodgeAtoms.Stack

universe u

/-- Scaling a module by a unit induces the identity morphism on its affine projective bundle. -/
private theorem affine_smul_id_u
    {R : Type u} [CommRing R] {M : Type u} [AddCommGroup M] [Module R M]
    (v : Rˣ)
    (hspan : Submodule.span R
      (Set.range ((v : R) • (LinearMap.id : M →ₗ[R] M))) = ⊤) :
    affineProjectiveBundle.map (RingHom.id R)
      ((v : R) • (LinearMap.id : M →ₗ[R] M)) hspan =
        𝟙 (affineProjectiveBundle R M) := by
  let 𝒜 := SymmetricAlgebra.grading R M
  let f : Rˣ → (M →ₗ[R] M) := fun w ↦ (w : R) • LinearMap.id
  let F : Rˣ → (𝒜 →+*ᵍ 𝒜) := fun w ↦
    SymmetricAlgebra.hironakaGradedMap (RingHom.id R) (f w)
  have hF_deg : ∀ (w : Rˣ) {n : ℕ} {x : SymmetricAlgebra R M},
      x ∈ 𝒜 n → F w x = (w : R) ^ n • x := by
    intro w n x hx
    induction hx using Submodule.pow_induction_on_left' with
    | algebraMap r =>
      change F w (algebraMap R _ r) = (w : R) ^ 0 • algebraMap R _ r
      rw [pow_zero, one_smul]
      let := SymmetricAlgebra.algebraOfRingHom (N := M) (RingHom.id R)
      exact AlgHom.commutes (SymmetricAlgebra.lift (SymmetricAlgebra.ιₛₗ (RingHom.id R) (f w))) r
    | add x y i hx hy ihx ihy =>
      rw [map_add, ihx, ihy, smul_add]
    | mem_mul m hm i x hx ih =>
      obtain ⟨m, rfl⟩ := hm
      rw [map_mul, ih]
      have hι : F w (SymmetricAlgebra.ι R M m) = SymmetricAlgebra.ι R M (f w m) := by
        let := SymmetricAlgebra.algebraOfRingHom (N := M) (RingHom.id R)
        exact SymmetricAlgebra.lift_ι_apply (SymmetricAlgebra.ιₛₗ (RingHom.id R) (f w)) m
      rw [hι]
      change SymmetricAlgebra.ι R M ((w : R) • m) * ((w : R) ^ i • x) =
        (w : R) ^ (i + 1) • (SymmetricAlgebra.ι R M m * x)
      rw [LinearMap.map_smul, smul_mul_assoc, mul_smul_comm, smul_smul, pow_succ']
  have hF_inv : ∀ x : SymmetricAlgebra R M, F v⁻¹ (F v x) = x := by
    have hcomp : (F v⁻¹).comp (F v) = GradedRingHom.id 𝒜 := by
      have h1 := (SymmetricAlgebra.gradedMap_eq_comp (RingHom.id R) (RingHom.id R)
        (f v) (f v⁻¹) LinearMap.id (fun m ↦ by
          change m = (↑v⁻¹ : R) • ((v : R) • m)
          rw [smul_smul, Units.inv_mul, one_smul])).symm
      exact h1.trans (SymmetricAlgebra.gradedMap_eq_id LinearMap.id (fun _ ↦ rfl))
    intro x
    exact congrArg (fun (g : 𝒜 →+*ᵍ 𝒜) ↦ g x) hcomp
  let hF := SymmetricAlgebra.irrelevant_le_map_gradedMap (RingHom.id R) (f v) hspan
  have hcomap : ∀ p : ProjectiveSpectrum 𝒜, ProjectiveSpectrum.comap (F v) hF p = p := by
    intro p
    have hmem : ∀ (w : Rˣ) (x : SymmetricAlgebra R M),
        x ∈ p.asHomogeneousIdeal.toIdeal → F w x ∈ p.asHomogeneousIdeal.toIdeal := by
      intro w x hx
      classical
      rw [← DirectSum.sum_support_decompose 𝒜 x, map_sum]
      refine Ideal.sum_mem _ fun d _ ↦ ?_
      rw [hF_deg w (Subtype.coe_prop _), Algebra.smul_def]
      exact Ideal.mul_mem_left _ _ (p.asHomogeneousIdeal.isHomogeneous d hx)
    apply ProjectiveSpectrum.ext
    apply HomogeneousIdeal.ext
    apply Ideal.ext
    intro x
    refine ⟨fun hFx ↦ ?_, fun hx ↦ hmem v x hx⟩
    have h' := hmem v⁻¹ (F v x) hFx
    rwa [hF_inv x] at h'
  have hbase : (Proj.map (F v) hF).base =
      (𝟙 (Proj 𝒜) : Scheme.Hom (Proj 𝒜) (Proj 𝒜)).base := by
    ext p
    exact hcomap p
  have hloc : ∀ (p q : ProjectiveSpectrum 𝒜) (hpq : p = q)
      (hcom : p.asHomogeneousIdeal.toSubmodule =
        Ideal.comap (F v) q.asHomogeneousIdeal.toSubmodule)
      (z : HomogeneousLocalization.AtPrime 𝒜 p.asHomogeneousIdeal.toSubmodule),
      HomogeneousLocalization.localRingHom (F v) p.asHomogeneousIdeal.toSubmodule
        q.asHomogeneousIdeal.toSubmodule hcom z = hpq ▸ z := by
    rintro p _ rfl hcom z
    obtain ⟨c, rfl⟩ := z.mk_surjective
    ext
    change Localization.mk (F v (c.num : SymmetricAlgebra R M))
        ⟨F v (c.den : SymmetricAlgebra R M), _⟩ =
      Localization.mk (c.num : SymmetricAlgebra R M)
        ⟨(c.den : SymmetricAlgebra R M), c.den_mem⟩
    rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    refine ⟨1, ?_⟩
    simp only [OneMemClass.coe_one, one_mul]
    rw [hF_deg v c.num.2, hF_deg v c.den.2, smul_mul_assoc, mul_smul_comm]
  change Proj.map (F v) hF = 𝟙 (Proj 𝒜)
  refine Scheme.Hom.ext hbase fun U ↦ ?_
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro s
  apply Subtype.ext
  funext y
  have hyU : ProjectiveSpectrum.comap (F v) hF y.1 ∈
      (U : TopologicalSpace.Opens (ProjectiveSpectrum.top 𝒜)) := by
    rw [hcomap y.1]
    exact y.2
  have hloc_sec : ∀ (p q : ProjectiveSpectrum 𝒜) (hpq : p = q)
      (hp : p ∈ (U : TopologicalSpace.Opens (ProjectiveSpectrum.top 𝒜)))
      (hq : q ∈ (U : TopologicalSpace.Opens (ProjectiveSpectrum.top 𝒜)))
      (hcom : p.asHomogeneousIdeal.toSubmodule =
        Ideal.comap (F v) q.asHomogeneousIdeal.toSubmodule),
      HomogeneousLocalization.localRingHom (F v) p.asHomogeneousIdeal.toSubmodule
        q.asHomogeneousIdeal.toSubmodule hcom (s.1 ⟨p, hp⟩) = s.1 ⟨q, hq⟩ := by
    rintro p _ rfl hp hq hcom
    exact hloc p p rfl hcom (s.1 ⟨p, hp⟩)
  exact hloc_sec (ProjectiveSpectrum.comap (F v) hF y.1) y.1 (hcomap y.1) hyU y.2 rfl

/-- Tensoring a quasi-coherent module with a nowhere-vanishing section of an invertible sheaf
on an open subset is bijective. -/
private theorem tmulRight_bijective_of_le_nonvanishingLocus
    {X : Scheme.{u}} (E : X.Modules) (K : InvertibleSheaf X)
    {U : X.Opens} (t : Γ(K.obj, U)) (ht : U ≤ K.obj.nonvanishingLocus t) :
    Function.Bijective (Scheme.Modules.tmulRight E t) := by
  refine Scheme.Modules.bijective_tmulRight E t fun W i ↦ ?_
  have h := (Scheme.Modules.le_nonvanishingLocus_iff t (𝟙 U)).mp ht W i
  simpa using h

/-- The linear equivalence `Γ(E, U) ≃ₗ[Γ(X, U)] Γ(E ⊗ K, U)` given by tensoring with a
nowhere-vanishing section `t` of an invertible sheaf `K`. -/
private noncomputable def tmulRightEquiv
    {X : Scheme.{u}} (E : X.Modules) (K : InvertibleSheaf X)
    {U : X.Opens} (t : Γ(K.obj, U)) (ht : U ≤ K.obj.nonvanishingLocus t) :
    Γ(E, U) ≃ₗ[Γ(X, U)] Γ(E ⊗ K.obj, U) :=
  LinearEquiv.ofBijective (Scheme.Modules.tmulRight E t)
    (tmulRight_bijective_of_le_nonvanishingLocus E K t ht)

private theorem tmulRightEquiv_span_fwd
    {X : Scheme.{u}} (E : X.Modules) (K : InvertibleSheaf X)
    {U : X.Opens} (t : Γ(K.obj, U)) (ht : U ≤ K.obj.nonvanishingLocus t) :
    Submodule.span Γ(X, U) (Set.range (tmulRightEquiv E K t ht).toLinearMap) = ⊤ := by
  rw [Submodule.eq_top_iff']
  intro y
  obtain ⟨x, rfl⟩ := (tmulRightEquiv E K t ht).surjective y
  exact Submodule.subset_span ⟨x, rfl⟩

private theorem tmulRightEquiv_span_bwd
    {X : Scheme.{u}} (E : X.Modules) (K : InvertibleSheaf X)
    {U : X.Opens} (t : Γ(K.obj, U)) (ht : U ≤ K.obj.nonvanishingLocus t) :
    Submodule.span Γ(X, U) (Set.range (tmulRightEquiv E K t ht).symm.toLinearMap) = ⊤ := by
  rw [Submodule.eq_top_iff']
  intro y
  obtain ⟨x, rfl⟩ := (tmulRightEquiv E K t ht).symm.surjective y
  exact Submodule.subset_span ⟨x, rfl⟩

/-- The local forward map `P(Γ(E ⊗ K, U)) ⟶ P(Γ(E, U))` induced by `tmulRight E t`. -/
private noncomputable def twistFwdMap
    {X : Scheme.{u}} (E : X.Modules) [E.IsQuasicoherent] (K : InvertibleSheaf X)
    (U : X.affineOpens) (t : Γ(K.obj, U.1)) (ht : U.1 ≤ K.obj.nonvanishingLocus t) :
    (projectiveBundleFunctor (E ⊗ K.obj)).obj U ⟶ (projectiveBundleFunctor E).obj U :=
  affineProjectiveBundle.mapHom (𝟙 Γ(X, U.1)) (tmulRightEquiv E K t ht).toLinearMap
    (tmulRightEquiv_span_fwd E K t ht)

/-- The local backward map `P(Γ(E, U)) ⟶ P(Γ(E ⊗ K, U))` induced by `(tmulRight E t).symm`. -/
private noncomputable def twistBwdMap
    {X : Scheme.{u}} (E : X.Modules) [E.IsQuasicoherent] (K : InvertibleSheaf X)
    (U : X.affineOpens) (t : Γ(K.obj, U.1)) (ht : U.1 ≤ K.obj.nonvanishingLocus t) :
    (projectiveBundleFunctor E).obj U ⟶ (projectiveBundleFunctor (E ⊗ K.obj)).obj U :=
  affineProjectiveBundle.mapHom (𝟙 Γ(X, U.1)) (tmulRightEquiv E K t ht).symm.toLinearMap
    (tmulRightEquiv_span_bwd E K t ht)

private theorem twistFwd_bwd
    {X : Scheme.{u}} (E : X.Modules) [E.IsQuasicoherent] (K : InvertibleSheaf X)
    (U : X.affineOpens) (t : Γ(K.obj, U.1)) (ht : U.1 ≤ K.obj.nonvanishingLocus t) :
    twistFwdMap E K U t ht ≫ twistBwdMap E K U t ht = 𝟙 _ := by
  have hcomp := (affineProjectiveBundle.mapHom_eq_comp (Category.comp_id (𝟙 Γ(X, U.1))).symm
    (tmulRightEquiv E K t ht).symm.toLinearMap (tmulRightEquiv E K t ht).toLinearMap LinearMap.id
    (fun y ↦ ((tmulRightEquiv E K t ht).apply_symm_apply y).symm)
    (tmulRightEquiv_span_bwd E K t ht) (tmulRightEquiv_span_fwd E K t ht)
    (by rw [Submodule.eq_top_iff']; intro y; exact Submodule.subset_span ⟨y, rfl⟩)).symm
  exact hcomp.trans (affineProjectiveBundle.mapHom_eq_id rfl LinearMap.id (fun _ ↦ rfl) _)

private theorem twistBwd_fwd
    {X : Scheme.{u}} (E : X.Modules) [E.IsQuasicoherent] (K : InvertibleSheaf X)
    (U : X.affineOpens) (t : Γ(K.obj, U.1)) (ht : U.1 ≤ K.obj.nonvanishingLocus t) :
    twistBwdMap E K U t ht ≫ twistFwdMap E K U t ht = 𝟙 _ := by
  have hcomp := (affineProjectiveBundle.mapHom_eq_comp (Category.comp_id (𝟙 Γ(X, U.1))).symm
    (tmulRightEquiv E K t ht).toLinearMap (tmulRightEquiv E K t ht).symm.toLinearMap LinearMap.id
    (fun x ↦ ((tmulRightEquiv E K t ht).symm_apply_apply x).symm)
    (tmulRightEquiv_span_fwd E K t ht) (tmulRightEquiv_span_bwd E K t ht)
    (by rw [Submodule.eq_top_iff']; intro y; exact Submodule.subset_span ⟨y, rfl⟩)).symm
  exact hcomp.trans (affineProjectiveBundle.mapHom_eq_id rfl LinearMap.id (fun _ ↦ rfl) _)

private theorem twistFwd_indep
    {X : Scheme.{u}} (E : X.Modules) [E.IsQuasicoherent] (K : InvertibleSheaf X)
    (U : X.affineOpens) (t₁ t₂ : Γ(K.obj, U.1))
    (ht₁ : U.1 ≤ K.obj.nonvanishingLocus t₁) (ht₂ : U.1 ≤ K.obj.nonvanishingLocus t₂) :
    twistFwdMap E K U t₁ ht₁ = twistFwdMap E K U t₂ ht₂ := by
  obtain ⟨r, hr⟩ := Scheme.Modules.surjective_smul_of_le_nonvanishingLocus ht₂ t₁
  obtain ⟨r', hr'⟩ := Scheme.Modules.surjective_smul_of_le_nonvanishingLocus ht₁ t₂
  dsimp only at hr hr'
  have hmul : r' * r = 1 :=
    Scheme.Modules.injective_smul_of_le_nonvanishingLocus ht₂ (by
      change (r' * r) • t₂ = (1 : Γ(X, U.1)) • t₂
      rw [mul_smul, hr, hr', one_smul])
  let v : Γ(X, U.1)ˣ := ⟨r, r', by rw [mul_comm, hmul], hmul⟩
  have hspan_v : Submodule.span Γ(X, U.1)
      (Set.range ((v : Γ(X, U.1)) • (LinearMap.id : Γ(E ⊗ K.obj, U.1) →ₗ[Γ(X, U.1)]
        Γ(E ⊗ K.obj, U.1)))) = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro y
    refine Submodule.subset_span ⟨(↑v⁻¹ : Γ(X, U.1)) • y, ?_⟩
    change (v : Γ(X, U.1)) • ((↑v⁻¹ : Γ(X, U.1)) • y) = y
    rw [smul_smul, Units.mul_inv, one_smul]
  have hcomp := affineProjectiveBundle.mapHom_eq_comp (Category.comp_id (𝟙 Γ(X, U.1))).symm
    (tmulRightEquiv E K t₂ ht₂).toLinearMap
    ((v : Γ(X, U.1)) • (LinearMap.id : Γ(E ⊗ K.obj, U.1) →ₗ[Γ(X, U.1)] Γ(E ⊗ K.obj, U.1)))
    (tmulRightEquiv E K t₁ ht₁).toLinearMap
    (fun x ↦ by
      change Scheme.Modules.tmulRight E t₁ x = (v : Γ(X, U.1)) • Scheme.Modules.tmulRight E t₂ x
      rw [← hr, Scheme.Modules.tmulRight_smul])
    (tmulRightEquiv_span_fwd E K t₂ ht₂) hspan_v (tmulRightEquiv_span_fwd E K t₁ ht₁)
  have hid : affineProjectiveBundle.mapHom (𝟙 Γ(X, U.1))
      ((v : Γ(X, U.1)) • (LinearMap.id : Γ(E ⊗ K.obj, U.1) →ₗ[Γ(X, U.1)]
        Γ(E ⊗ K.obj, U.1))) hspan_v = 𝟙 _ :=
    affine_smul_id_u v hspan_v
  change twistFwdMap E K U t₁ ht₁ = _ at hcomp
  rw [hcomp, hid, Category.id_comp]
  rfl

private theorem twistFwd_nat
    {X : Scheme.{u}} (E : X.Modules) [E.IsQuasicoherent] (K : InvertibleSheaf X)
    {W U : X.affineOpens} (hWU : W ≤ U) (t : Γ(K.obj, U.1))
    (ht : U.1 ≤ K.obj.nonvanishingLocus t)
    (htW : W.1 ≤ K.obj.nonvanishingLocus
      (K.obj.presheaf.map (homOfLE (X := X.Opens) (show W.1 ≤ U.1 from hWU)).op t)) :
    (projectiveBundleFunctor (E ⊗ K.obj)).map (homOfLE hWU) ≫ twistFwdMap E K U t ht =
      twistFwdMap E K W
        (K.obj.presheaf.map (homOfLE (X := X.Opens) (show W.1 ≤ U.1 from hWU)).op t) htW ≫
        (projectiveBundleFunctor E).map (homOfLE hWU) := by
  have hWU' : W.1 ≤ U.1 := hWU
  let φ : Γ(X, U.1) ⟶ Γ(X, W.1) := X.presheaf.map (homOfLE (X := X.Opens) hWU').op
  let tW := K.obj.presheaf.map (homOfLE (X := X.Opens) hWU').op t
  let k : Γ(E, U.1) →ₛₗ[φ.hom] Γ(E ⊗ K.obj, W.1) :=
    (tmulRightEquiv E K tW htW).toLinearMap.comp (E.restrictionMap hWU')
  have hspan_k : Submodule.span Γ(X, W.1) (Set.range k) = ⊤ := by
    have hres : Submodule.span Γ(X, W.1) (Set.range (E.restrictionMap hWU')) = ⊤ :=
      Scheme.Modules.span_range_restrictionMap_eq_top E (affineOpens_isAffineOpen W)
        (affineOpens_isAffineOpen U) hWU'
    rw [show Set.range k = (tmulRightEquiv E K tW htW).toLinearMap '' Set.range (E.restrictionMap hWU') by
      ext y; simp [k, Set.mem_image, Set.mem_range]]
    rw [← Submodule.map_span, hres, Submodule.map_top, LinearMap.range_eq_top.mpr
      (tmulRightEquiv E K tW htW).surjective]
  have h1 := (affineProjectiveBundle.mapHom_eq_comp (Category.id_comp φ).symm
    (tmulRightEquiv E K t ht).toLinearMap ((E ⊗ K.obj).restrictionMap hWU') k
    (fun x ↦ by
      change Scheme.Modules.tmulRight E tW (E.presheaf.map (homOfLE (X := X.Opens) hWU').op x) =
        (E ⊗ K.obj).presheaf.map (homOfLE (X := X.Opens) hWU').op (Scheme.Modules.tmulRight E t x)
      exact (Scheme.Modules.map_tmulRight E (homOfLE (X := X.Opens) hWU') t x).symm)
    (tmulRightEquiv_span_fwd E K t ht)
    (Scheme.Modules.span_range_restrictionMap_eq_top (E ⊗ K.obj)
      (affineOpens_isAffineOpen W) (affineOpens_isAffineOpen U) hWU')
    hspan_k).symm
  have h2 := affineProjectiveBundle.mapHom_eq_comp (Category.comp_id φ).symm
    (E.restrictionMap hWU') (tmulRightEquiv E K tW htW).toLinearMap k
    (fun _ ↦ rfl)
    (Scheme.Modules.span_range_restrictionMap_eq_top E
      (affineOpens_isAffineOpen W) (affineOpens_isAffineOpen U) hWU')
    (tmulRightEquiv_span_fwd E K tW htW) hspan_k
  exact h1.trans h2

private theorem twistBwd_nat
    {X : Scheme.{u}} (E : X.Modules) [E.IsQuasicoherent] (K : InvertibleSheaf X)
    {W U : X.affineOpens} (hWU : W ≤ U) (t : Γ(K.obj, U.1))
    (ht : U.1 ≤ K.obj.nonvanishingLocus t)
    (htW : W.1 ≤ K.obj.nonvanishingLocus
      (K.obj.presheaf.map (homOfLE (X := X.Opens) (show W.1 ≤ U.1 from hWU)).op t)) :
    (projectiveBundleFunctor E).map (homOfLE hWU) ≫ twistBwdMap E K U t ht =
      twistBwdMap E K W
        (K.obj.presheaf.map (homOfLE (X := X.Opens) (show W.1 ≤ U.1 from hWU)).op t) htW ≫
        (projectiveBundleFunctor (E ⊗ K.obj)).map (homOfLE hWU) := by
  let tW := K.obj.presheaf.map (homOfLE (X := X.Opens) (show W.1 ≤ U.1 from hWU)).op t
  calc (projectiveBundleFunctor E).map (homOfLE hWU) ≫ twistBwdMap E K U t ht
      = (twistBwdMap E K W tW htW ≫ twistFwdMap E K W tW htW) ≫
          (projectiveBundleFunctor E).map (homOfLE hWU) ≫ twistBwdMap E K U t ht := by
          rw [twistBwd_fwd E K W tW htW, Category.id_comp]
    _ = twistBwdMap E K W tW htW ≫
          (twistFwdMap E K W tW htW ≫ (projectiveBundleFunctor E).map (homOfLE hWU)) ≫
          twistBwdMap E K U t ht := by simp only [Category.assoc]
    _ = twistBwdMap E K W tW htW ≫
          ((projectiveBundleFunctor (E ⊗ K.obj)).map (homOfLE hWU) ≫ twistFwdMap E K U t ht) ≫
          twistBwdMap E K U t ht := by rw [← twistFwd_nat E K hWU t ht htW]
    _ = twistBwdMap E K W tW htW ≫
          (projectiveBundleFunctor (E ⊗ K.obj)).map (homOfLE hWU) := by
          rw [Category.assoc, twistFwd_bwd E K U t ht, Category.comp_id]

private theorem exists_twist_bundle_iso_with_spec
    {X : Scheme.{u}} (E : X.Modules) [E.IsQuasicoherent] (K : InvertibleSheaf X) :
    ∃ e : (E ⊗ K.obj).projectiveBundle ≅ E.projectiveBundle,
      e.hom ≫ E.projectiveBundleπ = (E ⊗ K.obj).projectiveBundleπ ∧
      ∀ (U : X.affineOpens) (t : Γ(K.obj, U.1)) (ht : U.1 ≤ K.obj.nonvanishingLocus t),
        colimit.ι (projectiveBundleGluingData (E ⊗ K.obj)).functor U ≫ e.hom =
          twistFwdMap E K U t ht ≫ colimit.ι (projectiveBundleGluingData E).functor U := by
  let Good : Type u :=
    {U : X.affineOpens // ∃ t : Γ(K.obj, U.1), U.1 ≤ K.obj.nonvanishingLocus t}
  let chosenT : ∀ i : Good, Γ(K.obj, i.1.1) := fun i ↦ Classical.choose i.2
  have chosenT_spec : ∀ i : Good, i.1.1 ≤ K.obj.nonvanishingLocus (chosenT i) :=
    fun i ↦ Classical.choose_spec i.2
  have hexists_good : ∀ x : X, ∃ i : Good, x ∈ i.1.1 := by
    intro x
    obtain ⟨V, triv, hxV⟩ := Scheme.Modules.exists_mem_trivialization K.obj x
    obtain ⟨U, hUaff, hxU, hUV⟩ :=
      TopologicalSpace.Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens hxV
    let s := Scheme.Modules.trivializationGenerator K.obj triv
    let t := K.obj.presheaf.map (homOfLE hUV).op s
    have ht : U ≤ K.obj.nonvanishingLocus t := by
      rw [Scheme.Modules.nonvanishingLocus_map,
        Scheme.Modules.nonvanishingLocus_trivializationGenerator]
      exact le_inf le_rfl hUV
    exact ⟨⟨⟨U, hUaff⟩, ⟨t, ht⟩⟩, hxU⟩
  let D_EK := projectiveBundleGluingData (E ⊗ K.obj)
  let D_E := projectiveBundleGluingData E
  let 𝒰_EK : Scheme.OpenCover.{u} (E ⊗ K.obj).projectiveBundle :=
    { I₀ := Good
      X := fun i ↦ (projectiveBundleFunctor (E ⊗ K.obj)).obj i.1
      f := fun i ↦ colimit.ι D_EK.functor i.1
      mem₀ := by
        rw [Scheme.presieve₀_mem_precoverage_iff]
        refine ⟨fun z ↦ ?_, fun i ↦ D_EK.cover.map_prop i.1⟩
        obtain ⟨i, hi⟩ := hexists_good ((E ⊗ K.obj).projectiveBundleπ z)
        refine ⟨i, ?_⟩
        have hz : z ∈ D_EK.toBase ⁻¹' Set.range (X.directedAffineCover.f i.1) :=
          ⟨⟨(E ⊗ K.obj).projectiveBundleπ z, hi⟩, rfl⟩
        rwa [D_EK.preimage_toBase_eq_range_ι i.1] at hz }
  let 𝒰_E : Scheme.OpenCover.{u} E.projectiveBundle :=
    { I₀ := Good
      X := fun i ↦ (projectiveBundleFunctor E).obj i.1
      f := fun i ↦ colimit.ι D_E.functor i.1
      mem₀ := by
        rw [Scheme.presieve₀_mem_precoverage_iff]
        refine ⟨fun z ↦ ?_, fun i ↦ D_E.cover.map_prop i.1⟩
        obtain ⟨i, hi⟩ := hexists_good (E.projectiveBundleπ z)
        refine ⟨i, ?_⟩
        have hz : z ∈ D_E.toBase ⁻¹' Set.range (X.directedAffineCover.f i.1) :=
          ⟨⟨E.projectiveBundleπ z, hi⟩, rfl⟩
        rwa [D_E.preimage_toBase_eq_range_ι i.1] at hz }
  let homChart : ∀ i : Good, 𝒰_EK.X i ⟶ E.projectiveBundle :=
    fun i ↦ twistFwdMap E K i.1 (chosenT i) (chosenT_spec i) ≫ 𝒰_E.f i
  let invChart : ∀ i : Good, 𝒰_E.X i ⟶ (E ⊗ K.obj).projectiveBundle :=
    fun i ↦ twistBwdMap E K i.1 (chosenT i) (chosenT_spec i) ≫ 𝒰_EK.f i
  let hom : (E ⊗ K.obj).projectiveBundle ⟶ E.projectiveBundle :=
    𝒰_EK.glueMorphisms homChart (fun i j ↦ by
      apply Scheme.Cover.hom_ext (D_EK.cover.intersectionOfLocallyDirected i.1 j.1)
      rintro ⟨W, hW₁, hW₂⟩
      refine (pullback.lift_fst_assoc _ _ _ _).trans
        (Eq.trans ?_ (pullback.lift_snd_assoc _ _ _ _).symm)
      let W₀ : X.affineOpens := W
      have hW₁' : W₀ ≤ i.1 := leOfHom (X := X.affineOpens) hW₁
      have hW₂' : W₀ ≤ j.1 := leOfHom (X := X.affineOpens) hW₂
      let t₁ := K.obj.presheaf.map (homOfLE (X := X.Opens) (show W₀.1 ≤ i.1.1 from hW₁')).op
        (chosenT i)
      let t₂ := K.obj.presheaf.map (homOfLE (X := X.Opens) (show W₀.1 ≤ j.1.1 from hW₂')).op
        (chosenT j)
      have ht₁ : W₀.1 ≤ K.obj.nonvanishingLocus t₁ := by
        rw [Scheme.Modules.nonvanishingLocus_map]
        exact le_inf le_rfl ((show W₀.1 ≤ i.1.1 from hW₁').trans (chosenT_spec i))
      have ht₂ : W₀.1 ≤ K.obj.nonvanishingLocus t₂ := by
        rw [Scheme.Modules.nonvanishingLocus_map]
        exact le_inf le_rfl ((show W₀.1 ≤ j.1.1 from hW₂').trans (chosenT_spec j))
      change (projectiveBundleFunctor (E ⊗ K.obj)).map (homOfLE (X := X.affineOpens) hW₁') ≫
          (twistFwdMap E K i.1 (chosenT i) (chosenT_spec i) ≫ colimit.ι D_E.functor i.1) =
        (projectiveBundleFunctor (E ⊗ K.obj)).map (homOfLE (X := X.affineOpens) hW₂') ≫
          (twistFwdMap E K j.1 (chosenT j) (chosenT_spec j) ≫ colimit.ι D_E.functor j.1)
      calc (projectiveBundleFunctor (E ⊗ K.obj)).map (homOfLE (X := X.affineOpens) hW₁') ≫
            (twistFwdMap E K i.1 (chosenT i) (chosenT_spec i) ≫ colimit.ι D_E.functor i.1)
          = ((projectiveBundleFunctor (E ⊗ K.obj)).map (homOfLE (X := X.affineOpens) hW₁') ≫
              twistFwdMap E K i.1 (chosenT i) (chosenT_spec i)) ≫
              colimit.ι D_E.functor i.1 := (Category.assoc _ _ _).symm
        _ = twistFwdMap E K W₀ t₁ ht₁ ≫
              (projectiveBundleFunctor E).map (homOfLE (X := X.affineOpens) hW₁') ≫
              colimit.ι D_E.functor i.1 := by
              dsimp only [t₁]
              rw [twistFwd_nat E K hW₁' (chosenT i) (chosenT_spec i) ht₁]
              exact Category.assoc _ _ _
        _ = twistFwdMap E K W₀ t₁ ht₁ ≫ colimit.ι D_E.functor W₀ := by
              erw [colimit.w D_E.functor (homOfLE (X := X.affineOpens) hW₁')]
        _ = twistFwdMap E K W₀ t₂ ht₂ ≫ colimit.ι D_E.functor W₀ := by
              rw [twistFwd_indep E K W₀ t₁ t₂ ht₁ ht₂]
        _ = twistFwdMap E K W₀ t₂ ht₂ ≫
              (projectiveBundleFunctor E).map (homOfLE (X := X.affineOpens) hW₂') ≫
              colimit.ι D_E.functor j.1 := by
              erw [colimit.w D_E.functor (homOfLE (X := X.affineOpens) hW₂')]
        _ = ((projectiveBundleFunctor (E ⊗ K.obj)).map (homOfLE (X := X.affineOpens) hW₂') ≫
              twistFwdMap E K j.1 (chosenT j) (chosenT_spec j)) ≫
              colimit.ι D_E.functor j.1 := by
              erw [← Category.assoc]
              dsimp only [t₂]
              rw [← twistFwd_nat E K hW₂' (chosenT j) (chosenT_spec j) ht₂]
        _ = (projectiveBundleFunctor (E ⊗ K.obj)).map (homOfLE (X := X.affineOpens) hW₂') ≫
              (twistFwdMap E K j.1 (chosenT j) (chosenT_spec j) ≫ colimit.ι D_E.functor j.1) :=
              Category.assoc _ _ _)
  let inv : E.projectiveBundle ⟶ (E ⊗ K.obj).projectiveBundle :=
    𝒰_E.glueMorphisms invChart (fun i j ↦ by
      apply Scheme.Cover.hom_ext (D_E.cover.intersectionOfLocallyDirected i.1 j.1)
      rintro ⟨W, hW₁, hW₂⟩
      refine (pullback.lift_fst_assoc _ _ _ _).trans
        (Eq.trans ?_ (pullback.lift_snd_assoc _ _ _ _).symm)
      let W₀ : X.affineOpens := W
      have hW₁' : W₀ ≤ i.1 := leOfHom (X := X.affineOpens) hW₁
      have hW₂' : W₀ ≤ j.1 := leOfHom (X := X.affineOpens) hW₂
      let t₁ := K.obj.presheaf.map (homOfLE (X := X.Opens) (show W₀.1 ≤ i.1.1 from hW₁')).op
        (chosenT i)
      let t₂ := K.obj.presheaf.map (homOfLE (X := X.Opens) (show W₀.1 ≤ j.1.1 from hW₂')).op
        (chosenT j)
      have ht₁ : W₀.1 ≤ K.obj.nonvanishingLocus t₁ := by
        rw [Scheme.Modules.nonvanishingLocus_map]
        exact le_inf le_rfl ((show W₀.1 ≤ i.1.1 from hW₁').trans (chosenT_spec i))
      have ht₂ : W₀.1 ≤ K.obj.nonvanishingLocus t₂ := by
        rw [Scheme.Modules.nonvanishingLocus_map]
        exact le_inf le_rfl ((show W₀.1 ≤ j.1.1 from hW₂').trans (chosenT_spec j))
      have hbind : twistBwdMap E K W₀ t₁ ht₁ = twistBwdMap E K W₀ t₂ ht₂ := by
        calc twistBwdMap E K W₀ t₁ ht₁
            = twistBwdMap E K W₀ t₁ ht₁ ≫ (twistFwdMap E K W₀ t₂ ht₂ ≫ twistBwdMap E K W₀ t₂ ht₂) := by
                rw [twistFwd_bwd E K W₀ t₂ ht₂, Category.comp_id]
          _ = (twistBwdMap E K W₀ t₁ ht₁ ≫ twistFwdMap E K W₀ t₁ ht₁) ≫ twistBwdMap E K W₀ t₂ ht₂ := by
                rw [← twistFwd_indep E K W₀ t₁ t₂ ht₁ ht₂, Category.assoc]
          _ = twistBwdMap E K W₀ t₂ ht₂ := by rw [twistBwd_fwd E K W₀ t₁ ht₁, Category.id_comp]
      change (projectiveBundleFunctor E).map (homOfLE (X := X.affineOpens) hW₁') ≫
          (twistBwdMap E K i.1 (chosenT i) (chosenT_spec i) ≫ colimit.ι D_EK.functor i.1) =
        (projectiveBundleFunctor E).map (homOfLE (X := X.affineOpens) hW₂') ≫
          (twistBwdMap E K j.1 (chosenT j) (chosenT_spec j) ≫ colimit.ι D_EK.functor j.1)
      calc (projectiveBundleFunctor E).map (homOfLE (X := X.affineOpens) hW₁') ≫
            (twistBwdMap E K i.1 (chosenT i) (chosenT_spec i) ≫ colimit.ι D_EK.functor i.1)
          = ((projectiveBundleFunctor E).map (homOfLE (X := X.affineOpens) hW₁') ≫
              twistBwdMap E K i.1 (chosenT i) (chosenT_spec i)) ≫
              colimit.ι D_EK.functor i.1 := (Category.assoc _ _ _).symm
        _ = twistBwdMap E K W₀ t₁ ht₁ ≫
              (projectiveBundleFunctor (E ⊗ K.obj)).map (homOfLE (X := X.affineOpens) hW₁') ≫
              colimit.ι D_EK.functor i.1 := by
              dsimp only [t₁]
              rw [twistBwd_nat E K hW₁' (chosenT i) (chosenT_spec i) ht₁]
              exact Category.assoc _ _ _
        _ = twistBwdMap E K W₀ t₁ ht₁ ≫ colimit.ι D_EK.functor W₀ := by
              erw [colimit.w D_EK.functor (homOfLE (X := X.affineOpens) hW₁')]
        _ = twistBwdMap E K W₀ t₂ ht₂ ≫ colimit.ι D_EK.functor W₀ := by rw [hbind]
        _ = twistBwdMap E K W₀ t₂ ht₂ ≫
              (projectiveBundleFunctor (E ⊗ K.obj)).map (homOfLE (X := X.affineOpens) hW₂') ≫
              colimit.ι D_EK.functor j.1 := by
              erw [colimit.w D_EK.functor (homOfLE (X := X.affineOpens) hW₂')]
        _ = ((projectiveBundleFunctor E).map (homOfLE (X := X.affineOpens) hW₂') ≫
              twistBwdMap E K j.1 (chosenT j) (chosenT_spec j)) ≫
              colimit.ι D_EK.functor j.1 := by
              erw [← Category.assoc]
              dsimp only [t₂]
              rw [← twistBwd_nat E K hW₂' (chosenT j) (chosenT_spec j) ht₂]
        _ = (projectiveBundleFunctor E).map (homOfLE (X := X.affineOpens) hW₂') ≫
              (twistBwdMap E K j.1 (chosenT j) (chosenT_spec j) ≫ colimit.ι D_EK.functor j.1) :=
              Category.assoc _ _ _)
  have hhom_eq : ∀ i : Good, 𝒰_EK.f i ≫ hom = homChart i :=
    fun i ↦ 𝒰_EK.ι_glueMorphisms homChart _ i
  have hinv_eq : ∀ i : Good, 𝒰_E.f i ≫ inv = invChart i :=
    fun i ↦ 𝒰_E.ι_glueMorphisms invChart _ i
  have hhom_inv : hom ≫ inv = 𝟙 _ := by
    apply 𝒰_EK.hom_ext
    intro i
    calc 𝒰_EK.f i ≫ hom ≫ inv
        = (𝒰_EK.f i ≫ hom) ≫ inv := (Category.assoc _ _ _).symm
      _ = (twistFwdMap E K i.1 (chosenT i) (chosenT_spec i) ≫ 𝒰_E.f i) ≫ inv := by
            rw [hhom_eq i]
      _ = twistFwdMap E K i.1 (chosenT i) (chosenT_spec i) ≫ (𝒰_E.f i ≫ inv) :=
            Category.assoc _ _ _
      _ = twistFwdMap E K i.1 (chosenT i) (chosenT_spec i) ≫
            (twistBwdMap E K i.1 (chosenT i) (chosenT_spec i) ≫ 𝒰_EK.f i) := by
            rw [hinv_eq i]
      _ = (twistFwdMap E K i.1 (chosenT i) (chosenT_spec i) ≫
            twistBwdMap E K i.1 (chosenT i) (chosenT_spec i)) ≫ 𝒰_EK.f i :=
            (Category.assoc _ _ _).symm
      _ = 𝒰_EK.f i ≫ 𝟙 _ := by rw [twistFwd_bwd, Category.id_comp, Category.comp_id]
  have hinv_hom : inv ≫ hom = 𝟙 _ := by
    apply 𝒰_E.hom_ext
    intro i
    calc 𝒰_E.f i ≫ inv ≫ hom
        = (𝒰_E.f i ≫ inv) ≫ hom := (Category.assoc _ _ _).symm
      _ = (twistBwdMap E K i.1 (chosenT i) (chosenT_spec i) ≫ 𝒰_EK.f i) ≫ hom := by
            rw [hinv_eq i]
      _ = twistBwdMap E K i.1 (chosenT i) (chosenT_spec i) ≫ (𝒰_EK.f i ≫ hom) :=
            Category.assoc _ _ _
      _ = twistBwdMap E K i.1 (chosenT i) (chosenT_spec i) ≫
            (twistFwdMap E K i.1 (chosenT i) (chosenT_spec i) ≫ 𝒰_E.f i) := by
            rw [hhom_eq i]
      _ = (twistBwdMap E K i.1 (chosenT i) (chosenT_spec i) ≫
            twistFwdMap E K i.1 (chosenT i) (chosenT_spec i)) ≫ 𝒰_E.f i :=
            (Category.assoc _ _ _).symm
      _ = 𝒰_E.f i ≫ 𝟙 _ := by rw [twistBwd_fwd, Category.id_comp, Category.comp_id]
  have hπ : hom ≫ E.projectiveBundleπ = (E ⊗ K.obj).projectiveBundleπ := by
    apply 𝒰_EK.hom_ext
    intro i
    rw [← Category.assoc, hhom_eq i, Category.assoc]
    have h₁ : colimit.ι D_E.functor i.1 ≫ E.projectiveBundleπ =
        D_E.natTrans.app i.1 ≫ X.directedAffineCover.f i.1 := D_E.ι_toBase i.1
    have h₂ : colimit.ι D_EK.functor i.1 ≫ (E ⊗ K.obj).projectiveBundleπ =
        D_EK.natTrans.app i.1 ≫ X.directedAffineCover.f i.1 := D_EK.ι_toBase i.1
    have hm : twistFwdMap E K i.1 (chosenT i) (chosenT_spec i) ≫ D_E.natTrans.app i.1 =
        D_EK.natTrans.app i.1 := by
      have h := affineProjectiveBundle.map_π (RingHom.id Γ(X, i.1.1))
        (tmulRightEquiv E K (chosenT i) (chosenT_spec i)).toLinearMap
        (tmulRightEquiv_span_fwd E K (chosenT i) (chosenT_spec i))
      have hid : Spec.map (CommRingCat.ofHom (RingHom.id Γ(X, i.1.1))) =
          𝟙 (Spec Γ(X, i.1.1)) := Spec.map_id Γ(X, i.1.1)
      have h' : twistFwdMap E K i.1 (chosenT i) (chosenT_spec i) ≫
          affineProjectiveBundle.π Γ(X, i.1.1) Γ(E, i.1.1) =
          affineProjectiveBundle.π Γ(X, i.1.1) Γ(E ⊗ K.obj, i.1.1) :=
        h.trans ((congrArg (affineProjectiveBundle.π Γ(X, i.1.1) Γ(E ⊗ K.obj, i.1.1) ≫ ·) hid).trans
          (Category.comp_id _))
      exact ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ (affineOpens_isAffineOpen i.1).isoSpec.inv) h'))
    exact (congrArg (twistFwdMap E K i.1 (chosenT i) (chosenT_spec i) ≫ ·) h₁).trans
      (((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ X.directedAffineCover.f i.1) hm)).trans h₂.symm)
  have hchart : ∀ (U : X.affineOpens) (t : Γ(K.obj, U.1)) (ht : U.1 ≤ K.obj.nonvanishingLocus t),
      colimit.ι D_EK.functor U ≫ hom = twistFwdMap E K U t ht ≫ colimit.ι D_E.functor U := by
    intro U t ht
    let i : Good := ⟨U, ⟨t, ht⟩⟩
    exact (hhom_eq i).trans (by
      change twistFwdMap E K U (chosenT i) (chosenT_spec i) ≫ colimit.ι D_E.functor U = _
      rw [twistFwd_indep E K U (chosenT i) t (chosenT_spec i) ht])
  exact ⟨⟨hom, inv, hhom_inv, hinv_hom⟩, hπ, hchart⟩

/-- For a scheme `X`, a quasi-coherent `𝒪_X`-module `E`, and an invertible sheaf `K` on `X`,
the canonical isomorphism `P_X(E ⊗ K) ≅ P_X(E)` over `X`. On any affine open `U` where `K` has
a nowhere-vanishing section `t`, it restricts to the map induced by `tmulRight E t`. -/
noncomputable def schemeProjectiveBundleTwistIso
    (X : Scheme.{u}) (E : X.Modules) [E.IsQuasicoherent] (K : InvertibleSheaf X) :
    (E ⊗ K.obj).projectiveBundle ≅ E.projectiveBundle :=
  (exists_twist_bundle_iso_with_spec E K).choose

/-- `schemeProjectiveBundleTwistIso` commutes with the projections to `X`. -/
theorem schemeProjectiveBundleTwistIso_hom_π
    (X : Scheme.{u}) (E : X.Modules) [E.IsQuasicoherent] (K : InvertibleSheaf X) :
    (schemeProjectiveBundleTwistIso X E K).hom ≫ E.projectiveBundleπ =
      (E ⊗ K.obj).projectiveBundleπ :=
  (exists_twist_bundle_iso_with_spec E K).choose_spec.1

/-- On any affine open `U` carrying a nowhere-vanishing section `t` of `K`,
`schemeProjectiveBundleTwistIso` restricts to the affine projective-bundle map induced by
`tmulRight E t`. -/
theorem schemeProjectiveBundleTwistIso_chart
    (X : Scheme.{u}) (E : X.Modules) [E.IsQuasicoherent] (K : InvertibleSheaf X)
    (U : X.affineOpens) (t : Γ(K.obj, U.1)) (ht : U.1 ≤ K.obj.nonvanishingLocus t)
    (hspan : Submodule.span Γ(X, U.1) (Set.range (Scheme.Modules.tmulRight E t)) = ⊤) :
    colimit.ι (projectiveBundleGluingData (E ⊗ K.obj)).functor U ≫
        (schemeProjectiveBundleTwistIso X E K).hom =
      affineProjectiveBundle.mapHom (𝟙 Γ(X, U.1)) (Scheme.Modules.tmulRight E t) hspan ≫
        colimit.ι (projectiveBundleGluingData E).functor U :=
  (exists_twist_bundle_iso_with_spec E K).choose_spec.2 U t ht

end HodgeAtoms.Stack
