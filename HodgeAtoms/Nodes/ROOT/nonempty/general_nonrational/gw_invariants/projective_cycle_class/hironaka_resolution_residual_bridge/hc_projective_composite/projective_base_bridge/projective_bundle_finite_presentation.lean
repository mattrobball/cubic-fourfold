module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.projective_composition.composition_projective.projective_bundle_comp_projective.relative_serre_generation_on_projective_morphism
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
public import Hironaka.Scheme.ProjectiveBundle.Defs
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.functorial_line_bundle_analytification.projective_to_grothendieck_projective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.proper_coherent_cohomology_finite.proper_curve_h_projective.separated_curve_h_quasi_projective.curve_has_affine_section_basis.one_dimensional.noetherian_basis.reduced_dimension_one_affine_section_basis.stacks_ampleness_step.ample_has_affine_section_basis
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranking_weight_compatibility.leaf2.epi_projective_map_closed_immersion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid.projective_line_example.projective_line_bundle_comparison.canonical_comparison
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Ample
import TauCeti.AlgebraicGeometry.Modules.PseudoCoherent.Noetherian
public import Mathlib.Basic.Complex.Basic
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.Algebra.Category.Grp.Adjunctions
import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.Algebra.Category.ModuleCat.Presheaf.EpiMono
import Mathlib.AlgebraicGeometry.Artinian
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicTopology.SimplicialSet.Finite
import Mathlib.CategoryTheory.Center.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Preorder.HasIterationOfShape
import Mathlib.CategoryTheory.Triangulated.HomologicalFunctor
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.Order.SuccPred.Fin
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.QuasiSeparated
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Basic
import TauCeti.RingTheory.Ideal.AssociatedGraded

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Limits Opposite

namespace HodgeAtoms

private theorem affine_smul_id
    {R : Type 0} [CommRing R] {M : Type 0} [AddCommGroup M] [Module R M]
    (u : Rˣ)
    (hspan : Submodule.span R
      (Set.range ((u : R) • (LinearMap.id : M →ₗ[R] M))) = ⊤) :
    affineProjectiveBundle.map (RingHom.id R)
      ((u : R) • (LinearMap.id : M →ₗ[R] M)) hspan =
        𝟙 (affineProjectiveBundle R M) := by
  let 𝒜 := SymmetricAlgebra.grading R M
  let f : Rˣ → (M →ₗ[R] M) := fun v ↦ (v : R) • LinearMap.id
  let F : Rˣ → (𝒜 →+*ᵍ 𝒜) := fun v ↦
    SymmetricAlgebra.hironakaGradedMap (RingHom.id R) (f v)
  have hF_deg : ∀ (v : Rˣ) {n : ℕ} {x : SymmetricAlgebra R M},
      x ∈ 𝒜 n → F v x = (v : R) ^ n • x := by
    intro v n x hx
    induction hx using Submodule.pow_induction_on_left' with
    | algebraMap r =>
      change F v (algebraMap R _ r) = (v : R) ^ 0 • algebraMap R _ r
      rw [pow_zero, one_smul]
      let := SymmetricAlgebra.algebraOfRingHom (N := M) (RingHom.id R)
      exact AlgHom.commutes (SymmetricAlgebra.lift (SymmetricAlgebra.ιₛₗ (RingHom.id R) (f v))) r
    | add x y i hx hy ihx ihy =>
      rw [map_add, ihx, ihy, smul_add]
    | mem_mul m hm i x hx ih =>
      obtain ⟨m, rfl⟩ := hm
      rw [map_mul, ih]
      have hι : F v (SymmetricAlgebra.ι R M m) = SymmetricAlgebra.ι R M (f v m) := by
        let := SymmetricAlgebra.algebraOfRingHom (N := M) (RingHom.id R)
        exact SymmetricAlgebra.lift_ι_apply (SymmetricAlgebra.ιₛₗ (RingHom.id R) (f v)) m
      rw [hι]
      change SymmetricAlgebra.ι R M ((v : R) • m) * ((v : R) ^ i • x) =
        (v : R) ^ (i + 1) • (SymmetricAlgebra.ι R M m * x)
      rw [LinearMap.map_smul, smul_mul_assoc, mul_smul_comm, smul_smul, pow_succ']
  have hF_inv : ∀ x : SymmetricAlgebra R M, F u⁻¹ (F u x) = x := by
    have hcomp : (F u⁻¹).comp (F u) = GradedRingHom.id 𝒜 := by
      have h1 := (SymmetricAlgebra.gradedMap_eq_comp (RingHom.id R) (RingHom.id R)
        (f u) (f u⁻¹) LinearMap.id (fun m ↦ by
          change m = (↑u⁻¹ : R) • ((u : R) • m)
          rw [smul_smul, Units.inv_mul, one_smul])).symm
      exact h1.trans (SymmetricAlgebra.gradedMap_eq_id LinearMap.id (fun _ ↦ rfl))
    intro x
    exact congrArg (fun (g : 𝒜 →+*ᵍ 𝒜) ↦ g x) hcomp
  let hF := SymmetricAlgebra.irrelevant_le_map_gradedMap (RingHom.id R) (f u) hspan
  have hcomap : ∀ p : ProjectiveSpectrum 𝒜, ProjectiveSpectrum.comap (F u) hF p = p := by
    intro p
    have hmem : ∀ (v : Rˣ) (x : SymmetricAlgebra R M),
        x ∈ p.asHomogeneousIdeal.toIdeal → F v x ∈ p.asHomogeneousIdeal.toIdeal := by
      intro v x hx
      classical
      rw [← DirectSum.sum_support_decompose 𝒜 x, map_sum]
      refine Ideal.sum_mem _ fun d _ ↦ ?_
      rw [hF_deg v (Subtype.coe_prop _), Algebra.smul_def]
      exact Ideal.mul_mem_left _ _ (p.asHomogeneousIdeal.isHomogeneous d hx)
    apply ProjectiveSpectrum.ext
    apply HomogeneousIdeal.ext
    apply Ideal.ext
    intro x
    refine ⟨fun hFx ↦ ?_, fun hx ↦ hmem u x hx⟩
    have h' := hmem u⁻¹ (F u x) hFx
    rwa [hF_inv x] at h'
  have hbase : (Proj.map (F u) hF).base =
      (𝟙 (Proj 𝒜) : Scheme.Hom (Proj 𝒜) (Proj 𝒜)).base := by
    ext p
    exact hcomap p
  have hloc : ∀ (p q : ProjectiveSpectrum 𝒜) (hpq : p = q)
      (hcom : p.asHomogeneousIdeal.toSubmodule =
        Ideal.comap (F u) q.asHomogeneousIdeal.toSubmodule)
      (z : HomogeneousLocalization.AtPrime 𝒜 p.asHomogeneousIdeal.toSubmodule),
      HomogeneousLocalization.localRingHom (F u) p.asHomogeneousIdeal.toSubmodule
        q.asHomogeneousIdeal.toSubmodule hcom z = hpq ▸ z := by
    rintro p _ rfl hcom z
    obtain ⟨c, rfl⟩ := z.mk_surjective
    ext
    change Localization.mk (F u (c.num : SymmetricAlgebra R M))
        ⟨F u (c.den : SymmetricAlgebra R M), _⟩ =
      Localization.mk (c.num : SymmetricAlgebra R M)
        ⟨(c.den : SymmetricAlgebra R M), c.den_mem⟩
    rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    refine ⟨1, ?_⟩
    simp only [OneMemClass.coe_one, one_mul]
    rw [hF_deg u c.num.2, hF_deg u c.den.2, smul_mul_assoc, mul_smul_comm]
  change Proj.map (F u) hF = 𝟙 (Proj 𝒜)
  refine Scheme.Hom.ext hbase fun U ↦ ?_
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro s
  apply Subtype.ext
  funext y
  have hyU : ProjectiveSpectrum.comap (F u) hF y.1 ∈
      (U : TopologicalSpace.Opens (ProjectiveSpectrum.top 𝒜)) := by
    rw [hcomap y.1]
    exact y.2
  have hloc_sec : ∀ (p q : ProjectiveSpectrum 𝒜) (hpq : p = q)
      (hp : p ∈ (U : TopologicalSpace.Opens (ProjectiveSpectrum.top 𝒜)))
      (hq : q ∈ (U : TopologicalSpace.Opens (ProjectiveSpectrum.top 𝒜)))
      (hcom : p.asHomogeneousIdeal.toSubmodule =
        Ideal.comap (F u) q.asHomogeneousIdeal.toSubmodule),
      HomogeneousLocalization.localRingHom (F u) p.asHomogeneousIdeal.toSubmodule
        q.asHomogeneousIdeal.toSubmodule hcom (s.1 ⟨p, hp⟩) = s.1 ⟨q, hq⟩ := by
    rintro p _ rfl hp hq hcom
    exact hloc p p rfl hcom (s.1 ⟨p, hp⟩)
  exact hloc_sec (ProjectiveSpectrum.comap (F u) hF y.1) y.1 (hcomap y.1) hyU y.2 rfl

private theorem projective_bundle_twist_iso
    (X : Scheme) (E : X.Modules) [E.IsQuasicoherent]
    (K : TauCeti.AlgebraicGeometry.InvertibleSheaf X) :
    ∃ e : (E ⊗ K.obj).projectiveBundle ≅ E.projectiveBundle,
      e.hom ≫ E.projectiveBundleπ = (E ⊗ K.obj).projectiveBundleπ := by
  have hbij : ∀ (U : X.affineOpens) (t : Γ(K.obj, U.1))
      (ht : U.1 ≤ K.obj.nonvanishingLocus t),
      Function.Bijective (Scheme.Modules.tmulRight E t) := by
    intro U t ht
    refine Scheme.Modules.bijective_tmulRight E t fun W i ↦ ?_
    have h := (Scheme.Modules.le_nonvanishingLocus_iff t (𝟙 U.1)).mp ht W i
    simpa using h
  let linEquiv : ∀ (U : X.affineOpens) (t : Γ(K.obj, U.1))
      (_ : U.1 ≤ K.obj.nonvanishingLocus t),
      Γ(E, U.1) ≃ₗ[Γ(X, U.1)] Γ(E ⊗ K.obj, U.1) :=
    fun U t ht ↦ LinearEquiv.ofBijective (Scheme.Modules.tmulRight E t) (hbij U t ht)
  have hspan_fwd : ∀ (U : X.affineOpens) (t : Γ(K.obj, U.1))
      (ht : U.1 ≤ K.obj.nonvanishingLocus t),
      Submodule.span Γ(X, U.1) (Set.range (linEquiv U t ht).toLinearMap) = ⊤ := by
    intro U t ht
    rw [Submodule.eq_top_iff']
    intro y
    obtain ⟨x, rfl⟩ := (linEquiv U t ht).surjective y
    exact Submodule.subset_span ⟨x, rfl⟩
  have hspan_bwd : ∀ (U : X.affineOpens) (t : Γ(K.obj, U.1))
      (ht : U.1 ≤ K.obj.nonvanishingLocus t),
      Submodule.span Γ(X, U.1) (Set.range (linEquiv U t ht).symm.toLinearMap) = ⊤ := by
    intro U t ht
    rw [Submodule.eq_top_iff']
    intro y
    obtain ⟨x, rfl⟩ := (linEquiv U t ht).symm.surjective y
    exact Submodule.subset_span ⟨x, rfl⟩
  let fwdMap : ∀ (U : X.affineOpens) (t : Γ(K.obj, U.1))
      (_ : U.1 ≤ K.obj.nonvanishingLocus t),
      (projectiveBundleFunctor (E ⊗ K.obj)).obj U ⟶ (projectiveBundleFunctor E).obj U :=
    fun U t ht ↦
      affineProjectiveBundle.mapHom (𝟙 Γ(X, U.1)) (linEquiv U t ht).toLinearMap
        (hspan_fwd U t ht)
  let bwdMap : ∀ (U : X.affineOpens) (t : Γ(K.obj, U.1))
      (_ : U.1 ≤ K.obj.nonvanishingLocus t),
      (projectiveBundleFunctor E).obj U ⟶ (projectiveBundleFunctor (E ⊗ K.obj)).obj U :=
    fun U t ht ↦
      affineProjectiveBundle.mapHom (𝟙 Γ(X, U.1)) (linEquiv U t ht).symm.toLinearMap
        (hspan_bwd U t ht)
  have fwd_bwd : ∀ (U : X.affineOpens) (t : Γ(K.obj, U.1))
      (ht : U.1 ≤ K.obj.nonvanishingLocus t),
      fwdMap U t ht ≫ bwdMap U t ht = 𝟙 _ := by
    intro U t ht
    have hcomp := (affineProjectiveBundle.mapHom_eq_comp (Category.comp_id (𝟙 Γ(X, U.1))).symm
      (linEquiv U t ht).symm.toLinearMap (linEquiv U t ht).toLinearMap LinearMap.id
      (fun y ↦ ((linEquiv U t ht).apply_symm_apply y).symm)
      (hspan_bwd U t ht) (hspan_fwd U t ht)
      (by rw [Submodule.eq_top_iff']; intro y; exact Submodule.subset_span ⟨y, rfl⟩)).symm
    exact hcomp.trans (affineProjectiveBundle.mapHom_eq_id rfl LinearMap.id (fun _ ↦ rfl) _)
  have bwd_fwd : ∀ (U : X.affineOpens) (t : Γ(K.obj, U.1))
      (ht : U.1 ≤ K.obj.nonvanishingLocus t),
      bwdMap U t ht ≫ fwdMap U t ht = 𝟙 _ := by
    intro U t ht
    have hcomp := (affineProjectiveBundle.mapHom_eq_comp (Category.comp_id (𝟙 Γ(X, U.1))).symm
      (linEquiv U t ht).toLinearMap (linEquiv U t ht).symm.toLinearMap LinearMap.id
      (fun x ↦ ((linEquiv U t ht).symm_apply_apply x).symm)
      (hspan_fwd U t ht) (hspan_bwd U t ht)
      (by rw [Submodule.eq_top_iff']; intro y; exact Submodule.subset_span ⟨y, rfl⟩)).symm
    exact hcomp.trans (affineProjectiveBundle.mapHom_eq_id rfl LinearMap.id (fun _ ↦ rfl) _)
  have fwd_indep : ∀ (U : X.affineOpens) (t₁ t₂ : Γ(K.obj, U.1))
      (ht₁ : U.1 ≤ K.obj.nonvanishingLocus t₁) (ht₂ : U.1 ≤ K.obj.nonvanishingLocus t₂),
      fwdMap U t₁ ht₁ = fwdMap U t₂ ht₂ := by
    intro U t₁ t₂ ht₁ ht₂
    obtain ⟨r, hr⟩ := Scheme.Modules.surjective_smul_of_le_nonvanishingLocus ht₂ t₁
    obtain ⟨r', hr'⟩ := Scheme.Modules.surjective_smul_of_le_nonvanishingLocus ht₁ t₂
    dsimp only at hr hr'
    have hmul : r' * r = 1 :=
      Scheme.Modules.injective_smul_of_le_nonvanishingLocus ht₂ (by
        change (r' * r) • t₂ = (1 : Γ(X, U.1)) • t₂
        rw [mul_smul, hr, hr', one_smul])
    let u : Γ(X, U.1)ˣ := ⟨r, r', by rw [mul_comm, hmul], hmul⟩
    have hspan_u : Submodule.span Γ(X, U.1)
        (Set.range ((u : Γ(X, U.1)) • (LinearMap.id : Γ(E ⊗ K.obj, U.1) →ₗ[Γ(X, U.1)]
          Γ(E ⊗ K.obj, U.1)))) = ⊤ := by
      rw [Submodule.eq_top_iff']
      intro y
      refine Submodule.subset_span ⟨(↑u⁻¹ : Γ(X, U.1)) • y, ?_⟩
      change (u : Γ(X, U.1)) • ((↑u⁻¹ : Γ(X, U.1)) • y) = y
      rw [smul_smul, Units.mul_inv, one_smul]
    have hcomp := affineProjectiveBundle.mapHom_eq_comp (Category.comp_id (𝟙 Γ(X, U.1))).symm
      (linEquiv U t₂ ht₂).toLinearMap
      ((u : Γ(X, U.1)) • (LinearMap.id : Γ(E ⊗ K.obj, U.1) →ₗ[Γ(X, U.1)] Γ(E ⊗ K.obj, U.1)))
      (linEquiv U t₁ ht₁).toLinearMap
      (fun x ↦ by
        change Scheme.Modules.tmulRight E t₁ x = (u : Γ(X, U.1)) • Scheme.Modules.tmulRight E t₂ x
        rw [← hr, Scheme.Modules.tmulRight_smul])
      (hspan_fwd U t₂ ht₂) hspan_u (hspan_fwd U t₁ ht₁)
    have hid : affineProjectiveBundle.mapHom (𝟙 Γ(X, U.1))
        ((u : Γ(X, U.1)) • (LinearMap.id : Γ(E ⊗ K.obj, U.1) →ₗ[Γ(X, U.1)]
          Γ(E ⊗ K.obj, U.1))) hspan_u = 𝟙 _ :=
      affine_smul_id u hspan_u
    change fwdMap U t₁ ht₁ = _ at hcomp
    rw [hcomp, hid, Category.id_comp]
  have bwd_indep : ∀ (U : X.affineOpens) (t₁ t₂ : Γ(K.obj, U.1))
      (ht₁ : U.1 ≤ K.obj.nonvanishingLocus t₁) (ht₂ : U.1 ≤ K.obj.nonvanishingLocus t₂),
      bwdMap U t₁ ht₁ = bwdMap U t₂ ht₂ := by
    intro U t₁ t₂ ht₁ ht₂
    calc bwdMap U t₁ ht₁
        = bwdMap U t₁ ht₁ ≫ (fwdMap U t₂ ht₂ ≫ bwdMap U t₂ ht₂) := by
            rw [fwd_bwd U t₂ ht₂, Category.comp_id]
      _ = (bwdMap U t₁ ht₁ ≫ fwdMap U t₁ ht₁) ≫ bwdMap U t₂ ht₂ := by
            rw [← fwd_indep U t₁ t₂ ht₁ ht₂, Category.assoc]
      _ = bwdMap U t₂ ht₂ := by rw [bwd_fwd U t₁ ht₁, Category.id_comp]
  have fwd_nat : ∀ {W U : X.affineOpens} (hWU : W ≤ U) (t : Γ(K.obj, U.1))
      (ht : U.1 ≤ K.obj.nonvanishingLocus t)
      (htW : W.1 ≤ K.obj.nonvanishingLocus
        (K.obj.presheaf.map (homOfLE (X := X.Opens) (show W.1 ≤ U.1 from hWU)).op t)),
      (projectiveBundleFunctor (E ⊗ K.obj)).map (homOfLE hWU) ≫ fwdMap U t ht =
        fwdMap W (K.obj.presheaf.map (homOfLE (X := X.Opens) (show W.1 ≤ U.1 from hWU)).op t) htW ≫
          (projectiveBundleFunctor E).map (homOfLE hWU) := by
    intro W U hWU t ht htW
    have hWU' : W.1 ≤ U.1 := hWU
    let φ : Γ(X, U.1) ⟶ Γ(X, W.1) := X.presheaf.map (homOfLE (X := X.Opens) hWU').op
    let tW := K.obj.presheaf.map (homOfLE (X := X.Opens) hWU').op t
    let k : Γ(E, U.1) →ₛₗ[φ.hom] Γ(E ⊗ K.obj, W.1) :=
      (linEquiv W tW htW).toLinearMap.comp (E.restrictionMap hWU')
    have hspan_k : Submodule.span Γ(X, W.1) (Set.range k) = ⊤ := by
      have hres : Submodule.span Γ(X, W.1) (Set.range (E.restrictionMap hWU')) = ⊤ :=
        Scheme.Modules.span_range_restrictionMap_eq_top E (affineOpens_isAffineOpen W)
          (affineOpens_isAffineOpen U) hWU'
      rw [show Set.range k = (linEquiv W tW htW).toLinearMap '' Set.range (E.restrictionMap hWU') by
        ext y; simp [k, Set.mem_image, Set.mem_range]]
      rw [← Submodule.map_span, hres, Submodule.map_top, LinearMap.range_eq_top.mpr
        (linEquiv W tW htW).surjective]
    have h1 := (affineProjectiveBundle.mapHom_eq_comp (Category.id_comp φ).symm
      (linEquiv U t ht).toLinearMap ((E ⊗ K.obj).restrictionMap hWU') k
      (fun x ↦ by
        change Scheme.Modules.tmulRight E tW (E.presheaf.map (homOfLE (X := X.Opens) hWU').op x) =
          (E ⊗ K.obj).presheaf.map (homOfLE (X := X.Opens) hWU').op (Scheme.Modules.tmulRight E t x)
        exact (Scheme.Modules.map_tmulRight E (homOfLE (X := X.Opens) hWU') t x).symm)
      (hspan_fwd U t ht)
      (Scheme.Modules.span_range_restrictionMap_eq_top (E ⊗ K.obj)
        (affineOpens_isAffineOpen W) (affineOpens_isAffineOpen U) hWU')
      hspan_k).symm
    have h2 := affineProjectiveBundle.mapHom_eq_comp (Category.comp_id φ).symm
      (E.restrictionMap hWU') (linEquiv W tW htW).toLinearMap k
      (fun _ ↦ rfl)
      (Scheme.Modules.span_range_restrictionMap_eq_top E
        (affineOpens_isAffineOpen W) (affineOpens_isAffineOpen U) hWU')
      (hspan_fwd W tW htW) hspan_k
    exact h1.trans h2
  have bwd_nat : ∀ {W U : X.affineOpens} (hWU : W ≤ U) (t : Γ(K.obj, U.1))
      (ht : U.1 ≤ K.obj.nonvanishingLocus t)
      (htW : W.1 ≤ K.obj.nonvanishingLocus
        (K.obj.presheaf.map (homOfLE (X := X.Opens) (show W.1 ≤ U.1 from hWU)).op t)),
      (projectiveBundleFunctor E).map (homOfLE hWU) ≫ bwdMap U t ht =
        bwdMap W (K.obj.presheaf.map (homOfLE (X := X.Opens) (show W.1 ≤ U.1 from hWU)).op t) htW ≫
          (projectiveBundleFunctor (E ⊗ K.obj)).map (homOfLE hWU) := by
    intro W U hWU t ht htW
    have hWU' : W.1 ≤ U.1 := hWU
    let tW := K.obj.presheaf.map (homOfLE (X := X.Opens) hWU').op t
    calc (projectiveBundleFunctor E).map (homOfLE hWU) ≫ bwdMap U t ht
        = (bwdMap W tW htW ≫ fwdMap W tW htW) ≫
            (projectiveBundleFunctor E).map (homOfLE hWU) ≫ bwdMap U t ht := by
            rw [bwd_fwd W tW htW, Category.id_comp]
      _ = bwdMap W tW htW ≫
            (fwdMap W tW htW ≫ (projectiveBundleFunctor E).map (homOfLE hWU)) ≫
            bwdMap U t ht := by simp only [Category.assoc]
      _ = bwdMap W tW htW ≫
            ((projectiveBundleFunctor (E ⊗ K.obj)).map (homOfLE hWU) ≫ fwdMap U t ht) ≫
            bwdMap U t ht := by rw [← fwd_nat hWU t ht htW]
      _ = bwdMap W tW htW ≫
            (projectiveBundleFunctor (E ⊗ K.obj)).map (homOfLE hWU) := by
            rw [Category.assoc, fwd_bwd U t ht, Category.comp_id]
  let Good : Type 0 :=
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
  let 𝒰_EK : Scheme.OpenCover.{0} (E ⊗ K.obj).projectiveBundle :=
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
  let 𝒰_E : Scheme.OpenCover.{0} E.projectiveBundle :=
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
    fun i ↦ fwdMap i.1 (chosenT i) (chosenT_spec i) ≫ 𝒰_E.f i
  let invChart : ∀ i : Good, 𝒰_E.X i ⟶ (E ⊗ K.obj).projectiveBundle :=
    fun i ↦ bwdMap i.1 (chosenT i) (chosenT_spec i) ≫ 𝒰_EK.f i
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
          (fwdMap i.1 (chosenT i) (chosenT_spec i) ≫ colimit.ι D_E.functor i.1) =
        (projectiveBundleFunctor (E ⊗ K.obj)).map (homOfLE (X := X.affineOpens) hW₂') ≫
          (fwdMap j.1 (chosenT j) (chosenT_spec j) ≫ colimit.ι D_E.functor j.1)
      calc (projectiveBundleFunctor (E ⊗ K.obj)).map (homOfLE (X := X.affineOpens) hW₁') ≫
            (fwdMap i.1 (chosenT i) (chosenT_spec i) ≫ colimit.ι D_E.functor i.1)
          = ((projectiveBundleFunctor (E ⊗ K.obj)).map (homOfLE (X := X.affineOpens) hW₁') ≫
              fwdMap i.1 (chosenT i) (chosenT_spec i)) ≫
              colimit.ι D_E.functor i.1 := (Category.assoc _ _ _).symm
        _ = fwdMap W₀ t₁ ht₁ ≫
              (projectiveBundleFunctor E).map (homOfLE (X := X.affineOpens) hW₁') ≫
              colimit.ι D_E.functor i.1 := by
              dsimp only [t₁]
              rw [fwd_nat hW₁' (chosenT i) (chosenT_spec i) ht₁]
              exact Category.assoc _ _ _
        _ = fwdMap W₀ t₁ ht₁ ≫ colimit.ι D_E.functor W₀ := by
              erw [colimit.w D_E.functor (homOfLE (X := X.affineOpens) hW₁')]
        _ = fwdMap W₀ t₂ ht₂ ≫ colimit.ι D_E.functor W₀ := by
              rw [fwd_indep W₀ t₁ t₂ ht₁ ht₂]
        _ = fwdMap W₀ t₂ ht₂ ≫
              (projectiveBundleFunctor E).map (homOfLE (X := X.affineOpens) hW₂') ≫
              colimit.ι D_E.functor j.1 := by
              erw [colimit.w D_E.functor (homOfLE (X := X.affineOpens) hW₂')]
        _ = ((projectiveBundleFunctor (E ⊗ K.obj)).map (homOfLE (X := X.affineOpens) hW₂') ≫
              fwdMap j.1 (chosenT j) (chosenT_spec j)) ≫
              colimit.ι D_E.functor j.1 := by
              erw [← Category.assoc]
              dsimp only [t₂]
              rw [← fwd_nat hW₂' (chosenT j) (chosenT_spec j) ht₂]
        _ = (projectiveBundleFunctor (E ⊗ K.obj)).map (homOfLE (X := X.affineOpens) hW₂') ≫
              (fwdMap j.1 (chosenT j) (chosenT_spec j) ≫ colimit.ι D_E.functor j.1) :=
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
      change (projectiveBundleFunctor E).map (homOfLE (X := X.affineOpens) hW₁') ≫
          (bwdMap i.1 (chosenT i) (chosenT_spec i) ≫ colimit.ι D_EK.functor i.1) =
        (projectiveBundleFunctor E).map (homOfLE (X := X.affineOpens) hW₂') ≫
          (bwdMap j.1 (chosenT j) (chosenT_spec j) ≫ colimit.ι D_EK.functor j.1)
      calc (projectiveBundleFunctor E).map (homOfLE (X := X.affineOpens) hW₁') ≫
            (bwdMap i.1 (chosenT i) (chosenT_spec i) ≫ colimit.ι D_EK.functor i.1)
          = ((projectiveBundleFunctor E).map (homOfLE (X := X.affineOpens) hW₁') ≫
              bwdMap i.1 (chosenT i) (chosenT_spec i)) ≫
              colimit.ι D_EK.functor i.1 := (Category.assoc _ _ _).symm
        _ = bwdMap W₀ t₁ ht₁ ≫
              (projectiveBundleFunctor (E ⊗ K.obj)).map (homOfLE (X := X.affineOpens) hW₁') ≫
              colimit.ι D_EK.functor i.1 := by
              dsimp only [t₁]
              rw [bwd_nat hW₁' (chosenT i) (chosenT_spec i) ht₁]
              exact Category.assoc _ _ _
        _ = bwdMap W₀ t₁ ht₁ ≫ colimit.ι D_EK.functor W₀ := by
              erw [colimit.w D_EK.functor (homOfLE (X := X.affineOpens) hW₁')]
        _ = bwdMap W₀ t₂ ht₂ ≫ colimit.ι D_EK.functor W₀ := by
              rw [bwd_indep W₀ t₁ t₂ ht₁ ht₂]
        _ = bwdMap W₀ t₂ ht₂ ≫
              (projectiveBundleFunctor (E ⊗ K.obj)).map (homOfLE (X := X.affineOpens) hW₂') ≫
              colimit.ι D_EK.functor j.1 := by
              erw [colimit.w D_EK.functor (homOfLE (X := X.affineOpens) hW₂')]
        _ = ((projectiveBundleFunctor E).map (homOfLE (X := X.affineOpens) hW₂') ≫
              bwdMap j.1 (chosenT j) (chosenT_spec j)) ≫
              colimit.ι D_EK.functor j.1 := by
              erw [← Category.assoc]
              dsimp only [t₂]
              rw [← bwd_nat hW₂' (chosenT j) (chosenT_spec j) ht₂]
        _ = (projectiveBundleFunctor E).map (homOfLE (X := X.affineOpens) hW₂') ≫
              (bwdMap j.1 (chosenT j) (chosenT_spec j) ≫ colimit.ι D_EK.functor j.1) :=
              Category.assoc _ _ _)
  have hhom_chart : ∀ i : Good, 𝒰_EK.f i ≫ hom = homChart i := fun i ↦
    𝒰_EK.ι_glueMorphisms ..
  have hinv_chart : ∀ i : Good, 𝒰_E.f i ≫ inv = invChart i := fun i ↦
    𝒰_E.ι_glueMorphisms ..
  have hom_inv : hom ≫ inv = 𝟙 (E ⊗ K.obj).projectiveBundle := by
    apply 𝒰_EK.hom_ext
    intro i
    rw [Category.comp_id, ← Category.assoc, hhom_chart i]
    dsimp only [homChart]
    rw [Category.assoc, hinv_chart i]
    dsimp only [invChart]
    rw [← Category.assoc, fwd_bwd i.1 (chosenT i) (chosenT_spec i), Category.id_comp]
  have inv_hom : inv ≫ hom = 𝟙 E.projectiveBundle := by
    apply 𝒰_E.hom_ext
    intro i
    rw [Category.comp_id, ← Category.assoc, hinv_chart i]
    dsimp only [invChart]
    rw [Category.assoc, hhom_chart i]
    dsimp only [homChart]
    rw [← Category.assoc, bwd_fwd i.1 (chosenT i) (chosenT_spec i), Category.id_comp]
  refine ⟨⟨hom, inv, hom_inv, inv_hom⟩, ?_⟩
  apply 𝒰_EK.hom_ext
  intro i
  rw [← Category.assoc]
  change (𝒰_EK.f i ≫ hom) ≫ E.projectiveBundleπ = _
  rw [hhom_chart i]
  dsimp only [homChart]
  rw [Category.assoc]
  have hE : 𝒰_E.f i ≫ E.projectiveBundleπ =
      (projectiveBundleNatTrans E).app i.1 ≫ X.directedAffineCover.f i.1 :=
    D_E.ι_toBase i.1
  have hEK : 𝒰_EK.f i ≫ (E ⊗ K.obj).projectiveBundleπ =
      (projectiveBundleNatTrans (E ⊗ K.obj)).app i.1 ≫ X.directedAffineCover.f i.1 :=
    D_EK.ι_toBase i.1
  rw [hE, hEK]
  refine (Category.assoc _ _ _).symm.trans ?_
  congr 1
  change fwdMap i.1 (chosenT i) (chosenT_spec i) ≫
      (affineProjectiveBundle.π Γ(X, i.1) Γ(E, i.1) ≫
        (affineOpens_isAffineOpen i.1).isoSpec.inv) =
    affineProjectiveBundle.π Γ(X, i.1) Γ(E ⊗ K.obj, i.1) ≫
      (affineOpens_isAffineOpen i.1).isoSpec.inv
  refine (Category.assoc _ _ _).symm.trans ?_
  congr 1
  dsimp only [fwdMap]
  exact (affineProjectiveBundle.mapHom_π (𝟙 Γ(X, i.1.1))
      (linEquiv i.1 (chosenT i) (chosenT_spec i)).toLinearMap
      (hspan_fwd i.1 (chosenT i) (chosenT_spec i))).trans
    (by rw [Spec.map_id]; exact Category.comp_id _)

/-- A projective bundle of a finite type quasi-coherent module over a projective complex scheme
is projective in the finite-dimensional projective-space-presentation sense. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.hironaka_resolution_residual_bridge.hc_projective_composite.projective_base_bridge.projective_bundle_finite_presentation"]
theorem projective_bundle_finite_presentation
    (X : Scheme) (g : X ⟶ AlgebraicGeometry.Spec ↧ℂ)
    [IsProjective g]
    (E : X.Modules) [E.IsQuasicoherent] [E.IsFiniteType] :
    IsProjective E.projectiveBundleπ := by
  -- Helper: nonvanishing locus of a global section on an open trivializing subscheme.
  have nonvanishingLocus_restrict_eq_basicOpen :
      ∀ {Z : Scheme.{0}} (M : Z.Modules)
        [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible Z M]
        (φ : (𝟙_ Z.Modules) ⟶ M) (V : Z.Opens)
        (e : (𝟙_ V.toScheme.Modules) ≅ M.restrict V.ι)
        (r : Γ(V.toScheme, ⊤)),
        (Scheme.Modules.restrictUnitIso V.ι).inv ≫ (Scheme.Modules.restrictFunctor V.ι).map φ =
          Scheme.Modules.globalSectionsSmul (𝟙_ V.toScheme.Modules) r ≫ e.hom →
        ∀ (z : Z) (hz : z ∈ V),
          z ∈ M.nonvanishingLocus (AlgebraicGeometry.Scheme.Modules.unitHomEquivTop M φ) ↔
            (⟨z, hz⟩ : V.toScheme) ∈ V.toScheme.basicOpen r := by
    intro Z M _ φ V e r hφV z hz
    let unitZ : Z.Modules := 𝟙_ Z.Modules
    let unitV : V.toScheme.Modules := 𝟙_ V.toScheme.Modules
    let s : Γ(M, ⊤) := AlgebraicGeometry.Scheme.Modules.unitHomEquivTop M φ
    let φV : unitV ⟶ M.restrict V.ι :=
      (Scheme.Modules.restrictUnitIso V.ι).inv ≫ (Scheme.Modules.restrictFunctor V.ι).map φ
    let sV : Γ(M.restrict V.ι, ⊤) := AlgebraicGeometry.Scheme.Modules.unitHomEquivTop (M.restrict V.ι) φV
    have hφ_eq : φ = (AlgebraicGeometry.Scheme.Modules.unitHomEquivTop M).symm s := (Equiv.symm_apply_apply _ _).symm
    have hφV_eq : φV = (AlgebraicGeometry.Scheme.Modules.unitHomEquivTop (M.restrict V.ι)).symm sV :=
      (Equiv.symm_apply_apply _ _).symm
    -- For any open W' in V.toScheme, φV.app W' is bijective iff φ.app (V.ι ''ᵁ W') is bijective.
    have hbij : ∀ (W' : V.toScheme.Opens),
        Function.Bijective (fun c : Γ(V.toScheme, W') ↦
          c • (M.restrict V.ι).presheaf.map W'.leTop.op sV) ↔
        Function.Bijective (fun c : Γ(Z, V.ι ''ᵁ W') ↦
          c • M.presheaf.map (V.ι ''ᵁ W').leTop.op s) := by
      intro W'
      have h1 : (fun c : Γ(V.toScheme, W') ↦
          c • (M.restrict V.ι).presheaf.map W'.leTop.op sV) =
          (φV.val.app (op W')).hom := by
        ext c
        rw [hφV_eq]
        exact (Scheme.Modules.unitHomEquivTop_symm_val_app (M.restrict V.ι) sV W' c).symm
      have h2 : (fun c : Γ(Z, V.ι ''ᵁ W') ↦
          c • M.presheaf.map (V.ι ''ᵁ W').leTop.op s) =
          (φ.val.app (op (V.ι ''ᵁ W'))).hom := by
        ext c
        rw [hφ_eq]
        exact (Scheme.Modules.unitHomEquivTop_symm_val_app M s (V.ι ''ᵁ W') c).symm
      rw [h1, h2]
      have hcomm :
          Scheme.Modules.Hom.app φV W' ≫ (M.restrictAppIso V.ι W').hom =
            (Scheme.Modules.Hom.app (Scheme.Modules.restrictUnitIso V.ι).inv W' ≫
              (unitZ.restrictAppIso V.ι W').hom) ≫
            Scheme.Modules.Hom.app φ (V.ι ''ᵁ W') := by
        ext c
        rfl
      have : IsIso (M.restrictAppIso V.ι W').hom := inferInstance
      have hIso1 : IsIso (Scheme.Modules.Hom.app (Scheme.Modules.restrictUnitIso V.ι).inv W') := by
        refine ⟨Scheme.Modules.Hom.app (Scheme.Modules.restrictUnitIso V.ι).hom W', ?_, ?_⟩
        · ext c
          exact ConcreteCategory.congr_hom
            (congrArg (fun α ↦ Scheme.Modules.Hom.app α W')
              (Iso.inv_hom_id (Scheme.Modules.restrictUnitIso V.ι))) c
        · ext c
          exact ConcreteCategory.congr_hom
            (congrArg (fun α ↦ Scheme.Modules.Hom.app α W')
              (Iso.hom_inv_id (Scheme.Modules.restrictUnitIso V.ι))) c
      have : IsIso (Scheme.Modules.Hom.app (Scheme.Modules.restrictUnitIso V.ι).inv W' ≫
          (unitZ.restrictAppIso V.ι W').hom) := inferInstance
      have hbij_iff : Function.Bijective (Scheme.Modules.Hom.app φV W') ↔
          Function.Bijective (Scheme.Modules.Hom.app φ (V.ι ''ᵁ W')) := by
        rw [← ConcreteCategory.isIso_iff_bijective, ← ConcreteCategory.isIso_iff_bijective]
        constructor
        · intro h
          have : IsIso (Scheme.Modules.Hom.app φV W' ≫ (M.restrictAppIso V.ι W').hom) :=
            inferInstance
          rw [hcomm] at this
          exact IsIso.of_isIso_comp_left
            (Scheme.Modules.Hom.app (Scheme.Modules.restrictUnitIso V.ι).inv W' ≫
              (unitZ.restrictAppIso V.ι W').hom)
            (Scheme.Modules.Hom.app φ (V.ι ''ᵁ W'))
        · intro h
          have : IsIso ((Scheme.Modules.Hom.app (Scheme.Modules.restrictUnitIso V.ι).inv W' ≫
              (unitZ.restrictAppIso V.ι W').hom) ≫
            Scheme.Modules.Hom.app φ (V.ι ''ᵁ W')) := inferInstance
          rw [← hcomm] at this
          exact IsIso.of_isIso_comp_right (Scheme.Modules.Hom.app φV W')
            (M.restrictAppIso V.ι W').hom
      exact hbij_iff
    have : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible V.toScheme (M.restrict V.ι) :=
      (TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible V.toScheme).prop_of_iso e inferInstance
    have hlocV : (M.restrict V.ι).nonvanishingLocus sV = V.toScheme.basicOpen r := by
      let r' : Γ(unitV, ⊤) := r
      have hsV : sV = Scheme.Modules.Hom.app e.hom ⊤ r' := by
        change (AlgebraicGeometry.Scheme.Modules.unitHomEquivTop (M.restrict V.ι)) φV = Scheme.Modules.Hom.app e.hom ⊤ r'
        rw [show φV = Scheme.Modules.globalSectionsSmul unitV r ≫ e.hom from hφV]
        erw [Scheme.Modules.unitHomEquivTop_apply]
        change (e.hom.val.app (op ⊤))
          ((Scheme.Modules.globalSectionsSmul unitV r).val.app (op ⊤) (1 : Γ(V.toScheme, ⊤))) =
          (e.hom.val.app (op ⊤)) r'
        congr 1
        have happ := ConcreteCategory.congr_hom
          (Scheme.Modules.globalSectionsSmul_app unitV r ⊤)
          ((1 : Γ(V.toScheme, ⊤)) : Γ(unitV, ⊤))
        refine happ.trans ?_
        change (V.toScheme.presheaf.map (⊤ : V.toScheme.Opens).leTop.op r) • (1 : Γ(V.toScheme, ⊤)) = r
        rw [smul_eq_mul, mul_one]
        have htop : (⊤ : V.toScheme.Opens).leTop = 𝟙 ⊤ := Subsingleton.elim _ _
        rw [htop, op_id, CategoryTheory.Functor.map_id]
        rfl
      rw [hsV]
      exact (Scheme.Modules.nonvanishingLocus_hom_app e r').trans
        (Scheme.Modules.nonvanishingLocus_unit r)
    have hpre : (M.restrict V.ι).nonvanishingLocus sV = V.ι ⁻¹ᵁ M.nonvanishingLocus s := by
      apply le_antisymm
      · intro x hx
        have hle : V.ι ''ᵁ (M.restrict V.ι).nonvanishingLocus sV ≤ M.nonvanishingLocus s := by
          refine (Scheme.Modules.le_nonvanishingLocus_iff s (homOfLE le_top)).mpr fun W'' j ↦ ?_
          have hW''V : W'' ≤ V := j.le.trans (fun y ⟨x', _, hy⟩ ↦ hy ▸ x'.2)
          let W' : V.toScheme.Opens := V.ι ⁻¹ᵁ W''
          have hW'eq : V.ι ''ᵁ W' = W'' := by
            ext y
            constructor
            · rintro ⟨x', hx', rfl⟩; exact hx'
            · intro hy; exact ⟨⟨y, hW''V hy⟩, hy, rfl⟩
          have hW'le : W' ≤ (M.restrict V.ι).nonvanishingLocus sV := by
            intro x' hx'
            obtain ⟨x'', hx'', heq⟩ := j.le hx'
            have : x'' = x' := Subtype.ext heq
            exact this ▸ hx''
          have h1 := (Scheme.Modules.le_nonvanishingLocus_iff sV (homOfLE le_top)).mp le_rfl
            W' (homOfLE hW'le)
          have hsub1 : homOfLE hW'le ≫ homOfLE le_top = W'.leTop := Subsingleton.elim _ _
          rw [hsub1] at h1
          have h2 := (hbij W').mp h1
          have hsub2 : j ≫ homOfLE le_top = W''.leTop := Subsingleton.elim _ _
          rw [hsub2]
          generalize V.ι ''ᵁ W' = W₀ at h2 hW'eq
          subst hW'eq
          exact h2
        exact hle ⟨x, hx, rfl⟩
      · refine (Scheme.Modules.le_nonvanishingLocus_iff sV (homOfLE le_top)).mpr fun W' j ↦ ?_
        have hsub1 : j ≫ homOfLE le_top = W'.leTop := Subsingleton.elim _ _
        rw [hsub1, hbij W']
        have hW'le : V.ι ''ᵁ W' ≤ M.nonvanishingLocus s := by
          rintro y ⟨x', hx', rfl⟩
          exact j.le hx'
        have h1 := (Scheme.Modules.le_nonvanishingLocus_iff s (homOfLE le_top)).mp le_rfl
          (V.ι ''ᵁ W') (homOfLE hW'le)
        have hsub2 : homOfLE hW'le ≫ homOfLE le_top = (V.ι ''ᵁ W').leTop := Subsingleton.elim _ _
        rwa [hsub2] at h1
    rw [← hlocV, hpre]
    rfl
  -- Helper: pullback of an ample line bundle along an affine morphism is ample.
  have ample_pullback_of_isAffineHom :
      ∀ {A B : Scheme.{0}} (f : A ⟶ B) [IsAffineHom f]
        (M : TauCeti.AlgebraicGeometry.InvertibleSheaf B),
        (TauCeti.AlgebraicGeometry.LineBundleClass.mk M).IsAmple →
        (TauCeti.AlgebraicGeometry.LineBundleClass.mk
          ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback f).obj M)).IsAmple := by
    intro A B f _ M hM
    have hcompB : CompactSpace B := hM.compactSpace
    have hqc : QuasiCompact f := inferInstance
    have hcompA : CompactSpace A := by
      have htop : IsCompact (f.base ⁻¹' Set.univ) :=
        hqc.isCompact_preimage Set.univ isOpen_univ isCompact_univ
      simpa using (isCompact_univ_iff.mp htop)
    refine ⟨hcompA, fun x ↦ ?_⟩
    obtain ⟨n, hn, N, hN, s, hx, hs⟩ := hM.exists_isAffineOpen_nonvanishingLocus (f.base x)
    let N' := (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback f).obj N
    have hN' : TauCeti.AlgebraicGeometry.LineBundleClass.mk N' =
        (TauCeti.AlgebraicGeometry.LineBundleClass.mk
          ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback f).obj M)) ^ n := by
      rw [← TauCeti.AlgebraicGeometry.LineBundleClass.pullback_mk,
        ← TauCeti.AlgebraicGeometry.LineBundleClass.pullback_mk,
        ← TauCeti.AlgebraicGeometry.LineBundleClass.pullback_pow, hN]
    let unitB : B.Modules := 𝟙_ B.Modules
    let unitA : A.Modules := 𝟙_ A.Modules
    let φs : unitB ⟶ N.obj := (AlgebraicGeometry.Scheme.Modules.unitHomEquivTop N.obj).symm s
    let ψs : unitA ⟶ N'.obj :=
      (Scheme.Modules.pullbackObjUnitIso f).inv ≫ (Scheme.Modules.pullback f).map φs
    let s' : Γ(N'.obj, ⊤) := AlgebraicGeometry.Scheme.Modules.unitHomEquivTop N'.obj ψs
    have hlocus : N'.obj.nonvanishingLocus s' = f ⁻¹ᵁ (N.obj.nonvanishingLocus s) := by
      ext a
      obtain ⟨ι, V, hV, e⟩ :=
        TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible_iff_exists_isOpenCover.mp N.property
      obtain ⟨i, hi⟩ :=
        TopologicalSpace.Opens.mem_iSup.mp (hV.iSup_eq_top.ge (Set.mem_univ (f.base a)))
      let Vi : B.Opens := V i
      let unitVi : Vi.toScheme.Modules := 𝟙_ Vi.toScheme.Modules
      let unitWi : (f ⁻¹ᵁ Vi).toScheme.Modules := 𝟙_ (f ⁻¹ᵁ Vi).toScheme.Modules
      let ei : unitVi ≅ N.obj.restrict Vi.ι := (e i).some
      let f' : (f ⁻¹ᵁ Vi).toScheme ⟶ Vi.toScheme := f.resLE Vi (f ⁻¹ᵁ Vi) le_rfl
      -- Restrict φs to Vi and write it as multiplication by a global function r on Vi followed by ei.
      let φsV : unitVi ⟶ N.obj.restrict Vi.ι :=
        (Scheme.Modules.restrictUnitIso Vi.ι).inv ≫ (Scheme.Modules.restrictFunctor Vi.ι).map φs
      let u : unitVi ⟶ unitVi := φsV ≫ ei.inv
      let r : Γ(Vi.toScheme, ⊤) := AlgebraicGeometry.Scheme.Modules.unitHomEquivTop unitVi u
      have hu : u = Scheme.Modules.globalSectionsSmul unitVi r := by
        apply (AlgebraicGeometry.Scheme.Modules.unitHomEquivTop unitVi).injective
        erw [Scheme.Modules.unitHomEquivTop_apply]
        have hr_eq : (u.val.app (op ⊤) (1 : Γ(Vi.toScheme, ⊤)) : Γ(Vi.toScheme, ⊤)) = r :=
          (Scheme.Modules.unitHomEquivTop_apply unitVi u).symm
        have hsmul1 :
            ((Scheme.Modules.globalSectionsSmul unitVi r).val.app (op ⊤)
              (1 : Γ(Vi.toScheme, ⊤)) : Γ(Vi.toScheme, ⊤)) = r := by
          have happ := ConcreteCategory.congr_hom
            (Scheme.Modules.globalSectionsSmul_app unitVi r ⊤)
            ((1 : Γ(Vi.toScheme, ⊤)) : Γ(unitVi, ⊤))
          refine happ.trans ?_
          change (Vi.toScheme.presheaf.map (⊤ : Vi.toScheme.Opens).leTop.op r) •
            (1 : Γ(Vi.toScheme, ⊤)) = r
          rw [smul_eq_mul, mul_one]
          have htop : (⊤ : Vi.toScheme.Opens).leTop = 𝟙 ⊤ := Subsingleton.elim _ _
          rw [htop, op_id, CategoryTheory.Functor.map_id]
          rfl
        exact hr_eq.trans (hsmul1.symm.trans
          (Scheme.Modules.unitHomEquivTop_apply unitVi (Scheme.Modules.globalSectionsSmul unitVi r)).symm)
      have hφsV : φsV = Scheme.Modules.globalSectionsSmul unitVi r ≫ ei.hom := by
        rw [← hu, Category.assoc, Iso.inv_hom_id, Category.comp_id]
      -- Pull back along f' to compare with ψs restricted to f ⁻¹ᵁ Vi.
      let ei' : unitWi ≅ N'.obj.restrict (f ⁻¹ᵁ Vi).ι :=
        (Scheme.Modules.pullbackObjUnitIso f').symm ≪≫
          (Scheme.Modules.pullback f').mapIso ei ≪≫
          ((AlgebraicGeometry.Scheme.Modules.restrictPullbackIso f Vi (f ⁻¹ᵁ Vi) le_rfl).app N.obj).symm
      let θ : unitWi ≅ unitWi :=
        (Scheme.Modules.restrictUnitIso (f ⁻¹ᵁ Vi).ι).symm ≪≫
          (Scheme.Modules.restrictFunctor (f ⁻¹ᵁ Vi).ι).mapIso
            (Scheme.Modules.pullbackObjUnitIso f).symm ≪≫
          (AlgebraicGeometry.Scheme.Modules.restrictPullbackIso f Vi (f ⁻¹ᵁ Vi) le_rfl).app unitB ≪≫
          (Scheme.Modules.pullback f').mapIso (Scheme.Modules.restrictUnitIso Vi.ι) ≪≫
          Scheme.Modules.pullbackObjUnitIso f'
      have hψsW :
          (Scheme.Modules.restrictUnitIso (f ⁻¹ᵁ Vi).ι).inv ≫
            (Scheme.Modules.restrictFunctor (f ⁻¹ᵁ Vi).ι).map ψs =
          Scheme.Modules.globalSectionsSmul unitWi (f'.appTop r) ≫ (θ ≪≫ ei').hom := by
        have hnat :=
          (AlgebraicGeometry.Scheme.Modules.restrictPullbackIso f Vi (f ⁻¹ᵁ Vi) le_rfl).hom.naturality φs
        dsimp [Functor.comp_map] at hnat
        have hstep1 :
            (Scheme.Modules.restrictFunctor (f ⁻¹ᵁ Vi).ι).map ψs =
              (Scheme.Modules.restrictFunctor (f ⁻¹ᵁ Vi).ι).map
                (Scheme.Modules.pullbackObjUnitIso f).inv ≫
              (Scheme.Modules.restrictFunctor (f ⁻¹ᵁ Vi).ι).map
                ((Scheme.Modules.pullback f).map φs) :=
          (Scheme.Modules.restrictFunctor (f ⁻¹ᵁ Vi).ι).map_comp _ _
        have hstep2 :
            (Scheme.Modules.restrictFunctor (f ⁻¹ᵁ Vi).ι).map ((Scheme.Modules.pullback f).map φs) =
              (AlgebraicGeometry.Scheme.Modules.restrictPullbackIso f Vi (f ⁻¹ᵁ Vi) le_rfl).hom.app unitB ≫
              (Scheme.Modules.pullback f').map ((Scheme.Modules.restrictFunctor Vi.ι).map φs) ≫
              (AlgebraicGeometry.Scheme.Modules.restrictPullbackIso f Vi (f ⁻¹ᵁ Vi) le_rfl).inv.app N.obj := by
          have h1 :
              ((Scheme.Modules.restrictFunctor (f ⁻¹ᵁ Vi).ι).map ((Scheme.Modules.pullback f).map φs) ≫
                (AlgebraicGeometry.Scheme.Modules.restrictPullbackIso f Vi (f ⁻¹ᵁ Vi) le_rfl).hom.app N.obj) ≫
                (AlgebraicGeometry.Scheme.Modules.restrictPullbackIso f Vi (f ⁻¹ᵁ Vi) le_rfl).inv.app N.obj =
              ((AlgebraicGeometry.Scheme.Modules.restrictPullbackIso f Vi (f ⁻¹ᵁ Vi) le_rfl).hom.app unitB ≫
                (Scheme.Modules.pullback f').map ((Scheme.Modules.restrictFunctor Vi.ι).map φs)) ≫
                (AlgebraicGeometry.Scheme.Modules.restrictPullbackIso f Vi (f ⁻¹ᵁ Vi) le_rfl).inv.app N.obj :=
            congrArg (· ≫ _) hnat
          rw [Category.assoc, Iso.hom_inv_id_app] at h1
          simpa only [Functor.comp_obj, Category.comp_id, Category.assoc] using h1
        have hstep3 :
            (Scheme.Modules.pullback f').map ((Scheme.Modules.restrictFunctor Vi.ι).map φs) =
              (Scheme.Modules.pullback f').map (Scheme.Modules.restrictUnitIso Vi.ι).hom ≫
              (Scheme.Modules.pullback f').map φsV := by
          refine Eq.trans ?_ ((Scheme.Modules.pullback f').map_comp _ _)
          congr 1
          dsimp [φsV]
          erw [Iso.hom_inv_id_assoc]
        have hstep4 :
            (Scheme.Modules.pullback f').map φsV =
              (Scheme.Modules.pullback f').map (Scheme.Modules.globalSectionsSmul unitVi r) ≫
              (Scheme.Modules.pullback f').map ei.hom := by
          rw [hφsV]
          exact (Scheme.Modules.pullback f').map_comp _ _
        have hstep5 :
            (Scheme.Modules.pullback f').map (Scheme.Modules.globalSectionsSmul unitVi r) =
              (Scheme.Modules.pullbackObjUnitIso f').hom ≫
              Scheme.Modules.globalSectionsSmul unitWi (f'.appTop r) ≫
              (Scheme.Modules.pullbackObjUnitIso f').inv := by
          rw [Scheme.Modules.pullback_map_globalSectionsSmul]
          rw [← Scheme.Modules.globalSectionsSmul_naturality_assoc, Iso.hom_inv_id, Category.comp_id]
        have hcomb :
            (Scheme.Modules.restrictUnitIso (f ⁻¹ᵁ Vi).ι).inv ≫
                (Scheme.Modules.restrictFunctor (f ⁻¹ᵁ Vi).ι).map ψs =
              θ.hom ≫ Scheme.Modules.globalSectionsSmul unitWi (f'.appTop r) ≫ ei'.hom := by
          rw [hstep1, hstep2, hstep3, hstep4, hstep5]
          simp only [θ, ei', Iso.trans_hom, Iso.symm_hom, Iso.app_hom, Category.assoc]
          rfl
        rw [hcomb, ← Scheme.Modules.globalSectionsSmul_naturality_assoc θ.hom]
        rfl
      have hB : f.base a ∈ N.obj.nonvanishingLocus s ↔
          (⟨f.base a, hi⟩ : Vi.toScheme) ∈ Vi.toScheme.basicOpen r := by
        simpa [φs] using nonvanishingLocus_restrict_eq_basicOpen N.obj φs Vi ei r hφsV (f.base a) hi
      have hA : a ∈ N'.obj.nonvanishingLocus s' ↔
          (⟨a, hi⟩ : (f ⁻¹ᵁ Vi).toScheme) ∈ (f ⁻¹ᵁ Vi).toScheme.basicOpen (f'.appTop r) :=
        nonvanishingLocus_restrict_eq_basicOpen N'.obj ψs (f ⁻¹ᵁ Vi) (θ ≪≫ ei')
          (f'.appTop r) hψsW a hi
      have hpreB : f' ⁻¹ᵁ Vi.toScheme.basicOpen r = (f ⁻¹ᵁ Vi).toScheme.basicOpen (f'.appTop r) :=
        Scheme.Hom.preimage_basicOpen f' r
      have hf'a : f'.base ⟨a, hi⟩ = ⟨f.base a, hi⟩ := by
        apply Subtype.ext
        exact congrArg (fun k : (f ⁻¹ᵁ Vi).toScheme ⟶ B ↦ k.base ⟨a, hi⟩)
          (Scheme.Hom.resLE_comp_ι f le_rfl)
      change a ∈ N'.obj.nonvanishingLocus s' ↔ f.base a ∈ N.obj.nonvanishingLocus s
      rw [hA, ← hpreB]
      change f'.base ⟨a, hi⟩ ∈ Vi.toScheme.basicOpen r ↔ f.base a ∈ N.obj.nonvanishingLocus s
      rw [hf'a]
      exact hB.symm
    refine ⟨n, hn, N', hN', s', ?_, ?_⟩
    · rw [hlocus]; exact hx
    · rw [hlocus]; exact hs.preimage f
  have hL_exists : ∃ L : TauCeti.AlgebraicGeometry.InvertibleSheaf X,
      ∀ U : (AlgebraicGeometry.Spec ↧ℂ).Opens, AlgebraicGeometry.IsAffineOpen U →
        HodgeAtoms.HasAffineSectionBasis (g ⁻¹ᵁ U).toScheme
          ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback
            (Scheme.Opens.ι (g ⁻¹ᵁ U))).obj L) := by
    obtain ⟨P⟩ := (inferInstance : IsProjective g).nonempty_presentation
    let : IsClosedImmersion P.immersion := P.isClosedImmersion
    let := MvPolynomial.gradedAlgebra (R := ULift.{0} ℤ) (σ := Fin (P.ambientDimension + 1))
    let 𝒜 := MvPolynomial.homogeneousSubmodule (Fin (P.ambientDimension + 1)) (ULift.{0} ℤ)
    let Z : Scheme.{0} := Proj 𝒜
    let p₂ : ProjectiveSpace (Fin (P.ambientDimension + 1)) (Spec ↧ℂ) ⟶ Z :=
      pullback.snd (terminal.from (Spec ↧ℂ)) (terminal.from Z)
    have : IsAffine (⊤_ Scheme.{0}) :=
      AlgebraicGeometry.isAffine_of_isAffineHom
        (f := (specULiftZIsTerminal.uniqueUpToIso terminalIsTerminal).inv)
    have : IsAffineHom (terminal.from (Spec ↧ℂ)) := inferInstance
    have : IsAffineHom p₂ :=
      MorphismProperty.of_isPullback
        (IsPullback.of_hasPullback (terminal.from (Spec ↧ℂ)) (terminal.from Z))
        (inferInstance : IsAffineHom (terminal.from (Spec ↧ℂ)))
    let h : X ⟶ Z := P.immersion ≫ p₂
    have : IsAffineHom h := inferInstance
    have hcover : ⨆ j : Fin (P.ambientDimension + 1),
        Proj.basicOpen 𝒜 (MvPolynomial.X j) = ⊤ := by
      apply top_unique
      intro z _
      by_contra hz
      have hX : ∀ j : Fin (P.ambientDimension + 1),
          MvPolynomial.X j ∈ z.asHomogeneousIdeal := by
        intro j
        by_contra hj
        exact hz (TopologicalSpace.Opens.mem_iSup.mpr ⟨j, hj⟩)
      apply z.not_irrelevant_le
      change (HomogeneousIdeal.irrelevant 𝒜).toIdeal ≤ z.asHomogeneousIdeal.toIdeal
      rw [HomogeneousIdeal.toIdeal_irrelevant_le]
      intro d hd p hp
      rw [MvPolynomial.as_sum p]
      refine Ideal.sum_mem _ fun m hm ↦ ?_
      have hdeg : Finsupp.weight 1 m = d := hp (MvPolynomial.mem_support_iff.mp hm)
      have hm0 : m ≠ 0 := by
        intro h0
        rw [h0, map_zero] at hdeg
        omega
      obtain ⟨j, hj⟩ := Finsupp.ne_iff.mp hm0
      simp only [Finsupp.coe_zero, Pi.zero_apply] at hj
      have hm_eq : Finsupp.single j 1 + (m - Finsupp.single j 1) = m := by
        ext k
        by_cases hk : k = j
        · subst hk; simp only [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.tsub_apply]; omega
        · simp [Finsupp.single_eq_of_ne hk]
      have hmon : MvPolynomial.monomial m (p.coeff m) =
          MvPolynomial.X j * MvPolynomial.monomial (m - Finsupp.single j 1) (p.coeff m) := by
        rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul, hm_eq]
      rw [hmon]
      exact Ideal.mul_mem_right _ _ (hX j)
    have hcompZ : CompactSpace Z := by
      have : IsProper (terminal.from Z) :=
        ProjectiveSpace.terminalProjProper (Fin (P.ambientDimension + 1))
      have hqc : QuasiCompact (terminal.from Z) := inferInstance
      have htop : IsCompact ((terminal.from Z).base ⁻¹' Set.univ) :=
        hqc.isCompact_preimage Set.univ isOpen_univ isCompact_univ
      simpa using (isCompact_univ_iff.mp htop)
    let OZ1 : TauCeti.AlgebraicGeometry.InvertibleSheaf Z :=
      ⟨Proj.twistingSheaf 𝒜 (1 : ℤ),
        Proj.isInvertible_twistingSheaf_of_iSup_eq_top
          (fun j : Fin (P.ambientDimension + 1) ↦ MvPolynomial.X j)
          (fun j ↦ MvPolynomial.isHomogeneous_X (ULift.{0} ℤ) j) hcover 1⟩
    have hOZ1 : (TauCeti.AlgebraicGeometry.LineBundleClass.mk OZ1).IsAmple :=
      Proj.isAmple_twistingSheaf
        (fun j : Fin (P.ambientDimension + 1) ↦ MvPolynomial.X j)
        (fun j ↦ MvPolynomial.isHomogeneous_X (ULift.{0} ℤ) j) hcover Nat.one_pos
    let L := (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback h).obj OZ1
    have hL_ample : (TauCeti.AlgebraicGeometry.LineBundleClass.mk L).IsAmple :=
      ample_pullback_of_isAffineHom h OZ1 hOZ1
    refine ⟨L, fun U _ ↦ HodgeAtoms.isAmple_hasAffineSectionBasis _ _ ?_⟩
    by_cases hU : (U : Set (Spec ↧ℂ)).Nonempty
    · have hUtop : U = ⊤ := by
        apply top_unique
        intro y _
        obtain ⟨u, hu⟩ := hU
        have : y = u := Subsingleton.elim y u
        rwa [this]
      have htop : g ⁻¹ᵁ U = ⊤ := by rw [hUtop]; rfl
      have : IsIso (Scheme.Opens.ι (g ⁻¹ᵁ U)) := by
        rw [htop]
        exact Iso.isIso_hom X.topIso
      exact ample_pullback_of_isAffineHom (Scheme.Opens.ι (g ⁻¹ᵁ U)) L hL_ample
    · have : IsEmpty (g ⁻¹ᵁ U).toScheme := by
        refine ⟨fun x ↦ hU ⟨g.base x.1, x.2⟩⟩
      have : IsAffine (g ⁻¹ᵁ U).toScheme := isAffine_of_isEmpty
      exact TauCeti.AlgebraicGeometry.LineBundleClass.isAmple_of_isAffine _
  obtain ⟨L, hL⟩ := hL_exists
  let : AlgebraicGeometry.IsGrothendieckProjective g :=
    projectiveToGrothendieckProjective g
  have : AlgebraicGeometry.IsNoetherian (AlgebraicGeometry.Spec ↧ℂ) := inferInstance
  obtain ⟨n₀, hn₀⟩ :=
    relative_serre_generation_on_projective_morphism
      (AlgebraicGeometry.Spec ↧ℂ) X g L hL E
  obtain ⟨K, hKdef⟩ : ∃ K : TauCeti.AlgebraicGeometry.InvertibleSheaf X,
      K = TauCeti.tensorPow L n₀ := ⟨_, rfl⟩
  have hK : TauCeti.AlgebraicGeometry.LineBundleClass.mk K =
      TauCeti.AlgebraicGeometry.LineBundleClass.mk L ^ n₀ := by
    rw [hKdef]
    exact TauCeti.AlgebraicGeometry.LineBundleClass.mk_tensorPow L n₀
  obtain ⟨F, hFq, hFf, φ, hφ⟩ := hn₀ n₀ le_rfl K hK
  let := hFq
  let := hFf
  let := hφ
  let isoTensor : (TauCeti.SheafOfModules.tensorProduct X.sheaf E K.obj : X.Modules) ≅ E ⊗ K.obj :=
    (TauCeti.SheafOfModules.tensorProductIso X.sheaf E K.obj) ≪≫
      (E.tensorUnderlyingIso K.obj).symm
  let φ' : (Scheme.Modules.pullback g).obj F ⟶ E ⊗ K.obj := φ ≫ isoTensor.hom
  have : Epi φ' := ⟨fun {W} f₁ f₂ h ↦ by
    have h1 : isoTensor.hom ≫ f₁ = isoTensor.hom ≫ f₂ := by
      apply (cancel_epi φ).mp
      exact (Category.assoc φ isoTensor.hom f₁).symm.trans (h.trans (Category.assoc φ isoTensor.hom f₂))
    have h2 : (isoTensor.inv ≫ isoTensor.hom) ≫ f₁ = (isoTensor.inv ≫ isoTensor.hom) ≫ f₂ :=
      (Category.assoc _ _ _).trans ((congrArg (isoTensor.inv ≫ ·) h1).trans (Category.assoc _ _ _).symm)
    rw [Iso.inv_hom_id] at h2
    erw [Category.id_comp, Category.id_comp] at h2
    exact h2⟩
  have hproj₁ : IsProjective (E ⊗ K.obj).projectiveBundleπ := by
    -- F is qcoh FT on affine Noetherian Spec ℂ, hence has a finite free resolution and finite generating sections.
    have hres : F.HasFiniteFreeResolution :=
      Scheme.Modules.hasFiniteFreeResolution_of_isAffine_of_isLocallyNoetherian F
    obtain ⟨pres, hpres⟩ := hres.exists_isFinite_presentation
    let σ := pres.generators
    have hfinI : Finite σ.I := hpres.isFiniteType_generators.finite
    let : Fintype σ.I := Fintype.ofFinite σ.I
    let d : ℕ := Fintype.card σ.I
    let eI : σ.I ≃ Fin d := Fintype.equivFin σ.I
    -- Build a split epimorphism from free (Fin (d + 1)) to free σ.I.
    let freeI : (Spec ↧ℂ).Modules := SheafOfModules.free σ.I
    let freeD : (Spec ↧ℂ).Modules := SheafOfModules.free (Fin (d + 1))
    let projFree : freeD ⟶ freeI :=
      freeI.freeHomEquiv.symm fun j ↦
        if hj : j.val < d then
          SheafOfModules.freeSection (eI.symm ⟨j.val, hj⟩)
        else freeI.sectionsEquivTop.symm 0
    let secFree : freeI ⟶ freeD :=
      freeD.freeHomEquiv.symm fun i ↦
        SheafOfModules.freeSection (eI i).castSucc
    have hsec : secFree ≫ projFree = 𝟙 freeI := by
      apply freeI.freeHomEquiv.injective
      funext i
      change SheafOfModules.sectionsMap projFree (freeD.freeHomEquiv secFree i) =
        freeI.freeHomEquiv (𝟙 freeI) i
      dsimp [secFree]
      rw [Equiv.apply_symm_apply]
      dsimp [projFree]
      rw [SheafOfModules.sectionsMap_freeHomEquiv_symm_freeSection]
      have hlt : ((eI i).castSucc : Fin (d + 1)).val < d := (eI i).isLt
      simp only [hlt, ↓reduceDIte]
      have hidx : eI.symm ⟨((eI i).castSucc : Fin (d + 1)).val, hlt⟩ = i := by
        rw [show (⟨((eI i).castSucc : Fin (d + 1)).val, hlt⟩ : Fin d) = eI i from Fin.ext rfl]
        exact eI.symm_apply_apply i
      rw [hidx]
      rfl
    have hEpiProj : Epi projFree := (SplitEpi.mk secFree hsec).epi
    have hEpiSigma : Epi (σ.π : freeI ⟶ F) := σ.epi
    let α : freeD ⟶ F := projFree ≫ σ.π
    have hEpiα : Epi α := ⟨fun {W} f₁ f₂ h ↦ by
      have := hEpiProj
      have := hEpiSigma
      apply (cancel_epi (f := σ.π)).mp
      apply (cancel_epi (f := projFree)).mp
      exact (Category.assoc projFree σ.π f₁).symm.trans (h.trans (Category.assoc projFree σ.π f₂))⟩
    -- Pull back along g and compose with φ'.
    have hEpiPullα : Epi ((Scheme.Modules.pullback g).map α) := ⟨fun {W} f₁ f₂ h ↦ by
      have := hEpiα
      apply ((Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv _ W).injective
      apply (cancel_epi α).mp
      have h' := congrArg ((Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv _ W) h
      simpa [Adjunction.homEquiv_naturality_left] using h'⟩
    let ι : Type 0 := Fin (d + 1)
    let D := (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.toQuasicoherent X).obj
      (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.free X ι).dual
    let DM : X.Modules := D.obj
    let : DM.IsQuasicoherent := D.property
    let dX : DM ≅ SheafOfModules.free (R := X.ringCatSheaf) ι :=
      TauCeti.SheafOfModules.dualFreeIso (R := X.sheaf) ι
    let ePull : (Scheme.Modules.pullback (𝟙 X)).obj DM ≅
        (Scheme.Modules.pullback g).obj freeD :=
      (Scheme.Modules.pullbackId X).app DM ≪≫
        dX ≪≫
        (SheafOfModules.pullbackObjFreeIso g.toRingCatSheafHom ι).symm
    let ψ : (Scheme.Modules.pullback (𝟙 X)).obj DM ⟶ E ⊗ K.obj :=
      ePull.hom ≫ (Scheme.Modules.pullback g).map α ≫ φ'
    have : Epi ψ := ⟨fun {W} f₁ f₂ h ↦ by
      have := hEpiPullα
      have h1 : (Scheme.Modules.pullback g).map α ≫ φ' ≫ f₁ =
          (Scheme.Modules.pullback g).map α ≫ φ' ≫ f₂ := by
        have h' := congrArg (ePull.inv ≫ ·) h
        simpa [ψ, Category.assoc] using h'
      have h2 : φ' ≫ f₁ = φ' ≫ f₂ := (cancel_epi ((Scheme.Modules.pullback g).map α)).mp h1
      exact (cancel_epi φ').mp h2⟩
    -- Apply existing closed immersion theorem for projectiveBundleMap (𝟙 X).
    let j : (E ⊗ K.obj).projectiveBundle ⟶ DM.projectiveBundle :=
      Scheme.Modules.projectiveBundleMap (𝟙 X) DM (E ⊗ K.obj) ψ
    have hj_ci : IsClosedImmersion j :=
      Scheme.Modules.projectiveBundleMap_id_isClosedImmersion_of_epi DM (E ⊗ K.obj) ψ
    have hj_π : j ≫ DM.projectiveBundleπ = (E ⊗ K.obj).projectiveBundleπ := by
      dsimp only [j]
      unfold Scheme.Modules.projectiveBundleMap
      dsimp only
      refine Eq.trans ?_ (Category.comp_id _)
      have hfst : ∀ {α : Type _} {P Q : α → Prop} (h : ∃ x, P x ∧ Q x),
          P (Classical.choose h) := fun h ↦ (Classical.choose_spec h).1
      exact hfst (P := fun g ↦ g ≫ DM.projectiveBundleπ = (E ⊗ K.obj).projectiveBundleπ ≫ 𝟙 X) _
    -- Compare DM.projectiveBundle with ProjectiveSpace (Fin (d + 1)) X.
    let c := HodgeAtoms.canonicalProjectiveSpaceBundleComparison ι X
    let eSpace : ProjectiveSpace (Fin (d + 1)) X ≅ DM.projectiveBundle :=
      (Over.forget X).mapIso c
    have : IsIso eSpace.inv := Iso.isIso_inv eSpace
    have : IsClosedImmersion (j ≫ eSpace.inv) := inferInstance
    refine ⟨⟨d, j ≫ eSpace.inv, ?_⟩⟩
    calc (j ≫ eSpace.inv) ≫ ProjectiveSpace.toBase (Fin (d + 1)) X
        = j ≫ (eSpace.inv ≫ ProjectiveSpace.toBase (Fin (d + 1)) X) := Category.assoc _ _ _
      _ = j ≫ DM.projectiveBundleπ := by
          congr 1
          exact Over.w c.inv
      _ = (E ⊗ K.obj).projectiveBundleπ := hj_π
  have htwist : ∃ e : (E ⊗ K.obj).projectiveBundle ≅ E.projectiveBundle,
      e.hom ≫ E.projectiveBundleπ = (E ⊗ K.obj).projectiveBundleπ :=
    projective_bundle_twist_iso X E K
  obtain ⟨e, he⟩ := htwist
  obtain ⟨P⟩ := hproj₁.nonempty_presentation
  let : IsClosedImmersion P.immersion := P.isClosedImmersion
  refine ⟨⟨P.ambientDimension, e.inv ≫ P.immersion, ?_⟩⟩
  calc (e.inv ≫ P.immersion) ≫ ProjectiveSpace.toBase (Fin (P.ambientDimension + 1)) X
      = e.inv ≫ (P.immersion ≫ ProjectiveSpace.toBase (Fin (P.ambientDimension + 1)) X) := by
        simp [Category.assoc]
    _ = e.inv ≫ (E ⊗ K.obj).projectiveBundleπ := by
        rw [P.immersion_toBase]
    _ = E.projectiveBundleπ := by
        rw [← he, Iso.inv_hom_id_assoc]

end HodgeAtoms
