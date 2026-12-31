module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.projective_coordinate_point
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import TauCeti.RingTheory.Grassmannian.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.line_space.incidence_identification_joining_map.span_of_spanning_minors
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.line_space.incidence_identification_joining_map.coordinate_minors_ideal_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.line_space.incidence_identification_joining_map.coordinate_minors_top
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.line_space.incidence_identification_joining_map.coordinate_proportional
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.line_space.incidence_identification_joining_map.local_coordinates
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Naturality
import TauCeti.RingTheory.Grassmannian.Localization
import Mathlib.RingTheory.Localization.Away.Basic

public section

open AlgebraicGeometry CategoryTheory Limits
open scoped TensorProduct

namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Every affine point of the complement of the diagonal in `P⁵ × P⁵` over `Spec ℂ` determines a
unique Grassmannian point whose base changes agree with the spans of any local homogeneous
coordinates. -/
@[blueprint "joining_affine_point"]
theorem joining_affine_point
    {V : Type} [AddCommGroup V] [Module ℂ V]
    (hV : Module.finrank ℂ V = 6)
    (b : Module.Basis (Fin 6) ℂ V)
    (A : Type) [CommRing A] [Algebra ℂ A] :
    let P5 : Scheme.{0} := ProjectiveSpace (Fin 6) (Spec (CommRingCat.of ℂ))
    let toBaseP5 : P5 ⟶ Spec (CommRingCat.of ℂ) :=
      ProjectiveSpace.toBase (Fin 6) (Spec (CommRingCat.of ℂ))
    let Prod : Scheme.{0} := pullback toBaseP5 toBaseP5
    let diag : P5 ⟶ Prod := pullback.diagonal toBaseP5
    let Uopen : Prod.Opens := ⟨(Set.range diag)ᶜ,
      isOpen_compl_iff.mpr diag.isClosedEmbedding.isClosed_range⟩
    ∀ (g : Spec (CommRingCat.of A) ⟶ Uopen.toScheme),
      g ≫ Uopen.ι ≫ pullback.fst _ _ ≫ toBaseP5 =
        Spec.map (CommRingCat.ofHom (algebraMap ℂ A)) →
      ∃! N : Module.Grassmannian A (A ⊗[ℂ] V) (Module.finrank ℂ V - 2),
        ∀ (B : Type) [CommRing B] [Algebra ℂ B] (f : A →ₐ[ℂ] B)
          (x y : Fin 6 → B) (hx : Ideal.span (Set.range x) = ⊤) (hy : Ideal.span (Set.range y) = ⊤),
          Spec.map (CommRingCat.ofHom f.toRingHom) ≫ g ≫ Uopen.ι ≫ pullback.fst _ _ =
            projectiveCoordinatePoint (R := ℂ) x hx →
          Spec.map (CommRingCat.ofHom f.toRingHom) ≫ g ≫ Uopen.ι ≫ pullback.snd _ _ =
            projectiveCoordinatePoint (R := ℂ) y hy →
          (Module.Grassmannian.map f N).toSubmodule =
            Submodule.span B ({∑ k, x k ⊗ₜ[ℂ] b k, ∑ k, y k ⊗ₜ[ℂ] b k} : Set (B ⊗[ℂ] V)) := by
  classical
  dsimp only
  let P5 : Scheme.{0} := ProjectiveSpace (Fin 6) (Spec (CommRingCat.of ℂ))
  let toBaseP5 : P5 ⟶ Spec (CommRingCat.of ℂ) :=
    ProjectiveSpace.toBase (Fin 6) (Spec (CommRingCat.of ℂ))
  let Prod : Scheme.{0} := pullback toBaseP5 toBaseP5
  let diag : P5 ⟶ Prod := pullback.diagonal toBaseP5
  let Uopen : Prod.Opens := ⟨(Set.range diag)ᶜ,
    isOpen_compl_iff.mpr diag.isClosedEmbedding.isClosed_range⟩
  intro g hg
  -- Naturality of `projectiveCoordinatePoint` under `ℂ`-algebra homomorphisms.
  have hnat : ∀ {C D : Type} [CommRing C] [Algebra ℂ C] [CommRing D] [Algebra ℂ D]
      (f : C →ₐ[ℂ] D) (x : Fin 6 → C) (hx : Ideal.span (Set.range x) = ⊤)
      (hx' : Ideal.span (Set.range (fun k => f (x k))) = ⊤),
      Spec.map (CommRingCat.ofHom f.toRingHom) ≫ projectiveCoordinatePoint (R := ℂ) x hx =
        projectiveCoordinatePoint (R := ℂ) (fun k => f (x k)) hx' := by
    intro C D _ _ _ _ f x hx hx'
    apply pullback.hom_ext
    · dsimp only [projectiveCoordinatePoint, ProjectiveSpace]
      rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, ← Spec.map_comp,
        ← CommRingCat.ofHom_comp]
      congr 2
      ext c
      exact f.commutes c
    · dsimp only [projectiveCoordinatePoint, ProjectiveSpace]
      rw [Category.assoc, pullback.lift_snd, pullback.lift_snd,
        Proj.fromOfGlobalSections_naturality]
      have hring :
          (Spec.map (CommRingCat.ofHom f.toRingHom)).appTop.hom.comp
            ((Scheme.ΓSpecIso (CommRingCat.of C)).inv.hom.comp
              (MvPolynomial.eval₂Hom ((Int.castRingHom C).comp ULift.ringEquiv.toRingHom) x)) =
          (Scheme.ΓSpecIso (CommRingCat.of D)).inv.hom.comp
            (MvPolynomial.eval₂Hom ((Int.castRingHom D).comp ULift.ringEquiv.toRingHom)
              (fun k => f (x k))) := by
        have hΓ := Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom f.toRingHom)
        have hΓ' : (Spec.map (CommRingCat.ofHom f.toRingHom)).appTop.hom.comp
            (Scheme.ΓSpecIso (CommRingCat.of C)).inv.hom =
            (Scheme.ΓSpecIso (CommRingCat.of D)).inv.hom.comp f.toRingHom :=
          congrArg CommRingCat.Hom.hom hΓ.symm
        rw [← RingHom.comp_assoc, hΓ', RingHom.comp_assoc]
        congr 1
        apply MvPolynomial.ringHom_ext
        · intro r; simp
        · intro k; simp
      have hcongr : ∀ {f₁ f₂ : MvPolynomial (Fin 6) (ULift ℤ) →+* Γ(Spec (CommRingCat.of D), ⊤)}
          (_ : f₁ = f₂) (h₁ h₂),
          Proj.fromOfGlobalSections (MvPolynomial.homogeneousSubmodule (Fin 6) (ULift ℤ)) f₁ h₁ =
            Proj.fromOfGlobalSections (MvPolynomial.homogeneousSubmodule (Fin 6) (ULift ℤ)) f₂ h₂ := by
        rintro _ _ rfl _ _; rfl
      exact hcongr hring _ _
  -- Base change of a two-vector span in `C ⊗ V`.
  have hspan_map : ∀ {C D : Type} [CommRing C] [Algebra ℂ C] [CommRing D] [Algebra ℂ D]
      (f : C →ₐ[ℂ] D) (x y : Fin 6 → C)
      (N : Module.Grassmannian C (C ⊗[ℂ] V) (Module.finrank ℂ V - 2)),
      N.toSubmodule = Submodule.span C
        ({∑ k, x k ⊗ₜ[ℂ] b k, ∑ k, y k ⊗ₜ[ℂ] b k} : Set (C ⊗[ℂ] V)) →
      (Module.Grassmannian.map f N).toSubmodule = Submodule.span D
        ({∑ k, f (x k) ⊗ₜ[ℂ] b k, ∑ k, f (y k) ⊗ₜ[ℂ] b k} : Set (D ⊗[ℂ] V)) := by
    intro C D _ _ _ _ f x y N hN
    rw [Module.Grassmannian.map_toSubmodule_eq_span, hN]
    have himg :
        Submodule.span D (f.toLinearMap.rTensor V ''
          (Submodule.span C ({∑ k, x k ⊗ₜ[ℂ] b k, ∑ k, y k ⊗ₜ[ℂ] b k} : Set (C ⊗[ℂ] V)) :
            Set (C ⊗[ℂ] V))) =
        Submodule.span D {f.toLinearMap.rTensor V (∑ k, x k ⊗ₜ[ℂ] b k),
          f.toLinearMap.rTensor V (∑ k, y k ⊗ₜ[ℂ] b k)} := by
      apply le_antisymm
      · rw [Submodule.span_le]
        rintro _ ⟨z, hz, rfl⟩
        induction hz using Submodule.span_induction with
        | mem u hu => rcases hu with rfl | rfl <;> exact Submodule.subset_span (by simp)
        | zero => simp
        | add u₁ u₂ _ _ h₁ h₂ => rw [map_add]; exact Submodule.add_mem _ h₁ h₂
        | smul c u _ hu =>
          rw [AlgHom.rTensor_toLinearMap_apply_smul]
          exact Submodule.smul_mem _ _ hu
      · refine Submodule.span_mono ?_
        rintro _ (rfl | rfl) <;> exact ⟨_, Submodule.subset_span (by simp), rfl⟩
    rw [himg]
    have hsum : ∀ (u : Fin 6 → C),
        f.toLinearMap.rTensor V (∑ k, u k ⊗ₜ[ℂ] b k) = ∑ k, f (u k) ⊗ₜ[ℂ] b k := by
      intro u
      simp [map_sum]
    rw [hsum x, hsum y]
  -- Unit rescaling of coordinates preserves the spanned submodule.
  have hspan_scale : ∀ {C : Type} [CommRing C] [Algebra ℂ C]
      (x x' y y' : Fin 6 → C) (u₁ u₂ : Cˣ),
      (∀ k, x' k = (u₁ : C) * x k) → (∀ k, y' k = (u₂ : C) * y k) →
      Submodule.span C ({∑ k, x k ⊗ₜ[ℂ] b k, ∑ k, y k ⊗ₜ[ℂ] b k} : Set (C ⊗[ℂ] V)) =
      Submodule.span C ({∑ k, x' k ⊗ₜ[ℂ] b k, ∑ k, y' k ⊗ₜ[ℂ] b k} : Set (C ⊗[ℂ] V)) := by
    intro C _ _ x x' y y' u₁ u₂ hx' hy'
    let v : C ⊗[ℂ] V := ∑ k, x k ⊗ₜ[ℂ] b k
    let w : C ⊗[ℂ] V := ∑ k, y k ⊗ₜ[ℂ] b k
    have hv : ∑ k, x' k ⊗ₜ[ℂ] b k = (u₁ : C) • v := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hx' k, TensorProduct.smul_tmul', smul_eq_mul]
    have hw : ∑ k, y' k ⊗ₜ[ℂ] b k = (u₂ : C) • w := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hy' k, TensorProduct.smul_tmul', smul_eq_mul]
    change Submodule.span C ({v, w} : Set (C ⊗[ℂ] V)) = _
    rw [hv, hw]
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ (rfl | rfl)
      · have hmem : (↑u₁⁻¹ : C) • ((u₁ : C) • v) ∈
            Submodule.span C ({(u₁ : C) • v, (u₂ : C) • w} : Set (C ⊗[ℂ] V)) :=
          Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
        have hinv : (↑u₁⁻¹ : C) • ((u₁ : C) • v) = v := by
          rw [smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
        rwa [hinv] at hmem
      · have hmem : (↑u₂⁻¹ : C) • ((u₂ : C) • w) ∈
            Submodule.span C ({(u₁ : C) • v, (u₂ : C) • w} : Set (C ⊗[ℂ] V)) :=
          Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
        have hinv : (↑u₂⁻¹ : C) • ((u₂ : C) • w) = w := by
          rw [smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
        rwa [hinv] at hmem
    · rw [Submodule.span_le]
      rintro _ (rfl | rfl)
      · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
      · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  have hg₂ : (g ≫ Uopen.ι ≫ pullback.snd _ _) ≫ toBaseP5 =
      Spec.map (CommRingCat.ofHom (algebraMap ℂ A)) := by
    rw [Category.assoc, Category.assoc, ← pullback.condition, ← Category.assoc, ← Category.assoc]
    exact hg
  obtain ⟨s₁, hs₁, hloc₁⟩ := projective_local_coordinates
    (g ≫ Uopen.ι ≫ pullback.fst _ _) (by simpa [Category.assoc] using hg)
  obtain ⟨s₂, hs₂, hloc₂⟩ := projective_local_coordinates
    (g ≫ Uopen.ι ≫ pullback.snd _ _) hg₂
  let s : Set A := {a | ∃ r₁ ∈ s₁, ∃ r₂ ∈ s₂, a = r₁ * r₂}
  have hs : Ideal.span s = ⊤ := by
    have hmul : Ideal.span s₁ * Ideal.span s₂ = ⊤ := by rw [hs₁, hs₂, Ideal.top_mul]
    rw [eq_top_iff, ← hmul, Ideal.mul_le]
    intro a ha b hb
    refine Submodule.span_induction (p := fun a _ => a * b ∈ Ideal.span s)
      (fun r₁ hr₁ => ?_) (by simp) (fun _ _ _ _ h₁ h₂ => by rw [add_mul]; exact add_mem h₁ h₂)
      (fun c _ _ h => by rw [smul_eq_mul, mul_assoc]; exact Ideal.mul_mem_left _ _ h) ha
    refine Submodule.span_induction (p := fun b _ => r₁ * b ∈ Ideal.span s)
      (fun r₂ hr₂ => Ideal.subset_span ⟨r₁, hr₁, r₂, hr₂, rfl⟩) (by simp)
      (fun _ _ _ _ h₁ h₂ => by rw [mul_add]; exact add_mem h₁ h₂)
      (fun c _ _ h => by rw [smul_eq_mul, mul_left_comm]; exact Ideal.mul_mem_left _ _ h) hb
  let B : s → Type := fun r => Localization.Away r.val
  have hlocal_pair (r : s) :
      ∃ (x y : Fin 6 → B r) (hx : Ideal.span (Set.range x) = ⊤)
        (hy : Ideal.span (Set.range y) = ⊤),
        Spec.map (CommRingCat.ofHom (algebraMap A (B r))) ≫ g ≫ Uopen.ι ≫
          pullback.fst _ _ = projectiveCoordinatePoint (R := ℂ) x hx ∧
        Spec.map (CommRingCat.ofHom (algebraMap A (B r))) ≫ g ≫ Uopen.ι ≫
          pullback.snd _ _ = projectiveCoordinatePoint (R := ℂ) y hy := by
    obtain ⟨r₁, hr₁, r₂, hr₂, hr⟩ := r.property
    obtain ⟨x₁, hx₁, hpx₁⟩ := hloc₁ ⟨r₁, hr₁⟩
    obtain ⟨y₂, hy₂, hpy₂⟩ := hloc₂ ⟨r₂, hr₂⟩
    have hu12 : IsUnit (algebraMap A (B r) (r₁ * r₂)) := by
      rw [← hr]
      exact IsLocalization.Away.algebraMap_isUnit r.val
    have hu1 : IsUnit (algebraMap A (B r) r₁) := by
      rw [map_mul] at hu12
      exact isUnit_of_mul_isUnit_left hu12
    have hu2 : IsUnit (algebraMap A (B r) r₂) := by
      rw [map_mul] at hu12
      exact isUnit_of_mul_isUnit_right hu12
    let lift₁ : Localization.Away r₁ →+* B r := IsLocalization.Away.lift r₁ hu1
    let lift₂ : Localization.Away r₂ →+* B r := IsLocalization.Away.lift r₂ hu2
    let φ₁ : Localization.Away r₁ →ₐ[ℂ] B r :=
      { toRingHom := lift₁
        commutes' := fun c => by
          change lift₁ (algebraMap ℂ (Localization.Away r₁) c) = algebraMap ℂ (B r) c
          rw [IsScalarTower.algebraMap_apply ℂ A (Localization.Away r₁),
            IsLocalization.Away.lift_eq r₁ hu1, ← IsScalarTower.algebraMap_apply ℂ A (B r)] }
    let φ₂ : Localization.Away r₂ →ₐ[ℂ] B r :=
      { toRingHom := lift₂
        commutes' := fun c => by
          change lift₂ (algebraMap ℂ (Localization.Away r₂) c) = algebraMap ℂ (B r) c
          rw [IsScalarTower.algebraMap_apply ℂ A (Localization.Away r₂),
            IsLocalization.Away.lift_eq r₂ hu2, ← IsScalarTower.algebraMap_apply ℂ A (B r)] }
    have hφ₁_comp : φ₁.toRingHom.comp (algebraMap A (Localization.Away r₁)) =
        algebraMap A (B r) :=
      RingHom.ext fun a => by
        change lift₁ (algebraMap A (Localization.Away r₁) a) = algebraMap A (B r) a
        exact IsLocalization.Away.lift_eq r₁ hu1 a
    have hφ₂_comp : φ₂.toRingHom.comp (algebraMap A (Localization.Away r₂)) =
        algebraMap A (B r) :=
      RingHom.ext fun a => by
        change lift₂ (algebraMap A (Localization.Away r₂) a) = algebraMap A (B r) a
        exact IsLocalization.Away.lift_eq r₂ hu2 a
    have hx' : Ideal.span (Set.range (fun k => φ₁ (x₁ k))) = ⊤ := by
      have hmap := congrArg (Ideal.map φ₁.toRingHom) hx₁
      rw [Ideal.map_top, Ideal.map_span, ← Set.range_comp] at hmap
      exact hmap
    have hy' : Ideal.span (Set.range (fun k => φ₂ (y₂ k))) = ⊤ := by
      have hmap := congrArg (Ideal.map φ₂.toRingHom) hy₂
      rw [Ideal.map_top, Ideal.map_span, ← Set.range_comp] at hmap
      exact hmap
    refine ⟨fun k => φ₁ (x₁ k), fun k => φ₂ (y₂ k), hx', hy', ?_, ?_⟩
    · rw [← hφ₁_comp, CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc, hpx₁]
      exact hnat φ₁ x₁ hx₁ hx'
    · rw [← hφ₂_comp, CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc, hpy₂]
      exact hnat φ₂ y₂ hy₂ hy'
  choose xr yr hxr hyr hpxr hpyr using hlocal_pair
  have hlocal_N (r : s) :
      ∃ Nr : Module.Grassmannian (B r) (B r ⊗[ℂ] V) (Module.finrank ℂ V - 2),
        Nr.toSubmodule = Submodule.span (B r)
          ({∑ k, xr r k ⊗ₜ[ℂ] b k, ∑ k, yr r k ⊗ₜ[ℂ] b k} : Set (B r ⊗[ℂ] V)) := by
    have hmin := incidence_coordinate_minors_top (R := ℂ) (xr r) (yr r) (hxr r) (hyr r)
      (Spec.map (CommRingCat.ofHom (algebraMap A (B r))) ≫ g)
      (by simpa [Category.assoc] using hpxr r)
      (by simpa [Category.assoc] using hpyr r)
    have hminM : (LinearMap.range (Matrix.of fun (i : Fin 6) (j : Fin 2) =>
          if j = 0 then (xr r) i else (yr r) i).mulVecLin).minorsIdeal 2 = ⊤ := by
      rw [coordinate_minors_ideal_eq (xr r) (yr r)]
      exact hmin
    exact joining_span_of_spanning_minors hV b (xr r) (yr r) hminM
  choose Nr hNr using hlocal_N
  have hcompat : ∀ r r' : s,
      Module.Grassmannian.map (Algebra.TensorProduct.includeLeft : B r →ₐ[ℂ] B r ⊗[A] B r') (Nr r) =
      Module.Grassmannian.map
        ((Algebra.TensorProduct.includeRight : B r' →ₐ[A] B r ⊗[A] B r').restrictScalars ℂ)
        (Nr r') := by
    intro r r'
    let f₁ : B r →ₐ[ℂ] B r ⊗[A] B r' := Algebra.TensorProduct.includeLeft
    let f₂ : B r' →ₐ[ℂ] B r ⊗[A] B r' :=
      (Algebra.TensorProduct.includeRight : B r' →ₐ[A] B r ⊗[A] B r').restrictScalars ℂ
    have hcomp_eq : f₁.toRingHom.comp (algebraMap A (B r)) =
        f₂.toRingHom.comp (algebraMap A (B r')) := by
      ext a
      change (algebraMap A (B r) a) ⊗ₜ[A] (1 : B r') = (1 : B r) ⊗ₜ[A] (algebraMap A (B r') a)
      rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
    have hx₁ : Ideal.span (Set.range (fun k => f₁ (xr r k))) = ⊤ := by
      have hmap := congrArg (Ideal.map f₁.toRingHom) (hxr r)
      rw [Ideal.map_top, Ideal.map_span, ← Set.range_comp] at hmap; exact hmap
    have hx₂ : Ideal.span (Set.range (fun k => f₂ (xr r' k))) = ⊤ := by
      have hmap := congrArg (Ideal.map f₂.toRingHom) (hxr r')
      rw [Ideal.map_top, Ideal.map_span, ← Set.range_comp] at hmap; exact hmap
    have hy₁ : Ideal.span (Set.range (fun k => f₁ (yr r k))) = ⊤ := by
      have hmap := congrArg (Ideal.map f₁.toRingHom) (hyr r)
      rw [Ideal.map_top, Ideal.map_span, ← Set.range_comp] at hmap; exact hmap
    have hy₂ : Ideal.span (Set.range (fun k => f₂ (yr r' k))) = ⊤ := by
      have hmap := congrArg (Ideal.map f₂.toRingHom) (hyr r')
      rw [Ideal.map_top, Ideal.map_span, ← Set.range_comp] at hmap; exact hmap
    have hpx_eq : projectiveCoordinatePoint (R := ℂ) (fun k => f₁ (xr r k)) hx₁ =
        projectiveCoordinatePoint (R := ℂ) (fun k => f₂ (xr r' k)) hx₂ := by
      rw [← hnat f₁ (xr r) (hxr r) hx₁, ← hnat f₂ (xr r') (hxr r') hx₂, ← hpxr r, ← hpxr r']
      simp only [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hcomp_eq]
    have hpy_eq : projectiveCoordinatePoint (R := ℂ) (fun k => f₁ (yr r k)) hy₁ =
        projectiveCoordinatePoint (R := ℂ) (fun k => f₂ (yr r' k)) hy₂ := by
      rw [← hnat f₁ (yr r) (hyr r) hy₁, ← hnat f₂ (yr r') (hyr r') hy₂, ← hpyr r, ← hpyr r']
      simp only [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hcomp_eq]
    obtain ⟨u₁, hu₁⟩ := projective_coordinate_proportional _ _ hx₁ hx₂ hpx_eq
    obtain ⟨u₂, hu₂⟩ := projective_coordinate_proportional _ _ hy₁ hy₂ hpy_eq
    apply Module.Grassmannian.ext
    rw [hspan_map f₁ (xr r) (yr r) (Nr r) (hNr r),
      hspan_map f₂ (xr r') (yr r') (Nr r') (hNr r')]
    exact hspan_scale _ _ _ _ u₁ u₂ hu₁ hu₂
  obtain ⟨N₀, hN₀⟩ := Module.Grassmannian.exists_map_eq_of_isLocalized_span s Nr hs hcompat
  refine ⟨N₀, ?_, ?_⟩
  · intro C _ _ f x y hx hy hfst hsnd
    have hmin := incidence_coordinate_minors_top (R := ℂ) x y hx hy
      (Spec.map (CommRingCat.ofHom f.toRingHom) ≫ g)
      (by simpa [Category.assoc] using hfst)
      (by simpa [Category.assoc] using hsnd)
    have hminM : (LinearMap.range (Matrix.of fun (i : Fin 6) (j : Fin 2) =>
          if j = 0 then x i else y i).mulVecLin).minorsIdeal 2 = ⊤ := by
      rw [coordinate_minors_ideal_eq x y]
      exact hmin
    obtain ⟨M, hM⟩ := joining_span_of_spanning_minors hV b x y hminM
    suffices hEq : Module.Grassmannian.map f N₀ = M by rw [hEq, hM]
    let sC : Set C := f '' s
    have hsC : Ideal.span sC = ⊤ := by
      rw [show sC = f.toRingHom '' s from rfl, ← Ideal.map_span, hs, Ideal.map_top]
    refine Module.Grassmannian.eq_of_isLocalized_span sC hsC
      (B := fun r : sC => Localization.Away r.val) fun rC => ?_
    obtain ⟨r, hr, hrC⟩ := rC.property
    let Cr := Localization.Away rC.val
    have hu : IsUnit (((algebraMap C Cr).comp f.toRingHom) r) := by
      rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hrC]
      exact IsLocalization.Away.algebraMap_isUnit rC.val
    let liftr : B ⟨r, hr⟩ →+* Cr :=
      IsLocalization.Away.lift r (g := (algebraMap C Cr).comp f.toRingHom) hu
    let fr : B ⟨r, hr⟩ →ₐ[ℂ] Cr :=
      { toRingHom := liftr
        commutes' := fun c => by
          change liftr (algebraMap ℂ (B ⟨r, hr⟩) c) = algebraMap ℂ Cr c
          rw [IsScalarTower.algebraMap_apply ℂ A (B ⟨r, hr⟩),
            IsLocalization.Away.lift_eq r hu, RingHom.comp_apply,
            AlgHom.toRingHom_eq_coe, RingHom.coe_coe, f.commutes,
            ← IsScalarTower.algebraMap_apply ℂ C Cr] }
    have hfr_comp : fr.comp (IsScalarTower.toAlgHom ℂ A (B ⟨r, hr⟩)) =
        (IsScalarTower.toAlgHom ℂ C Cr).comp f :=
      AlgHom.ext fun a => by
        change liftr (algebraMap A (B ⟨r, hr⟩) a) = algebraMap C Cr (f a)
        exact IsLocalization.Away.lift_eq r hu a
    rw [← Module.Grassmannian.map_comp, ← hfr_comp, Module.Grassmannian.map_comp, hN₀ ⟨r, hr⟩]
    have hx₁ : Ideal.span (Set.range (fun k => fr (xr ⟨r, hr⟩ k))) = ⊤ := by
      have hmap := congrArg (Ideal.map fr.toRingHom) (hxr ⟨r, hr⟩)
      rw [Ideal.map_top, Ideal.map_span, ← Set.range_comp] at hmap; exact hmap
    have hx₂ : Ideal.span (Set.range (fun k => algebraMap C Cr (x k))) = ⊤ := by
      have hmap := congrArg (Ideal.map (algebraMap C Cr)) hx
      rw [Ideal.map_top, Ideal.map_span, ← Set.range_comp] at hmap; exact hmap
    have hy₁ : Ideal.span (Set.range (fun k => fr (yr ⟨r, hr⟩ k))) = ⊤ := by
      have hmap := congrArg (Ideal.map fr.toRingHom) (hyr ⟨r, hr⟩)
      rw [Ideal.map_top, Ideal.map_span, ← Set.range_comp] at hmap; exact hmap
    have hy₂ : Ideal.span (Set.range (fun k => algebraMap C Cr (y k))) = ⊤ := by
      have hmap := congrArg (Ideal.map (algebraMap C Cr)) hy
      rw [Ideal.map_top, Ideal.map_span, ← Set.range_comp] at hmap; exact hmap
    have hring_eq : fr.toRingHom.comp (algebraMap A (B ⟨r, hr⟩)) =
        (algebraMap C Cr).comp f.toRingHom :=
      congrArg AlgHom.toRingHom hfr_comp
    have hpx_eq : projectiveCoordinatePoint (R := ℂ) (fun k => fr (xr ⟨r, hr⟩ k)) hx₁ =
        projectiveCoordinatePoint (R := ℂ) (fun k => (IsScalarTower.toAlgHom ℂ C Cr) (x k)) hx₂ := by
      rw [← hnat fr (xr ⟨r, hr⟩) (hxr ⟨r, hr⟩) hx₁,
        ← hnat (IsScalarTower.toAlgHom ℂ C Cr) x hx hx₂,
        ← hpxr ⟨r, hr⟩, ← hfst]
      simp only [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hring_eq]
      rfl
    have hpy_eq : projectiveCoordinatePoint (R := ℂ) (fun k => fr (yr ⟨r, hr⟩ k)) hy₁ =
        projectiveCoordinatePoint (R := ℂ) (fun k => (IsScalarTower.toAlgHom ℂ C Cr) (y k)) hy₂ := by
      rw [← hnat fr (yr ⟨r, hr⟩) (hyr ⟨r, hr⟩) hy₁,
        ← hnat (IsScalarTower.toAlgHom ℂ C Cr) y hy hy₂,
        ← hpyr ⟨r, hr⟩, ← hsnd]
      simp only [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hring_eq]
      rfl
    obtain ⟨u₁, hu₁⟩ := projective_coordinate_proportional _ _ hx₁ hx₂ hpx_eq
    obtain ⟨u₂, hu₂⟩ := projective_coordinate_proportional _ _ hy₁ hy₂ hpy_eq
    apply Module.Grassmannian.ext
    rw [hspan_map fr (xr ⟨r, hr⟩) (yr ⟨r, hr⟩) (Nr ⟨r, hr⟩) (hNr ⟨r, hr⟩),
      hspan_map (IsScalarTower.toAlgHom ℂ C Cr) x y M hM]
    exact hspan_scale _ _ _ _ u₁ u₂ hu₁ hu₂
  · intro N₁ hN₁
    refine Module.Grassmannian.eq_of_isLocalized_span s hs (B := B) fun r => ?_
    rw [hN₀ r]
    apply Module.Grassmannian.ext
    rw [hNr r]
    exact hN₁ (B r) (IsScalarTower.toAlgHom ℂ A (B r)) (xr r) (yr r) (hxr r) (hyr r)
      (hpxr r) (hpyr r)

end HodgeAtoms
