module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveMap.Basic
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Basic
import TauCeti.RingTheory.MvPolynomial.HomogeneousLocalization
import TauCeti.CategoryTheory.ConcreteCategory.Basic
import TauCeti.AlgebraicGeometry.AffineScheme.Basic
import TauCeti.AlgebraicGeometry.Scheme.SpecAlgHom

@[expose] public section

open CategoryTheory AlgebraicGeometry

attribute [local instance] MvPolynomial.gradedAlgebra

universe u

namespace HodgeAtoms

/-- The ratios on one affine projective chart give a closed immersion when they generate its ring. -/
@[blueprint "generating_sections_chart_closed_immersion"]
theorem generatingSectionsChartClosedImmersion (K : Type u) [CommRing K] (X : Scheme.{u})
    [X.Over (Spec (.of K))] (M : TauCeti.AlgebraicGeometry.InvertibleSheaf X)
    (n : ℕ) (t : Fin (n + 1) → Γ(M.obj, ⊤)) (i : Fin (n + 1))
    (j : X ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K))
    (hj : j ≫ Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K) ≫
      Spec.map (CommRingCat.ofHom
        (algebraMap K (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K 0))) =
      X ↘ Spec (.of K))
    (hpre : j ⁻¹ᵁ Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K)
      (MvPolynomial.X i) = M.obj.nonvanishingLocus (t i))
    (hcoord : ∀ a : Fin (n + 1),
      M.obj.presheaf.map
          (j ⁻¹ᵁ Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K)
            (MvPolynomial.X i)).leTop.op (t a) =
        j.app (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K)
            (MvPolynomial.X i))
          (Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K)
            (MvPolynomial.X i)
            (HomogeneousLocalization.Away.mk
              (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K)
              (MvPolynomial.isHomogeneous_X K i) 1 (MvPolynomial.X a)
              (by simpa using MvPolynomial.isHomogeneous_X K a))) •
        M.obj.presheaf.map
          (j ⁻¹ᵁ Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K)
            (MvPolynomial.X i)).leTop.op (t i))
    (hAffine : IsAffineOpen (M.obj.nonvanishingLocus (t i)))
    (hgen : Subring.closure
      (Set.range ((Scheme.ΓSpecIso (.of K)).inv ≫ (X ↘ Spec (.of K)).appTop ≫
          X.presheaf.map (M.obj.nonvanishingLocus (t i)).leTop.op).hom ∪
        {f : Γ(X, M.obj.nonvanishingLocus (t i)) | ∃ a : Fin (n + 1),
          f • M.obj.presheaf.map (M.obj.nonvanishingLocus (t i)).leTop.op (t i) =
            M.obj.presheaf.map (M.obj.nonvanishingLocus (t i)).leTop.op (t a)}) = ⊤) :
    IsClosedImmersion
      (j ∣_ Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K)
        (MvPolynomial.X i)) := by
  classical
  set A := MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K with hAdef
  set D := Proj.basicOpen A (MvPolynomial.X i) with hDdef
  set W := M.obj.nonvanishingLocus (t i) with hWdef
  haveI : IsAffine W.toScheme := hAffine
  set sU : ULift (Fin (n + 1)) → Γ(M.obj, ⊤) := fun k ↦ t k.down with hsUdef
  set ρ : Fin (n + 1) → Γ(X, W) :=
    fun a ↦ M.sectionRatio sU (ULift.up i) (ULift.up a) with hρdef
  have hρsmul : ∀ a : Fin (n + 1),
      ρ a • M.obj.presheaf.map W.leTop.op (t i) =
        M.obj.presheaf.map W.leTop.op (t a) := by
    intro a
    have h := M.sectionRatio_smul sU (ULift.up i) (ULift.up a)
    simpa only [hρdef, M.sectionOnNonvanishing_def, hsUdef] using h
  have hρi : ρ i = 1 := by
    rw [hρdef]
    exact M.sectionRatio_self sU (ULift.up i)
  have hcoordgen : ∀ (U : X.Opens) (hU : j ⁻¹ᵁ D = U) (a : Fin (n + 1)),
      M.obj.presheaf.map U.leTop.op (t a) =
        (cast (congrArg (fun U : X.Opens ↦ (Γ(X, U) : Type _)) hU)
          (j.app D (Proj.awayToSection A (MvPolynomial.X i)
            (HomogeneousLocalization.Away.mk A (MvPolynomial.isHomogeneous_X K i) 1
              (MvPolynomial.X a)
              (by rw [hAdef]; simpa using MvPolynomial.isHomogeneous_X K a))))) •
          M.obj.presheaf.map U.leTop.op (t i) := by
    intro U hU a
    subst hU
    exact hcoord a
  have hρeq : ∀ a : Fin (n + 1),
      cast (congrArg (fun U : X.Opens ↦ (Γ(X, U) : Type _)) hpre)
        (j.app D (Proj.awayToSection A (MvPolynomial.X i)
          (HomogeneousLocalization.Away.mk A (MvPolynomial.isHomogeneous_X K i) 1
            (MvPolynomial.X a)
            (by rw [hAdef]; simpa using MvPolynomial.isHomogeneous_X K a)))) = ρ a := by
    intro a
    apply (M.eq_sectionRatio_iff sU (ULift.up i) (ULift.up a) _).mpr
    simpa only [hρdef, M.sectionOnNonvanishing_def, hsUdef] using (hcoordgen W hpre a).symm
  set c : K →+* Γ(X, ⊤) :=
    ((Scheme.ΓSpecIso (.of K)).inv ≫ (X ↘ Spec (.of K)).appTop).hom with hcdef
  set φ' : MvPolynomial (Fin (n + 1)) K →+* Γ(X, W) :=
    MvPolynomial.eval₂Hom ((X.presheaf.map W.leTop.op).hom.comp c) ρ with hφ'def
  have hφ'C : ∀ r : K, φ' (MvPolynomial.C r) =
      (X.presheaf.map W.leTop.op).hom (c r) := fun r ↦ by simp [hφ'def]
  have hφ'X : ∀ a : Fin (n + 1), φ' (MvPolynomial.X a) = ρ a := fun a ↦ by simp [hφ'def]
  have hchom : ((Scheme.ΓSpecIso (.of K)).inv ≫ (X ↘ Spec (.of K)).appTop ≫
        X.presheaf.map W.leTop.op).hom =
      (X.presheaf.map W.leTop.op).hom.comp c := by
    ext r
    simp [hcdef]
  have hφ'surj : Function.Surjective φ' := by
    have hle : Subring.closure
        (Set.range ((Scheme.ΓSpecIso (.of K)).inv ≫ (X ↘ Spec (.of K)).appTop ≫
            X.presheaf.map W.leTop.op).hom ∪
          {f : Γ(X, W) | ∃ a : Fin (n + 1),
            f • M.obj.presheaf.map W.leTop.op (t i) =
              M.obj.presheaf.map W.leTop.op (t a)}) ≤ RingHom.range φ' := by
      apply Subring.closure_le.mpr
      rintro b (⟨r, rfl⟩ | ⟨a, ha⟩)
      · refine ⟨MvPolynomial.C r, ?_⟩
        rw [hφ'C, hchom]
        rfl
      · have hb : b = ρ a :=
          (M.eq_sectionRatio_iff sU (ULift.up i) (ULift.up a) b).mpr (by
            simpa only [hρdef, M.sectionOnNonvanishing_def, hsUdef] using ha)
        exact ⟨MvPolynomial.X a, by rw [hφ'X, hb]⟩
    intro b
    have hb : b ∈ Subring.closure
        (Set.range ((Scheme.ΓSpecIso (.of K)).inv ≫ (X ↘ Spec (.of K)).appTop ≫
            X.presheaf.map W.leTop.op).hom ∪
          {f : Γ(X, W) | ∃ a : Fin (n + 1),
            f • M.obj.presheaf.map W.leTop.op (t i) =
              M.obj.presheaf.map W.leTop.op (t a)}) := by
      rw [hgen]
      exact Subring.mem_top b
    exact hle hb
  set ψW : MvPolynomial (Fin (n + 1)) K →+* Γ(W.toScheme, ⊤) :=
    W.topIso.inv.hom.comp φ' with hψWdef
  have hψWX : ∀ a : Fin (n + 1), ψW (MvPolynomial.X a) = W.topIso.inv (ρ a) :=
    fun a ↦ by simp [hψWdef, hφ'X]
  have hψWi : ψW (MvPolynomial.X i) = 1 := by
    rw [hψWX, hρi]
    simp
  have hψWsurj : Function.Surjective ψW :=
    (ConcreteCategory.bijective_of_isIso W.topIso.inv).surjective.comp hφ'surj
  have hψWunit : IsUnit (ψW (MvPolynomial.X i)) := hψWi ▸ isUnit_one
  set e := Proj.basicOpenIsoSpec A (MvPolynomial.X i)
    (MvPolynomial.X_mem_homogeneousSubmodule i) one_pos with hedef
  set Θ'' : HomogeneousLocalization.Away A (MvPolynomial.X i) →+* Γ(W.toScheme, ⊤) :=
    ((Scheme.ΓSpecIso (.of (HomogeneousLocalization.Away A (MvPolynomial.X i)))).inv ≫
      (j.resLE D W hpre.ge ≫ e.hom).appTop).hom with hΘ''def
  set ΘW : HomogeneousLocalization.Away A (MvPolynomial.X i) →+* Γ(X, W) :=
    W.topIso.hom.hom.comp Θ'' with hΘWdef
  have hΘW : ∀ z : HomogeneousLocalization.Away A (MvPolynomial.X i),
      ΘW z = (j.appLE D W hpre.ge).hom
        ((Proj.awayToSection A (MvPolynomial.X i)).hom z) := by
    have hmorph : CommRingCat.ofHom ΘW =
        Proj.awayToSection A (MvPolynomial.X i) ≫ j.appLE D W hpre.ge := by
      rw [hΘWdef, hΘ''def, hedef, Proj.basicOpenIsoSpec_hom]
      simp only [CommRingCat.ofHom_comp, CommRingCat.ofHom_hom, Scheme.Hom.comp_appTop,
        Scheme.Hom.appTop, Proj.basicOpenToSpec_app_top,
        Scheme.Hom.resLE_app_top, Category.assoc, Iso.inv_hom_id,
        Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc,
        CategoryTheory.Category.comp_id, CategoryTheory.Category.id_comp]
      show Proj.awayToSection A (MvPolynomial.X i) ≫ D.topIso.inv ≫ D.topIso.hom ≫
          j.appLE D W hpre.ge =
        Proj.awayToSection A (MvPolynomial.X i) ≫ j.appLE D W hpre.ge
      simp only [Iso.inv_hom_id_assoc]
    intro z
    have h := ConcreteCategory.congr_hom hmorph z
    simpa using h
  have hfunX : ∀ a : Fin (n + 1),
      ΘW (HomogeneousLocalization.Away.mk A (MvPolynomial.X_mem_homogeneousSubmodule i) 1
        (MvPolynomial.X a) (by rw [hAdef]; simpa using MvPolynomial.X_mem_homogeneousSubmodule a)) =
        ρ a := by
    intro a
    have happLE : (j.appLE D W hpre.ge).hom
        ((Proj.awayToSection A (MvPolynomial.X i)).hom
          (HomogeneousLocalization.Away.mk A (MvPolynomial.X_mem_homogeneousSubmodule i) 1
            (MvPolynomial.X a)
            (by rw [hAdef]; simpa using MvPolynomial.X_mem_homogeneousSubmodule a))) =
        cast (congrArg (fun U : X.Opens ↦ (Γ(X, U) : Type _)) hpre)
          ((j.app D).hom ((Proj.awayToSection A (MvPolynomial.X i)).hom
            (HomogeneousLocalization.Away.mk A (MvPolynomial.isHomogeneous_X K i) 1
              (MvPolynomial.X a)
              (by rw [hAdef]; simpa using MvPolynomial.isHomogeneous_X K a)))) := by
      have hcast : ∀ s : Γ(X, j ⁻¹ᵁ D),
          (X.presheaf.map (homOfLE hpre.ge).op).hom s =
            cast (congrArg (fun U : X.Opens ↦ (Γ(X, U) : Type _)) hpre) s := by
        intro s
        rw [show (homOfLE hpre.ge).op = eqToHom (congrArg Opposite.op hpre) from
          Subsingleton.elim _ _, eqToHom_map]
        apply eq_of_heq
        exact (TauCeti.eqToHom_apply_heq _ s).trans (cast_heq _ s).symm
      have happ : (j.appLE D W hpre.ge).hom
          ((Proj.awayToSection A (MvPolynomial.X i)).hom
            (HomogeneousLocalization.Away.mk A (MvPolynomial.X_mem_homogeneousSubmodule i) 1
              (MvPolynomial.X a)
              (by rw [hAdef]; simpa using MvPolynomial.X_mem_homogeneousSubmodule a))) =
          (X.presheaf.map (homOfLE hpre.ge).op).hom
            ((j.app D).hom ((Proj.awayToSection A (MvPolynomial.X i)).hom
              (HomogeneousLocalization.Away.mk A (MvPolynomial.X_mem_homogeneousSubmodule i) 1
                (MvPolynomial.X a)
                (by rw [hAdef]; simpa using MvPolynomial.X_mem_homogeneousSubmodule a)))) := rfl
      rw [happ, hcast]
    rw [hΘW, happLE]
    exact hρeq a
  have hfunC : ∀ r : K,
      ΘW (algebraMap K (HomogeneousLocalization.Away A (MvPolynomial.X i)) r) =
        (X.presheaf.map W.leTop.op).hom (c r) := by
    intro r
    have hXi1 : MvPolynomial.X i ∈ A 1 := MvPolynomial.X_mem_homogeneousSubmodule i
    have he : e.hom ≫ Proj.awayι A (MvPolynomial.X i) hXi1 one_pos = D.ι := by
      rw [hedef, ← Proj.basicOpenIsoSpec_inv_ι, Iso.hom_inv_id_assoc]
    have hj' : j ≫ Proj.toSpecZero A ≫
        Spec.map (CommRingCat.ofHom (algebraMap K (A 0))) = X ↘ Spec (.of K) := hj
    have hmap : Spec.map (CommRingCat.ofHom
        (algebraMap K (HomogeneousLocalization.Away A (MvPolynomial.X i)))) =
        Proj.awayι A (MvPolynomial.X i) hXi1 one_pos ≫ Proj.toSpecZero A ≫
          Spec.map (CommRingCat.ofHom (algebraMap K (A 0))) := by
      rw [Proj.awayι_toSpecZero_assoc, ← Spec.map_comp]
      congr 1
    have hcomp : (j.resLE D W hpre.ge ≫ e.hom) ≫
        Spec.map (CommRingCat.ofHom
          (algebraMap K (HomogeneousLocalization.Away A (MvPolynomial.X i)))) =
        W.ι ≫ (X ↘ Spec (.of K)) := by
      rw [hmap]
      simp only [Category.assoc]
      rw [reassoc_of% he, Scheme.Hom.resLE_comp_ι_assoc, hj']
    have hspec : ((Spec.map (CommRingCat.ofHom
          (algebraMap K (HomogeneousLocalization.Away A (MvPolynomial.X i))))).appTop).hom
        ((Scheme.ΓSpecIso (.of K)).inv.hom r) =
        ((Scheme.ΓSpecIso (.of (HomogeneousLocalization.Away A (MvPolynomial.X i)))).inv).hom
          (algebraMap K (HomogeneousLocalization.Away A (MvPolynomial.X i)) r) := by
      have h := ConcreteCategory.congr_hom
        (Spec.map_appTop (f := CommRingCat.ofHom
          (algebraMap K (HomogeneousLocalization.Away A (MvPolynomial.X i)))))
        ((Scheme.ΓSpecIso (.of K)).inv.hom r)
      simpa only [Spec.map_appTop, ConcreteCategory.comp_apply, CommRingCat.hom_comp,
        RingHom.comp_apply, CommRingCat.ofHom_hom, CommRingCat.hom_ofHom,
        Iso.inv_hom_id_apply] using h
    have h1 : Θ'' (algebraMap K (HomogeneousLocalization.Away A (MvPolynomial.X i)) r) =
        ((W.ι ≫ (X ↘ Spec (.of K))).appTop).hom ((Scheme.ΓSpecIso (.of K)).inv.hom r) := by
      rw [hΘ''def]
      simp only [CommRingCat.hom_comp, RingHom.comp_apply]
      rw [← hcomp]
      simp only [Scheme.Hom.comp_appTop, CommRingCat.hom_comp, RingHom.comp_apply]
      rw [hspec]
    rw [hΘWdef]
    simp only [RingHom.comp_apply]
    rw [h1]
    have hι : (W.ι).appTop ≫ W.topIso.hom = X.presheaf.map W.leTop.op := by
      rw [Scheme.Opens.ι_appTop, Scheme.Opens.topIso_hom]
      exact (CategoryTheory.Functor.map_comp X.presheaf _ _).symm.trans
        (congrArg X.presheaf.map (Subsingleton.elim _ _))
    have hι' := ConcreteCategory.congr_hom hι
      ((X ↘ Spec (.of K)).appTop.hom ((Scheme.ΓSpecIso (.of K)).inv.hom r))
    simp only [Scheme.Hom.comp_appTop, CommRingCat.hom_comp, RingHom.comp_apply, hcdef,
      ConcreteCategory.comp_apply] at hι' ⊢
    exact hι'
  have hΘext : ΘW = HomogeneousLocalization.Away.lift A φ'
      (by rw [hφ'X, hρi]; exact isUnit_one) := by
    have hXi1 : MvPolynomial.X i ∈ A 1 := MvPolynomial.X_mem_homogeneousSubmodule i
    have hφ'i : φ' (MvPolynomial.X i) = 1 := by rw [hφ'X, hρi]
    have hmk_add : ∀ {nn : ℕ} {x y : MvPolynomial (Fin (n + 1)) K} (hx : x ∈ A nn)
        (hy : y ∈ A nn),
        HomogeneousLocalization.Away.mk A hXi1 nn (x + y) (by simpa using add_mem hx hy) =
        HomogeneousLocalization.Away.mk A hXi1 nn x (by simpa using hx) +
          HomogeneousLocalization.Away.mk A hXi1 nn y (by simpa using hy) := by
      intro nn x y hx hy
      apply HomogeneousLocalization.val_injective
      simp only [HomogeneousLocalization.Away.val_mk, HomogeneousLocalization.val_add,
        Localization.mk_eq_mk']
      rw [IsLocalization.mk'_eq_iff_eq_mul, add_mul, map_add]
      congr 1 <;> exact (IsLocalization.mk'_spec _ _ _).symm
    have hmk_mul : ∀ {nn mm : ℕ} {x y : MvPolynomial (Fin (n + 1)) K} (hx : x ∈ A nn)
        (hy : y ∈ A mm),
        HomogeneousLocalization.Away.mk A hXi1 (nn + mm) (x * y) (by simpa using SetLike.mul_mem_graded hx hy) =
        HomogeneousLocalization.Away.mk A hXi1 nn x (by simpa using hx) *
          HomogeneousLocalization.Away.mk A hXi1 mm y (by simpa using hy) := by
      intro nn mm x y hx hy
      apply HomogeneousLocalization.val_injective
      simp only [HomogeneousLocalization.Away.val_mk, HomogeneousLocalization.val_mul,
        Localization.mk_eq_mk']
      rw [show (⟨(MvPolynomial.X i) ^ (nn + mm), by use nn + mm⟩ :
            Submonoid.powers (MvPolynomial.X i)) =
          ⟨(MvPolynomial.X i) ^ nn, by use nn⟩ * ⟨(MvPolynomial.X i) ^ mm, by use mm⟩ from
        Subtype.ext (by simp [pow_add]), IsLocalization.mk'_mul]
    have hmk_zero : ∀ (nn : ℕ) (hm : (0 : MvPolynomial (Fin (n + 1)) K) ∈ A nn),
        HomogeneousLocalization.Away.mk A hXi1 nn (0 : MvPolynomial (Fin (n + 1)) K) (by simpa using hm) = 0 := by
      intro nn hm
      apply HomogeneousLocalization.val_injective
      simp only [HomogeneousLocalization.Away.val_mk, HomogeneousLocalization.val_zero,
        Localization.mk_eq_mk', IsLocalization.mk'_eq_iff_eq_mul]
      simp
    have hC : ∀ (r : K) (nn : ℕ) (hm : MvPolynomial.C r ∈ A nn),
        ΘW (HomogeneousLocalization.Away.mk A hXi1 nn (MvPolynomial.C r) (by simpa using hm)) =
          φ' (MvPolynomial.C r) := by
      intro r nn hm
      by_cases hr : r = 0
      · subst hr
        have e1 : HomogeneousLocalization.Away.mk A hXi1 nn (MvPolynomial.C (0 : K))
            (by simpa using hm) = 0 := by
          apply HomogeneousLocalization.val_injective
          simp only [HomogeneousLocalization.Away.val_mk, HomogeneousLocalization.val_zero,
            Localization.mk_eq_mk', IsLocalization.mk'_eq_iff_eq_mul]
          simp
        rw [e1]
        simp
      · have hdeg : nn = 0 := by
          have hh := (MvPolynomial.mem_homogeneousSubmodule nn (MvPolynomial.C r)).mp hm
          have hmem : (MvPolynomial.C r).coeff (0 : Fin (n + 1) →₀ ℕ) ≠ 0 := by
            simp [hr]
          have h0 := hh hmem
          simpa [Finsupp.weight_apply, Finsupp.degree_apply, Finsupp.sum] using h0.symm
        subst hdeg
        have emk : HomogeneousLocalization.Away.mk A hXi1 0 (MvPolynomial.C r) (by simpa using hm) =
            algebraMap K (HomogeneousLocalization.Away A (MvPolynomial.X i)) r := by
          convert HomogeneousLocalization.Away.mk_zero_eq_algebraMap hXi1 r using 1
          simp [MvPolynomial.algebraMap_eq]
        rw [emk, hfunC, hφ'C]
    have hmk_pow_X : ∀ (b : ℕ) (a : Fin (n + 1)),
        ΘW (HomogeneousLocalization.Away.mk A hXi1 b ((MvPolynomial.X a) ^ b)
          (SetLike.pow_mem_graded b (MvPolynomial.X_mem_homogeneousSubmodule a))) = (ρ a) ^ b := by
      intro b
      induction b with
      | zero =>
        intro a
        have h1 : HomogeneousLocalization.Away.mk A hXi1 0 ((MvPolynomial.X a) ^ 0)
            (SetLike.pow_mem_graded 0 (MvPolynomial.X_mem_homogeneousSubmodule a)) = 1 := by
          apply HomogeneousLocalization.val_injective
          simp only [HomogeneousLocalization.Away.val_mk, HomogeneousLocalization.val_one,
            Localization.mk_eq_mk', IsLocalization.mk'_eq_iff_eq_mul]
          simp
        rw [h1]
        simp
      | succ b ih =>
        intro a
        have hmk : HomogeneousLocalization.Away.mk A hXi1 (b + 1) ((MvPolynomial.X a) ^ (b + 1))
            (SetLike.pow_mem_graded (b + 1) (MvPolynomial.X_mem_homogeneousSubmodule a)) =
            HomogeneousLocalization.Away.mk A hXi1 b ((MvPolynomial.X a) ^ b)
              (SetLike.pow_mem_graded b (MvPolynomial.X_mem_homogeneousSubmodule a)) *
            HomogeneousLocalization.Away.mk A hXi1 1 (MvPolynomial.X a)
              (MvPolynomial.X_mem_homogeneousSubmodule a) :=
          hmk_mul (by
            have h := SetLike.pow_mem_graded b (MvPolynomial.X_mem_homogeneousSubmodule (R := K) a)
            simp only [nsmul_eq_mul, smul_eq_mul, Nat.cast_id, mul_one] at h
            exact h) (MvPolynomial.X_mem_homogeneousSubmodule a)
        have h1a : ΘW (HomogeneousLocalization.Away.mk A hXi1 1 (MvPolynomial.X a)
            (MvPolynomial.X_mem_homogeneousSubmodule a)) = ρ a := hfunX a
        rw [hmk, map_mul, ih a, h1a, pow_succ]
    have hmono : ∀ (s : Fin (n + 1) →₀ ℕ) (c : K) (nn : ℕ)
        (hm : MvPolynomial.monomial s c ∈ A nn),
        ΘW (HomogeneousLocalization.Away.mk A hXi1 nn (MvPolynomial.monomial s c) (by simpa using hm)) =
          φ' (MvPolynomial.monomial s c) := by
      intro s
      induction s using Finsupp.induction with
      | zero =>
        intro c nn hm
        exact hC c nn hm
      | single_add a b f ha hb ih =>
        intro c nn hm
        by_cases hc : c = 0
        · subst hc
          have e : MvPolynomial.monomial (Finsupp.single a b + f) (0 : K) = 0 := by simp
          have eφ : φ' (MvPolynomial.monomial (Finsupp.single a b + f) (0 : K)) = 0 := by
            rw [e]
            simp
          have eΘ : ΘW (HomogeneousLocalization.Away.mk A hXi1 nn
              (MvPolynomial.monomial (Finsupp.single a b + f) (0 : K))
              (by simpa using hm)) = 0 := by
            have h0 : HomogeneousLocalization.Away.mk A hXi1 nn
                (MvPolynomial.monomial (Finsupp.single a b + f) (0 : K))
                (by simpa using hm) = 0 := by
              apply HomogeneousLocalization.val_injective
              simp only [HomogeneousLocalization.Away.val_mk, HomogeneousLocalization.val_zero,
                Localization.mk_eq_mk', IsLocalization.mk'_eq_iff_eq_mul]
              simp [e]
            rw [h0]
            simp
          rw [eΘ]
          exact eφ.symm
        · have hdeg : (Finsupp.single a b + f).degree = nn := by
            have hh := (MvPolynomial.mem_homogeneousSubmodule nn
              (MvPolynomial.monomial (Finsupp.single a b + f) c)).mp hm
            have hmem : ((MvPolynomial.monomial (Finsupp.single a b + f) c).coeff
                (Finsupp.single a b + f)) ≠ 0 := by
              simp [hc]
            have h0 := hh hmem
            simpa [Finsupp.weight_apply, Finsupp.degree_apply, Finsupp.sum] using h0
          have hdeg' : (Finsupp.single a b + f).degree = b + f.degree := by
            rw [map_add]
            simp [Finsupp.degree_single]
          have hmf : MvPolynomial.monomial f c ∈ A f.degree :=
            (MvPolynomial.mem_homogeneousSubmodule f.degree _).mpr
              (MvPolynomial.isHomogeneous_monomial c rfl)
          have hnn : nn = f.degree + b := by rw [← hdeg, hdeg', add_comm]
          generalize ht : MvPolynomial.monomial (Finsupp.single a b + f) c = t at hm ⊢
          rw [add_comm (Finsupp.single a b) f, MvPolynomial.monomial_add_single] at ht
          subst t
          subst hnn
          have hmk : HomogeneousLocalization.Away.mk A hXi1 (f.degree + b)
              (MvPolynomial.monomial f c * (MvPolynomial.X a) ^ b) (by simpa using hm) =
              HomogeneousLocalization.Away.mk A hXi1 f.degree (MvPolynomial.monomial f c) (by simpa using hmf) *
              HomogeneousLocalization.Away.mk A hXi1 b ((MvPolynomial.X a) ^ b)
                (SetLike.pow_mem_graded b (MvPolynomial.X_mem_homogeneousSubmodule a)) :=
            hmk_mul hmf (by
              have h := SetLike.pow_mem_graded b (MvPolynomial.X_mem_homogeneousSubmodule (R := K) a)
              simp only [nsmul_eq_mul, smul_eq_mul, Nat.cast_id, mul_one] at h
              exact h)
          rw [hmk, map_mul, ih c f.degree hmf, hmk_pow_X b a, map_mul, map_pow, hφ'X]
    have key : ∀ (nn : ℕ) (a : MvPolynomial (Fin (n + 1)) K) (ha : a ∈ A nn),
        ΘW (HomogeneousLocalization.Away.mk A hXi1 nn a (by simpa using ha)) = φ' a := by
      intro nn a ha
      revert nn ha
      induction a using MvPolynomial.monomial_add_induction_on with
      | C r =>
        intro nn ha
        exact hC r nn ha
      | monomial_add s b f hs hb ih =>
        intro nn ha
        have hdeg_s : s.degree = nn := by
          have hh := (MvPolynomial.mem_homogeneousSubmodule nn
            (MvPolynomial.monomial s b + f)).mp ha
          have hmem : ((MvPolynomial.monomial s b + f).coeff s) ≠ 0 := by
            simp [MvPolynomial.notMem_support_iff.mp hs, hb]
          have h0 := hh hmem
          simpa [Finsupp.weight_apply, Finsupp.degree_apply, Finsupp.sum] using h0
        have hm_s : MvPolynomial.monomial s b ∈ A nn :=
          (MvPolynomial.mem_homogeneousSubmodule nn _).mpr
            (MvPolynomial.isHomogeneous_monomial b hdeg_s)
        have hf_mem : f ∈ A nn := by
          have hsub := ((MvPolynomial.mem_homogeneousSubmodule nn _).mp ha).sub
            ((MvPolynomial.mem_homogeneousSubmodule nn _).mpr
              (MvPolynomial.isHomogeneous_monomial b hdeg_s))
          rw [add_sub_cancel_left] at hsub
          exact (MvPolynomial.mem_homogeneousSubmodule nn _).mpr hsub
        have hmk : HomogeneousLocalization.Away.mk A hXi1 nn (MvPolynomial.monomial s b + f) (by simpa using ha) =
            HomogeneousLocalization.Away.mk A hXi1 nn (MvPolynomial.monomial s b) (by simpa using hm_s) +
            HomogeneousLocalization.Away.mk A hXi1 nn f (by simpa using hf_mem) := hmk_add hm_s hf_mem
        rw [hmk, map_add, hmono s b nn hm_s, ih nn hf_mem, map_add]
    ext z
    obtain ⟨nn, a, ha, rfl⟩ := HomogeneousLocalization.Away.mk_surjective A hXi1 z
    rw [HomogeneousLocalization.Away.lift_mk]
    have hun : ((by rw [hφ'X, hρi]; exact isUnit_one :
        IsUnit (φ' (MvPolynomial.X i)))).unit = 1 := by
      apply Units.ext
      simp [IsUnit.unit_spec, hφ'i]
    rw [hun]
    simp only [one_pow, Units.val_one, inv_one, mul_one]
    exact key nn a (by simpa using ha)
  have hΘ : Θ'' = HomogeneousLocalization.Away.lift A ψW hψWunit := by
    have hcompψ : W.topIso.hom.hom.comp ψW = φ' := by
      rw [hψWdef, ← RingHom.comp_assoc]
      have hid : W.topIso.hom.hom.comp W.topIso.inv.hom = RingHom.id _ := by
        rw [← CommRingCat.hom_comp, Iso.inv_hom_id]
        rfl
      rw [hid]
      exact RingHom.id_comp φ'
    ext z
    apply (ConcreteCategory.bijective_of_isIso W.topIso.hom).injective
    have e1 : W.topIso.hom.hom (Θ'' z) = ΘW z := by
      rw [hΘWdef]
      rfl
    have e2 : W.topIso.hom.hom
        ((HomogeneousLocalization.Away.lift A ψW hψWunit) z) =
        (HomogeneousLocalization.Away.lift A φ'
          (by rw [hφ'X, hρi]; exact isUnit_one)) z := by
      have h1 : (W.topIso.hom.hom.comp
            (HomogeneousLocalization.Away.lift A ψW hψWunit)) z =
          (HomogeneousLocalization.Away.lift A (W.topIso.hom.hom.comp ψW)
            (hψWunit.map W.topIso.hom.hom)) z :=
        DFunLike.congr_fun
          (RingHom.comp_homogeneousLocalizationAwayLift W.topIso.hom.hom ψW hψWunit) z
      have h2 : HomogeneousLocalization.Away.lift A (W.topIso.hom.hom.comp ψW)
            (hψWunit.map W.topIso.hom.hom) =
          HomogeneousLocalization.Away.lift A φ'
            (by rw [hφ'X, hρi]; exact isUnit_one) := by
        congr 1
      exact h1.trans (DFunLike.congr_fun h2 z)
    rw [e1, e2, hΘext]
  have hfactor : j.resLE D W hpre.ge ≫ e.hom =
      W.toScheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
        (HomogeneousLocalization.Away.lift A ψW hψWunit)) := by
    have hΘ''morph : CommRingCat.ofHom Θ'' =
        (Scheme.ΓSpecIso (.of (HomogeneousLocalization.Away A (MvPolynomial.X i)))).inv ≫
          (j.resLE D W hpre.ge ≫ e.hom).appTop := by
      rw [hΘ''def, CommRingCat.ofHom_hom]
    have h := Scheme.toSpecΓ_SpecMap_appTop_isoSpec_inv (j.resLE D W hpre.ge ≫ e.hom)
    calc j.resLE D W hpre.ge ≫ e.hom
        = W.toScheme.toSpecΓ ≫ (Spec.map (j.resLE D W hpre.ge ≫ e.hom).appTop ≫
            (Spec (.of (HomogeneousLocalization.Away A (MvPolynomial.X i)))).isoSpec.inv) :=
          h.symm
      _ = W.toScheme.toSpecΓ ≫ Spec.map
            ((Scheme.ΓSpecIso (.of (HomogeneousLocalization.Away A (MvPolynomial.X i)))).inv ≫
              (j.resLE D W hpre.ge ≫ e.hom).appTop) := by
          congr 1
          rw [Scheme.isoSpec_Spec_inv, ← Spec.map_comp]
      _ = W.toScheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
            (HomogeneousLocalization.Away.lift A ψW hψWunit)) := by
          rw [← hΘ''morph, hΘ]
          rfl
  rw [← Scheme.Hom.resLE_eq_morphismRestrict,
    Scheme.Hom.resLE_congr j le_rfl rfl hpre @IsClosedImmersion,
    ← MorphismProperty.cancel_right_of_respectsIso @IsClosedImmersion _ e.hom, hfactor]
  have hφsurj : Function.Surjective (HomogeneousLocalization.Away.lift A ψW hψWunit) :=
    RingHom.lift_surjective_of_eval_surjective ψW i hψWi hψWsurj
  haveI : IsIso W.toScheme.toSpecΓ := inferInstance
  exact @IsClosedImmersion.comp W.toScheme (Spec (.of Γ(W.toScheme, ⊤)))
    (Spec (.of (HomogeneousLocalization.Away A (MvPolynomial.X i))))
    W.toScheme.toSpecΓ
    (Spec.map (CommRingCat.ofHom (HomogeneousLocalization.Away.lift A ψW hψWunit)))
    inferInstance (IsClosedImmersion.spec_of_surjective _ hφsurj)

end HodgeAtoms
