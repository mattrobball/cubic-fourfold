module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.DualNumber
public import Mathlib.Data.Complex.Basic
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.DualNumber
import StacksFrontier.RingTheory.Flat.DualNumber
import StacksFrontier.AlgebraicGeometry.GroupScheme.OverField.ReductionSubgroupGlue
import StacksFrontier.AlgebraicGeometry.Artin.ContractionVersalityFormal
import StacksFrontier.AlgebraicGeometry.Chow.GysinCartierIntersection.FinsumIntersections
import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartier.UFDExtension
import StacksFrontier.AlgebraicGeometry.Divisors.FittingIdeals.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.OpenImmersion

public section

open scoped DualNumber

namespace HodgeAtoms

/-- A ring homomorphism over the dual numbers, with flat target, which is bijective
modulo `ε`, is bijective. Modulo `ε` bijectivity is stated as: every element of the
target differs from a value of the map by an `ε`-multiple, and every element of the
source mapping into the `ε`-multiples of the target is itself an `ε`-multiple. -/
theorem dualNumberRingHom_bijective_of_bijective_mod_eps {A B : Type*}
    [CommRing A] [CommRing B] [Algebra (DualNumber ℂ) A] [Algebra (DualNumber ℂ) B]
    [Module.Flat (DualNumber ℂ) B]
    (φ : A →+* B) (hφ : ∀ r : DualNumber ℂ, φ (algebraMap _ A r) = algebraMap _ B r)
    (hsurj : ∀ b : B, ∃ a : A, ∃ m : B, b - φ a = (ε : DualNumber ℂ) • m)
    (hinj : ∀ a : A, (∃ m : B, φ a = (ε : DualNumber ℂ) • m) →
      ∃ a₁ : A, a = (ε : DualNumber ℂ) • a₁) :
    Function.Bijective φ := by
  have hεε0 : (ε : DualNumber ℂ) * (ε : DualNumber ℂ) = 0 := by simp
  have hεφ : ∀ x : A, φ ((ε : DualNumber ℂ) • x) = (ε : DualNumber ℂ) • φ x := by
    intro x
    rw [Algebra.smul_def, map_mul, hφ, Algebra.smul_def]
  have hεε : ∀ x : B, (ε : DualNumber ℂ) • ((ε : DualNumber ℂ) • x) = 0 := by
    intro x
    rw [Algebra.smul_def, Algebra.smul_def, ← mul_assoc, ← map_mul, hεε0, map_zero,
      zero_mul]
  have hεεA : ∀ x : A, (ε : DualNumber ℂ) • ((ε : DualNumber ℂ) • x) = 0 := by
    intro x
    rw [Algebra.smul_def, Algebra.smul_def, ← mul_assoc, ← map_mul, hεε0, map_zero,
      zero_mul]
  refine ⟨?_, ?_⟩
  · intro a₁ a₂ h
    suffices h0 : ∀ a : A, φ a = 0 → a = 0 from
      sub_eq_zero.mp (h0 (a₁ - a₂) (by rw [map_sub, h, sub_self]))
    intro a ha
    obtain ⟨x, hx⟩ := hinj a ⟨0, by rw [ha, smul_zero]⟩
    have hεx : (ε : DualNumber ℂ) • φ x = 0 := by
      rw [← hεφ, ← hx]
      exact ha
    obtain ⟨y, hy⟩ := Stacks.DualNumber.exists_eq_eps_smul_of_flat (K := ℂ) (φ x) hεx
    obtain ⟨z, w, hw⟩ := hsurj y
    have hφx : φ x = (ε : DualNumber ℂ) • φ z := by
      have h1 : (ε : DualNumber ℂ) • y = (ε : DualNumber ℂ) • φ z := by
        have h2 : (ε : DualNumber ℂ) • (y - φ z) = 0 := by
          rw [hw]
          exact hεε _
        simp only [Algebra.smul_def] at h2 ⊢
        rw [mul_sub] at h2
        exact sub_eq_zero.mp h2
      rw [hy]
      exact h1
    obtain ⟨x₁, hx₁⟩ := hinj (x - (ε : DualNumber ℂ) • z) ⟨0, by
      rw [map_sub, hεφ, hφx, sub_self, smul_zero]⟩
    have hx2 : x = (ε : DualNumber ℂ) • (z + x₁) := by
      calc x = (x - (ε : DualNumber ℂ) • z) + (ε : DualNumber ℂ) • z :=
            (sub_add_cancel x _).symm
        _ = (ε : DualNumber ℂ) • x₁ + (ε : DualNumber ℂ) • z := by rw [hx₁]
        _ = (ε : DualNumber ℂ) • (z + x₁) := by
            simp only [Algebra.smul_def]
            rw [mul_add, add_comm]
    rw [hx, hx2]
    exact hεεA _
  · intro b
    obtain ⟨a, m, hm⟩ := hsurj b
    obtain ⟨a₁, m₂, hm₂⟩ := hsurj m
    refine ⟨a + (ε : DualNumber ℂ) • a₁, ?_⟩
    have h1 : (ε : DualNumber ℂ) • m = (ε : DualNumber ℂ) • φ a₁ := by
      have h2 : (ε : DualNumber ℂ) • (m - φ a₁) = 0 := by
        rw [hm₂]
        exact hεε _
      simp only [Algebra.smul_def] at h2 ⊢
      rw [mul_sub] at h2
      exact sub_eq_zero.mp h2
    rw [map_add, hεφ, add_comm]
    exact (eq_add_of_sub_eq (hm.trans h1)).symm

open AlgebraicGeometry CategoryTheory Limits in
/-- A flat morphism over the dual numbers which is an isomorphism on the closed fibre
(pullback along `Spec ℂ ⟶ Spec (DualNumber ℂ)`) is an isomorphism. -/
theorem isIso_of_isIso_pullback_fstHom {X Y : Scheme.{0}}
    {σX : X ⟶ Spec (CommRingCat.of (DualNumber ℂ))}
    {σY : Y ⟶ Spec (CommRingCat.of (DualNumber ℂ))} [Flat σX] [Flat σY]
    (f : X ⟶ Y) (hf : f ≫ σY = σX)
    [IsIso (pullback.map σX
      (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom))
      σY (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom))
      f (𝟙 _) (𝟙 _) (by rw [hf, Category.comp_id]) (by simp))] :
    IsIso f := by
  have hker : ∀ d : Spec (CommRingCat.of (DualNumber ℂ)),
      d.asIdeal = RingHom.ker (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom := by
    intro d
    ext x
    simp only [RingHom.mem_ker]
    constructor
    · intro hx
      by_contra hne
      have hfst : x.fst ≠ 0 := hne
      have hmul : x * (TrivSqZeroExt.inl (x.fst⁻¹) +
          TrivSqZeroExt.inr (-x.snd * (x.fst⁻¹) ^ 2) : DualNumber ℂ) = 1 := by
        ext <;> simp [TrivSqZeroExt.fst_mul, TrivSqZeroExt.snd_mul, hfst] <;>
          field_simp <;> ring
      have h1 : (1 : DualNumber ℂ) ∈ d.asIdeal :=
        hmul ▸ Ideal.mul_mem_right _ _ hx
      exact d.isPrime.ne_top ((Ideal.eq_top_iff_one d.asIdeal).mpr h1)
    · intro hx
      have hx0 : x.fst = 0 := hx
      have hεmem : (ε : DualNumber ℂ) ∈ d.asIdeal := by
        apply d.isPrime.mem_of_pow_mem 2
        simp [pow_two]
      have hxeq : x = TrivSqZeroExt.inl x.snd * (ε : DualNumber ℂ) := by
        ext <;> simp [hx0]
      rw [hxeq]
      exact Ideal.mul_mem_left _ _ hεmem
  have hredsurj : Surjective (Spec.map
      (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom)) := by
    constructor
    intro d
    refine ⟨⟨⊥, inferInstance⟩, ?_⟩
    apply PrimeSpectrum.ext
    show Ideal.comap (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom ⊥ = d.asIdeal
    rw [hker d]
    rfl
  haveI : IsClosedImmersion (Spec.map
      (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom)) :=
    Stacks.AlgebraicGeometry.isClosedImmersion_of_eq_specMap
      (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom)
      (fun c => ⟨TrivSqZeroExt.inl c, by simp⟩) rfl rfl _ (by simp)
  haveI : Surjective (pullback.fst σX
      (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom))) :=
    inferInstance
  haveI : Surjective (pullback.fst σY
      (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom))) :=
    inferInstance
  have hhomeoX := Stacks.AlgebraicGeometry.isHomeomorph_of_isClosedImmersion_of_surjective
    (pullback.fst σX (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom)))
  have hhomeoY := Stacks.AlgebraicGeometry.isHomeomorph_of_isClosedImmersion_of_surjective
    (pullback.fst σY (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom)))
  have hmapfst : (pullback.map σX
        (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom)) σY
        (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom))
        f (𝟙 _) (𝟙 _) (by rw [hf, Category.comp_id]) (by simp)) ≫
        pullback.fst σY
          (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom)) =
      pullback.fst σX
        (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom)) ≫ f :=
    pullback.lift_fst _ _ _
  have hhomeofbar : IsHomeomorph ⇑(pullback.map σX
      (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom)) σY
      (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom))
      f (𝟙 _) (𝟙 _) (by rw [hf, Category.comp_id]) (by simp)).base :=
    (TopCat.isIso_iff_isHomeomorph _).mp inferInstance
  have hhomeof : IsHomeomorph ⇑f.base := by
    have heq : ⇑f.base = ⇑(pullback.fst σY
          (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom))).base ∘
        ⇑(pullback.map σX (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom))
          σY (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom))
          f (𝟙 _) (𝟙 _) (by rw [hf, Category.comp_id]) (by simp)).base ∘
        ⇑(hhomeoX.homeomorph).symm := by
      funext y
      have h3 : (pullback.fst σX
            (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom)))
          ((hhomeoX.homeomorph).symm y) = y := by
        have h4 := (hhomeoX.homeomorph).apply_symm_apply y
        exact h4
      calc f y = f ((pullback.fst σX
              (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom)))
            ((hhomeoX.homeomorph).symm y)) := by rw [h3]
        _ = (pullback.fst σY
              (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom)))
            ((pullback.map σX
              (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom)) σY
              (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom))
              f (𝟙 _) (𝟙 _) (by rw [hf, Category.comp_id]) (by simp))
              ((hhomeoX.homeomorph).symm y)) :=
            (congrArg (fun k => k ((hhomeoX.homeomorph).symm y)) hmapfst).symm
    rw [heq]
    exact (hhomeoY.homeomorph.isHomeomorph.comp
      (hhomeofbar.comp (hhomeoX.homeomorph).symm.isHomeomorph))
  rw [AlgebraicGeometry.isIso_iff_isOpenImmersion_and_epi_base]
  constructor
  · refine (IsOpenImmersion.iff_isIso_stalkMap).mpr ⟨?_, fun x => ?_⟩
    · exact hhomeof.isOpenEmbedding
    · obtain ⟨ξ, hξ⟩ := hhomeoX.bijective.2 x
      have hξ' : pullback.fst σX
          (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom)) ξ = x := hξ
      subst hξ'
      have hf1 : σX ≫ 𝟙 _ = f ≫ σY := (Category.comp_id _).trans hf.symm
      have hf2 : (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom)) ≫ 𝟙 _ =
          𝟙 _ ≫ (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom)) :=
        (Category.comp_id _).trans (Category.id_comp _).symm
      have hkeri : ∀ c : Spec (CommRingCat.of ℂ),
          Stacks.AlgebraicGeometry.IdealSheafData.stalk
              (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom)).ker
              ((Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom)) c) =
            Ideal.span {(StructureSheaf.toStalk (DualNumber ℂ)
              ((Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom)) c)).hom ε} := by
        intro c
        have hkerε : RingHom.ker
              (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom).hom =
            Ideal.span {ε} := by
          ext r
          simp only [RingHom.mem_ker, Ideal.mem_span_singleton, CommRingCat.hom_ofHom]
          constructor
          · intro hr
            refine ⟨TrivSqZeroExt.inl r.snd, ?_⟩
            ext <;> simp [TrivSqZeroExt.fst_mul, TrivSqZeroExt.snd_mul] at *
            exact hr
          · rintro ⟨a, rfl⟩
            simp
        rw [Stacks.AlgebraicGeometry.Scheme.ker_SpecMap, hkerε, Ideal.map_span,
          Set.image_singleton,
          Stacks.AlgebraicGeometry.IdealSheafData.stalk_eq_map_germ _ _
            ⟨⊤, isAffineOpen_top _⟩ trivial]
        have htop : (Scheme.IdealSheafData.ofIdealTop
              (Ideal.span {((Scheme.ΓSpecIso (CommRingCat.of (DualNumber ℂ))).inv.hom ε)})).ideal
              ⟨⊤, isAffineOpen_top _⟩ =
            Ideal.span {((Scheme.ΓSpecIso (CommRingCat.of (DualNumber ℂ))).inv.hom ε)} := by simp
        rw [htop, Ideal.map_span, Set.image_singleton]
        rfl
      letI : Algebra (DualNumber ℂ) (Y.presheaf.stalk (pullback.fst σY
            (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom))
            ((pullback.map σX (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom))
              σY (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom))
              f (𝟙 _) (𝟙 _) hf1 hf2) ξ))) :=
          (((StructureSheaf.toStalk (DualNumber ℂ)
            (σY (pullback.fst σY
              (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom))
              ((pullback.map σX (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom))
                σY (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom))
                f (𝟙 _) (𝟙 _) hf1 hf2) ξ)))) ≫
            σY.stalkMap (pullback.fst σY
              (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom))
              ((pullback.map σX (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom))
                σY (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom))
                f (𝟙 _) (𝟙 _) hf1 hf2) ξ))).hom).toAlgebra
      letI : Algebra (DualNumber ℂ) (Y.presheaf.stalk (f (pullback.fst σX
            (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom)) ξ))) :=
          (((StructureSheaf.toStalk (DualNumber ℂ)
            (σY (f (pullback.fst σX
              (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom)) ξ)))) ≫
            σY.stalkMap (f (pullback.fst σX
              (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom)) ξ))).hom).toAlgebra
      letI : Algebra (DualNumber ℂ) (X.presheaf.stalk (pullback.fst σX
            (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom)) ξ)) :=
          (((StructureSheaf.toStalk (DualNumber ℂ)
            (σX (pullback.fst σX
              (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom)) ξ))) ≫
            σX.stalkMap (pullback.fst σX
              (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom)) ξ)).hom).toAlgebra
      haveI : Module.Flat (DualNumber ℂ) (X.presheaf.stalk (pullback.fst σX
          (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom)) ξ)) := by
        have hflat_toStalk : ∀ d : Spec (CommRingCat.of (DualNumber ℂ)),
            ((StructureSheaf.toStalk (DualNumber ℂ) d).hom).Flat := by
          intro d
          letI : Algebra (DualNumber ℂ)
              (((Spec (CommRingCat.of (DualNumber ℂ))).presheaf.stalk d : CommRingCat.{0}) : Type) :=
            (StructureSheaf.toStalk (DualNumber ℂ) d).hom.toAlgebra
          haveI : IsLocalization.AtPrime
              (((Spec (CommRingCat.of (DualNumber ℂ))).presheaf.stalk d : CommRingCat.{0}) : Type)
              d.asIdeal :=
            StructureSheaf.IsLocalization.to_stalk (R := DualNumber ℂ) d
          exact RingHom.flat_algebraMap_iff.mpr
            (IsLocalization.flat
              (((Spec (CommRingCat.of (DualNumber ℂ))).presheaf.stalk d : CommRingCat.{0}) : Type)
              d.asIdeal.primeCompl)
        rw [← RingHom.flat_algebraMap_iff, RingHom.algebraMap_toAlgebra]
        exact RingHom.Flat.comp (hflat_toStalk _) (Flat.stalkMap σX _)
      have hφ : ∀ r : DualNumber ℂ,
          (f.stalkMap (pullback.fst σX
            (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom)) ξ)).hom
            (algebraMap (DualNumber ℂ) (Y.presheaf.stalk (f (pullback.fst σX
              (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom)) ξ))) r) =
          algebraMap (DualNumber ℂ) (X.presheaf.stalk (pullback.fst σX
            (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom)) ξ)) r := by
        intro r
        have hs := Scheme.Hom.stalkMap_comp f σY (pullback.fst σX
          (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom)) ξ)
        have hc := Scheme.Hom.stalkMap_congr_hom (f ≫ σY) σX hf (pullback.fst σX
          (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom)) ξ)
        have hpt : σY (f (pullback.fst σX
              (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom)) ξ)) =
            σX (pullback.fst σX
              (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom)) ξ) :=
          congrFun (congrArg (fun g : X ⟶ Spec (CommRingCat.of (DualNumber ℂ)) => ⇑g) hf)
            (pullback.fst σX
              (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom)) ξ)
        have h1 := congrFun (congrArg DFunLike.coe (congrArg CommRingCat.Hom.hom hs))
          ((StructureSheaf.toStalk (DualNumber ℂ)
            (σY (f (pullback.fst σX
              (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom)) ξ)))).hom r)
        have h2 := congrFun (congrArg DFunLike.coe (congrArg CommRingCat.Hom.hom hc))
          ((StructureSheaf.toStalk (DualNumber ℂ)
            (σY (f (pullback.fst σX
              (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom)) ξ)))).hom r)
        have h3 : (((Spec (CommRingCat.of (DualNumber ℂ))).presheaf.stalkCongr
              (Inseparable.of_eq hpt)).hom).hom
            ((StructureSheaf.toStalk (DualNumber ℂ)
              (σY (f (pullback.fst σX
                (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom)) ξ)))).hom r) =
            (StructureSheaf.toStalk (DualNumber ℂ)
              (σX (pullback.fst σX
                (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom)) ξ))).hom r :=
          TopCat.Presheaf.germ_stalkSpecializes_apply _ trivial (Specializes.of_eq hpt.symm) _
        simp only [CommRingCat.hom_comp] at h1 h2
        exact h1.symm.trans (h2.trans (congrArg (σX.stalkMap (pullback.fst σX
          (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom)) ξ)).hom h3))
      have hkerX : ∀ b : X.presheaf.stalk (pullback.fst σX
            (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom)) ξ),
          ((pullback.fst σX
            (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom))).stalkMap ξ).hom b = 0 ↔
          ∃ m : X.presheaf.stalk (pullback.fst σX
            (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom)) ξ),
            b = (ε : DualNumber ℂ) • m := by
        intro b
        have hptX : σX (pullback.fst σX
              (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom)) ξ) =
            (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom))
              (pullback.snd σX (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom)) ξ) :=
          congrFun (congrArg (fun g : (pullback σX
            (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom))) ⟶
              Spec (CommRingCat.of (DualNumber ℂ)) => ⇑g)
            (pullback.condition (f := σX)
              (g := Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom)))) ξ
        have hkeriX : Stacks.AlgebraicGeometry.IdealSheafData.stalk
              (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom)).ker
              (σX (pullback.fst σX
                (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom)) ξ)) =
            Ideal.span {(StructureSheaf.toStalk (DualNumber ℂ)
              (σX (pullback.fst σX
                (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom)) ξ))).hom ε} := by
          rw [hptX]
          exact hkeri _
        have h1 := Stacks.Chow.stalk_ker_closedImmersion (pullback.fst σX
          (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom))) ξ
        have h2 := Stacks.IdealSheaf.ker_pullback_fst_pow
          (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom)) σX 1
        rw [pow_one, pow_one] at h2
        have h3 := Stacks.AlgebraicGeometry.stalk_comap
          (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom)).ker σX
          (pullback.fst σX (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom)) ξ)
        have hmem : b ∈ RingHom.ker ((pullback.fst σX
              (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom))).stalkMap ξ).hom ↔
            b ∈ Ideal.map (σX.stalkMap (pullback.fst σX
                (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom)) ξ)).hom
              (Ideal.span {(StructureSheaf.toStalk (DualNumber ℂ)
                (σX (pullback.fst σX
                  (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom)) ξ))).hom ε}) := by
          rw [← h1, h2, h3, hkeriX]
          exact Iff.rfl
        have hmapEq : Ideal.map (σX.stalkMap (pullback.fst σX
              (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom)) ξ)).hom
            (Ideal.span {(StructureSheaf.toStalk (DualNumber ℂ)
              (σX (pullback.fst σX
                (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom)) ξ))).hom ε}) =
            Ideal.span {((σX.stalkMap (pullback.fst σX
                (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom)) ξ)).hom
              ((StructureSheaf.toStalk (DualNumber ℂ)
                (σX (pullback.fst σX
                  (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom)) ξ))).hom ε))} :=
          Ideal.map_span _ _ |>.trans (by rw [Set.image_singleton]; rfl)
        rw [← RingHom.mem_ker]
        constructor
        · intro hb
          have hb'' : b ∈ Ideal.span {((σX.stalkMap (pullback.fst σX
                (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom)) ξ)).hom
              ((StructureSheaf.toStalk (DualNumber ℂ)
                (σX (pullback.fst σX
                  (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom)) ξ))).hom ε))} :=
            hmapEq ▸ hmem.mp hb
          obtain ⟨m, hm⟩ := Ideal.mem_span_singleton.mp hb''
          refine ⟨m, ?_⟩
          rw [Algebra.smul_def, RingHom.algebraMap_toAlgebra]
          exact hm
        · rintro ⟨m, rfl⟩
          have hb'' : (ε : DualNumber ℂ) • m ∈
              Ideal.span {((σX.stalkMap (pullback.fst σX
                  (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom)) ξ)).hom
                ((StructureSheaf.toStalk (DualNumber ℂ)
                  (σX (pullback.fst σX
                    (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom)) ξ))).hom ε))} :=
            Ideal.mem_span_singleton.mpr ⟨m, rfl⟩
          exact hmem.mpr (hmapEq.symm ▸ hb'')
      have hkerY : ∀ b : Y.presheaf.stalk (pullback.fst σY
            (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom))
            ((pullback.map σX (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom))
              σY (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom))
              f (𝟙 _) (𝟙 _) hf1 hf2) ξ)),
          ((pullback.fst σY
            (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom))).stalkMap
            ((pullback.map σX (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom))
              σY (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom))
              f (𝟙 _) (𝟙 _) hf1 hf2) ξ)).hom b = 0 ↔
          ∃ m : Y.presheaf.stalk (pullback.fst σY
            (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom))
            ((pullback.map σX (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom))
              σY (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom))
              f (𝟙 _) (𝟙 _) hf1 hf2) ξ)),
            b = (ε : DualNumber ℂ) • m := by
        intro b
        have hptYσ : σY (pullback.fst σY
              (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom))
              ((pullback.map σX (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom))
                σY (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom))
                f (𝟙 _) (𝟙 _) hf1 hf2) ξ)) =
            (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom))
              (pullback.snd σY
                (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom))
                ((pullback.map σX (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom))
                  σY (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom))
                  f (𝟙 _) (𝟙 _) hf1 hf2) ξ)) :=
          congrFun (congrArg (fun g : (pullback σY
            (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom))) ⟶
              Spec (CommRingCat.of (DualNumber ℂ)) => ⇑g)
            (pullback.condition (f := σY)
              (g := Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom))))
            ((pullback.map σX (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom))
              σY (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom))
              f (𝟙 _) (𝟙 _) hf1 hf2) ξ)
        have hkeriY : Stacks.AlgebraicGeometry.IdealSheafData.stalk
              (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom)).ker
              (σY (pullback.fst σY
                (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom))
                ((pullback.map σX (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom))
                  σY (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom))
                  f (𝟙 _) (𝟙 _) hf1 hf2) ξ))) =
            Ideal.span {(StructureSheaf.toStalk (DualNumber ℂ)
              (σY (pullback.fst σY
                (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom))
                ((pullback.map σX (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom))
                  σY (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom))
                  f (𝟙 _) (𝟙 _) hf1 hf2) ξ)))).hom ε} := by
          rw [hptYσ]
          exact hkeri _
        have h1 := Stacks.Chow.stalk_ker_closedImmersion (pullback.fst σY
          (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom)))
          ((pullback.map σX (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom))
            σY (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom))
            f (𝟙 _) (𝟙 _) hf1 hf2) ξ)
        have h2 := Stacks.IdealSheaf.ker_pullback_fst_pow
          (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom)) σY 1
        rw [pow_one, pow_one] at h2
        have h3 := Stacks.AlgebraicGeometry.stalk_comap
          (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom)).ker σY
          (pullback.fst σY
            (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom))
            ((pullback.map σX (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom))
              σY (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom))
              f (𝟙 _) (𝟙 _) hf1 hf2) ξ))
        have hmem : b ∈ RingHom.ker ((pullback.fst σY
              (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom))).stalkMap
              ((pullback.map σX (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom))
                σY (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom))
                f (𝟙 _) (𝟙 _) hf1 hf2) ξ)).hom ↔
            b ∈ Ideal.map (σY.stalkMap (pullback.fst σY
                (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom))
                ((pullback.map σX (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom))
                  σY (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom))
                  f (𝟙 _) (𝟙 _) hf1 hf2) ξ))).hom
              (Ideal.span {(StructureSheaf.toStalk (DualNumber ℂ)
                (σY (pullback.fst σY
                  (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom))
                  ((pullback.map σX (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom))
                    σY (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom))
                    f (𝟙 _) (𝟙 _) hf1 hf2) ξ)))).hom ε}) := by
          rw [← h1, h2, h3, hkeriY]
          exact Iff.rfl
        have hmapEq : Ideal.map (σY.stalkMap (pullback.fst σY
              (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom))
              ((pullback.map σX (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom))
                σY (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom))
                f (𝟙 _) (𝟙 _) hf1 hf2) ξ))).hom
            (Ideal.span {(StructureSheaf.toStalk (DualNumber ℂ)
              (σY (pullback.fst σY
                (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom))
                ((pullback.map σX (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom))
                  σY (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom))
                  f (𝟙 _) (𝟙 _) hf1 hf2) ξ)))).hom ε}) =
            Ideal.span {((σY.stalkMap (pullback.fst σY
                (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom))
                ((pullback.map σX (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom))
                  σY (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom))
                  f (𝟙 _) (𝟙 _) hf1 hf2) ξ))).hom
              ((StructureSheaf.toStalk (DualNumber ℂ)
                (σY (pullback.fst σY
                  (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom))
                  ((pullback.map σX (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom))
                    σY (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom))
                    f (𝟙 _) (𝟙 _) hf1 hf2) ξ)))).hom ε))} :=
          Ideal.map_span _ _ |>.trans (by rw [Set.image_singleton]; rfl)
        rw [← RingHom.mem_ker]
        constructor
        · intro hb
          have hb'' : b ∈ Ideal.span {((σY.stalkMap (pullback.fst σY
                (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom))
                ((pullback.map σX (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom))
                  σY (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom))
                  f (𝟙 _) (𝟙 _) hf1 hf2) ξ))).hom
              ((StructureSheaf.toStalk (DualNumber ℂ)
                (σY (pullback.fst σY
                  (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom))
                  ((pullback.map σX (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom))
                    σY (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom))
                    f (𝟙 _) (𝟙 _) hf1 hf2) ξ)))).hom ε))} :=
            hmapEq ▸ hmem.mp hb
          obtain ⟨m, hm⟩ := Ideal.mem_span_singleton.mp hb''
          refine ⟨m, ?_⟩
          rw [Algebra.smul_def, RingHom.algebraMap_toAlgebra]
          exact hm
        · rintro ⟨m, rfl⟩
          have hb'' : (ε : DualNumber ℂ) • m ∈
              Ideal.span {((σY.stalkMap (pullback.fst σY
                  (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom))
                  ((pullback.map σX (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom))
                    σY (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom))
                    f (𝟙 _) (𝟙 _) hf1 hf2) ξ))).hom
                ((StructureSheaf.toStalk (DualNumber ℂ)
                  (σY (pullback.fst σY
                    (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom))
                    ((pullback.map σX (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom))
                      σY (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom))
                      f (𝟙 _) (𝟙 _) hf1 hf2) ξ)))).hom ε))} :=
            Ideal.mem_span_singleton.mpr ⟨m, rfl⟩
          exact hmem.mpr (hmapEq.symm ▸ hb'')
      have hcomp : (pullback.map σX (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom))
            σY (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom))
            f (𝟙 _) (𝟙 _) hf1 hf2) ≫
          pullback.fst σY (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom)) =
        pullback.fst σX (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom)) ≫ f :=
        pullback.lift_fst _ _ _
      have hptY : pullback.fst σY
            (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom))
            ((pullback.map σX (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom))
              σY (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom))
              f (𝟙 _) (𝟙 _) hf1 hf2) ξ) =
          f (pullback.fst σX
            (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom)) ξ) :=
        congrFun (congrArg (fun g : (pullback σX
          (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom))) ⟶ Y => ⇑g)
          hcomp) ξ
      have hcompat : ∀ a' : Y.presheaf.stalk (pullback.fst σY
            (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom))
            ((pullback.map σX (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom))
              σY (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom))
              f (𝟙 _) (𝟙 _) hf1 hf2) ξ)),
          ((pullback.fst σX
            (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom))).stalkMap ξ).hom
            ((f.stalkMap (pullback.fst σX
              (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom)) ξ)).hom
              (((Y.presheaf.stalkCongr (Inseparable.of_eq hptY)).hom).hom a')) =
          ((pullback.map σX (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom))
            σY (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom))
            f (𝟙 _) (𝟙 _) hf1 hf2).stalkMap ξ).hom
            (((pullback.fst σY
              (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom))).stalkMap
              ((pullback.map σX (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom))
                σY (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom))
                f (𝟙 _) (𝟙 _) hf1 hf2) ξ)).hom a') := by
        intro a'
        have hs1 := Scheme.Hom.stalkMap_comp
          (pullback.map σX (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom))
            σY (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom))
            f (𝟙 _) (𝟙 _) hf1 hf2)
          (pullback.fst σY (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom))) ξ
        have hs2 := Scheme.Hom.stalkMap_comp
          (pullback.fst σX (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom))) f ξ
        have hc := Scheme.Hom.stalkMap_congr_hom
          ((pullback.map σX (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom))
            σY (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom))
            f (𝟙 _) (𝟙 _) hf1 hf2) ≫
            pullback.fst σY (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom)))
          (pullback.fst σX (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom)) ≫ f)
          hcomp ξ
        have h1 := congrFun (congrArg DFunLike.coe (congrArg CommRingCat.Hom.hom hs1)) a'
        have h2 := congrFun (congrArg DFunLike.coe (congrArg CommRingCat.Hom.hom hc)) a'
        have h3 := congrFun (congrArg DFunLike.coe (congrArg CommRingCat.Hom.hom hs2))
          (((Y.presheaf.stalkCongr (Inseparable.of_eq hptY)).hom).hom a')
        simp only [CommRingCat.hom_comp] at h1 h2 h3 ⊢
        exact h3.symm.trans (h2.symm.trans h1)
      haveI : IsIso (pullback.map σX (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom))
          σY (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom))
          f (𝟙 _) (𝟙 _) hf1 hf2) := inferInstance
      have hφbar : Function.Bijective
          (((pullback.map σX (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom))
            σY (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom))
            f (𝟙 _) (𝟙 _) hf1 hf2).stalkMap ξ).hom) :=
        ConcreteCategory.bijective_of_isIso _
      have hπYsurj : Function.Surjective
          (((pullback.fst σY
            (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom))).stalkMap
            ((pullback.map σX (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom))
              σY (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom))
              f (𝟙 _) (𝟙 _) hf1 hf2) ξ)).hom) :=
        SurjectiveOnStalks.stalkMap_surjective _ _
      have hCε : (((Y.presheaf.stalkCongr (Inseparable.of_eq hptY)).hom).hom
          (algebraMap (DualNumber ℂ) (Y.presheaf.stalk (pullback.fst σY
            (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom))
            ((pullback.map σX (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom))
              σY (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom))
              f (𝟙 _) (𝟙 _) hf1 hf2) ξ))) ε)) =
          algebraMap (DualNumber ℂ) (Y.presheaf.stalk (f (pullback.fst σX
            (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom)) ξ))) ε := by
        have hcc := congrFun (congrArg DFunLike.coe (congrArg CommRingCat.Hom.hom
          (Scheme.Hom.stalkMap_congr_point σY _ _ hptY)))
          ((StructureSheaf.toStalk (DualNumber ℂ)
            (σY (pullback.fst σY
              (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom))
              ((pullback.map σX (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom))
                σY (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom))
                f (𝟙 _) (𝟙 _) hf1 hf2) ξ)))).hom ε)
        have hcast : (((Spec (CommRingCat.of (DualNumber ℂ))).presheaf.stalkCongr
              (Inseparable.of_eq (congrArg (fun pt => σY pt) hptY))).hom).hom
            ((StructureSheaf.toStalk (DualNumber ℂ)
              (σY (pullback.fst σY
                (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom))
                ((pullback.map σX (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom))
                  σY (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom))
                  f (𝟙 _) (𝟙 _) hf1 hf2) ξ)))).hom ε) =
            (StructureSheaf.toStalk (DualNumber ℂ)
              (σY (f (pullback.fst σX
                (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom)) ξ)))).hom ε :=
          TopCat.Presheaf.germ_stalkSpecializes_apply _ trivial
            (Specializes.of_eq (congrArg (fun pt => σY pt) hptY).symm) _
        simp only [CommRingCat.hom_comp, RingHom.algebraMap_toAlgebra] at hcc ⊢
        exact hcc.trans (congrArg (fun t => ((σY.stalkMap (f (pullback.fst σX
          (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom)) ξ)))).hom t) hcast)
      have hsurj : ∀ b : X.presheaf.stalk (pullback.fst σX
            (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom)) ξ),
          ∃ a : Y.presheaf.stalk (f (pullback.fst σX
            (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom)) ξ)),
          ∃ m : X.presheaf.stalk (pullback.fst σX
            (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom)) ξ),
          b - (f.stalkMap (pullback.fst σX
            (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom)) ξ)).hom a =
            (ε : DualNumber ℂ) • m := by
        intro b
        obtain ⟨z, hz⟩ := hφbar.2 (((pullback.fst σX
          (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom))).stalkMap ξ).hom b)
        obtain ⟨a', ha'⟩ := hπYsurj z
        obtain ⟨m, hm⟩ := (hkerX (b - (f.stalkMap (pullback.fst σX
            (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom)) ξ)).hom
            (((Y.presheaf.stalkCongr (Inseparable.of_eq hptY)).hom).hom a'))).mp (by
          rw [map_sub, hcompat a', ha', hz, sub_self])
        exact ⟨((Y.presheaf.stalkCongr (Inseparable.of_eq hptY)).hom).hom a', m, hm⟩
      have hinj : ∀ a : Y.presheaf.stalk (f (pullback.fst σX
            (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom)) ξ)),
          (∃ m : X.presheaf.stalk (pullback.fst σX
            (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom)) ξ),
            (f.stalkMap (pullback.fst σX
              (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom)) ξ)).hom a =
              (ε : DualNumber ℂ) • m) →
          ∃ a₁ : Y.presheaf.stalk (f (pullback.fst σX
            (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom)) ξ)),
            a = (ε : DualNumber ℂ) • a₁ := by
        intro a ha
        obtain ⟨m, hm⟩ := ha
        have hπφa : ((pullback.fst σX
              (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom))).stalkMap ξ).hom
            ((f.stalkMap (pullback.fst σX
              (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom)) ξ)).hom a) = 0 := by
          rw [hm]
          exact (hkerX ((ε : DualNumber ℂ) • m)).mpr ⟨m, rfl⟩
        have haa' : (((Y.presheaf.stalkCongr (Inseparable.of_eq hptY)).hom).hom
            (((Y.presheaf.stalkCongr (Inseparable.of_eq hptY)).inv).hom a)) = a :=
          congrFun (congrArg DFunLike.coe (congrArg CommRingCat.Hom.hom
            (Iso.inv_hom_id (Y.presheaf.stalkCongr (Inseparable.of_eq hptY))))) a
        have hπY0 : ((pullback.fst σY
              (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom))).stalkMap
              ((pullback.map σX (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom))
                σY (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom))
                f (𝟙 _) (𝟙 _) hf1 hf2) ξ)).hom
            (((Y.presheaf.stalkCongr (Inseparable.of_eq hptY)).inv).hom a) = 0 := by
          apply hφbar.1
          rw [map_zero, ← hcompat (((Y.presheaf.stalkCongr (Inseparable.of_eq hptY)).inv).hom a), haa']
          exact hπφa
        obtain ⟨m', hm'⟩ := (hkerY (((Y.presheaf.stalkCongr (Inseparable.of_eq hptY)).inv).hom a)).mp hπY0
        refine ⟨((Y.presheaf.stalkCongr (Inseparable.of_eq hptY)).hom).hom m', ?_⟩
        rw [← haa', hm', Algebra.smul_def, Algebra.smul_def, map_mul, hCε]
      have hbij : Function.Bijective (f.stalkMap (pullback.fst σX
          (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom)) ξ)).hom :=
        dualNumberRingHom_bijective_of_bijective_mod_eps _ hφ hsurj hinj
      exact { out := ⟨CommRingCat.ofHom
        (RingEquiv.ofBijective (f.stalkMap (pullback.fst σX
          (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom)) ξ)).hom hbij).symm.toRingHom,
        by ext y
           exact (RingEquiv.ofBijective (f.stalkMap (pullback.fst σX
             (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom)) ξ)).hom hbij).left_inv y,
        by ext y
           exact (RingEquiv.ofBijective (f.stalkMap (pullback.fst σX
             (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom)) ξ)).hom hbij).right_inv y⟩ }
  · rw [TopCat.epi_iff_surjective]
    haveI := hredsurj
    haveI : IsClosedImmersion (Spec.map
        (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom)) :=
      Stacks.AlgebraicGeometry.isClosedImmersion_of_eq_specMap
        (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom)
        (fun c => ⟨TrivSqZeroExt.inl c, by simp⟩) rfl rfl _ (by simp)
    -- Surjectivity of the pullback projections: base change of `red`, whose
    -- surjectivity is `hredsurj` (every prime of the dual numbers is the kernel
    -- of `fstHom`, by `hker`).
    haveI : Surjective (pullback.fst σX
        (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom))) :=
      inferInstance
    haveI : Surjective (pullback.fst σY
        (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom))) :=
      inferInstance
    have hhomeoX := Stacks.AlgebraicGeometry.isHomeomorph_of_isClosedImmersion_of_surjective
      (pullback.fst σX (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom)))
    have hhomeoY := Stacks.AlgebraicGeometry.isHomeomorph_of_isClosedImmersion_of_surjective
      (pullback.fst σY (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom)))
    have hcomp : (pullback.fst σY
          (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom))).base ∘
          (pullback.map σX (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom))
            σY (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom))
            f (𝟙 _) (𝟙 _) (by rw [hf, Category.comp_id]) (by simp)).base =
        f.base ∘ (pullback.fst σX
            (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom))).base := by
      funext x
      have h : (pullback.map σX
            (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom)) σY
            (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom))
            f (𝟙 _) (𝟙 _) (by rw [hf, Category.comp_id]) (by simp)) ≫
            pullback.fst σY
              (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom)) =
          pullback.fst σX
            (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom)) ≫ f :=
        pullback.lift_fst _ _ _
      have h2 := congrArg (fun k => k x) h
      exact h2
    have hbX : Function.Bijective (pullback.fst σX
        (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom))).base :=
      hhomeoX.bijective
    have hbY : Function.Bijective (pullback.fst σY
        (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom))).base :=
      hhomeoY.bijective
    have hbf : Function.Bijective (pullback.map σX
        (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom)) σY
        (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom))
        f (𝟙 _) (𝟙 _) (by rw [hf, Category.comp_id]) (by simp)).base :=
      CategoryTheory.ConcreteCategory.bijective_of_isIso _
    have hsurjcomp : Function.Surjective (f.base ∘ (pullback.fst σX
          (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom))).base) :=
      hcomp ▸ (hbY.comp hbf).2
    exact Function.Surjective.of_comp hsurjcomp

end HodgeAtoms
