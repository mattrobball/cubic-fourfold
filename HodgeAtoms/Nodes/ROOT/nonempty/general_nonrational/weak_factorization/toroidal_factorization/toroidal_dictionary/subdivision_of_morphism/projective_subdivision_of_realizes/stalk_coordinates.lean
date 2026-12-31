module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.Basic.Complex.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Mathlib.RingTheory.Valuation.Basic
public import TauCeti.AlgebraicGeometry.IdealSheaf.Stalk
public import TauCeti.AlgebraicGeometry.IdealSheaf.OfIdealTop
import Mathlib.RingTheory.TensorProduct.Quotient
import Mathlib.RingTheory.Smooth.StandardSmoothCotangent
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Other.AlgebraicGeometry.Smooth.RegularLocal
import Hironaka.Scheme.BlowUp.AffineBlowUp.Universal.Membership
import Hironaka.Algebra.Local.Regular
import StacksFrontier.AlgebraicGeometry.F6Rank89.IdealSheafStalk
import Hironaka.Resolution.Algebraic.Kol07.Thm35.Disjoin.Reduced
import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal
import TauCeti.AlgebraicGeometry.Scheme.LocalSpectrum

/-!
# Coordinates on the local ring of a smooth variety

Facts about the local ring at a point of a smooth complex variety with a smooth map to affine space
near that point.
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TensorProduct
open MvPolynomial (X C)
open IsLocalRing (maximalIdeal closedPoint)

local notation "𝐒" => Spec (CommRingCat.of ℂ)

namespace HodgeAtoms

/-- The quotient of a polynomial ring by some of the variables is smooth. -/
private theorem smooth_quotient_span_X (ι : Type) [Finite ι] (S : Set ι) :
    Algebra.Smooth ℂ (MvPolynomial ι ℂ ⧸ Ideal.span ((fun i => (X i : MvPolynomial ι ℂ)) '' S)) := by
  classical
  let f : MvPolynomial ι ℂ →ₐ[ℂ] MvPolynomial ↥(Sᶜ) ℂ :=
    MvPolynomial.aeval fun i => if h : i ∈ S then 0 else X ⟨i, h⟩
  have hfX (i : ι) : f (X i) = if h : i ∈ S then 0 else X ⟨i, h⟩ := MvPolynomial.aeval_X _ _
  have hsec (q : MvPolynomial ↥(Sᶜ) ℂ) : f (MvPolynomial.rename Subtype.val q) = q := by
    have : f.comp (MvPolynomial.rename Subtype.val) = AlgHom.id ℂ _ := by
      refine MvPolynomial.algHom_ext fun i => ?_
      rw [AlgHom.comp_apply, MvPolynomial.rename_X, hfX, dite_eq_right i.2, AlgHom.id_apply]
    exact DFunLike.congr_fun this q
  have hsub (p : MvPolynomial ι ℂ) : p - MvPolynomial.rename Subtype.val (f p) ∈
      Ideal.span ((fun i => (X i : MvPolynomial ι ℂ)) '' S) := by
    induction p using MvPolynomial.induction_on with
    | C a =>
      have : f (C a) = C a := by
        rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, MvPolynomial.algebraMap_eq]
      rw [this, MvPolynomial.rename_C, sub_self]
      exact zero_mem _
    | add p q hp hq =>
      rw [map_add, map_add, add_sub_add_comm]
      exact add_mem hp hq
    | mul_X p i hp =>
      rw [map_mul, map_mul, hfX]
      by_cases h : i ∈ S
      · rw [dite_eq_left h, map_zero, mul_zero, sub_zero]
        exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, h, rfl⟩)
      · rw [dite_eq_right h, MvPolynomial.rename_X, ← sub_mul]
        exact Ideal.mul_mem_right _ _ hp
  have hker : RingHom.ker f = Ideal.span ((fun i => (X i : MvPolynomial ι ℂ)) '' S) := by
    refine le_antisymm (fun p hp => ?_) (Ideal.span_le.2 ?_)
    · have := hsub p
      rwa [RingHom.mem_ker.1 hp, map_zero, sub_zero] at this
    · rintro _ ⟨i, hi, rfl⟩
      change f (X i) = 0
      rw [hfX, dite_eq_left hi]
  have hsurj : Function.Surjective f := fun q => ⟨_, hsec q⟩
  exact Algebra.Smooth.of_equiv ((Ideal.quotientKerAlgEquivOfSurjective hsurj).symm.trans
    (Ideal.quotientEquivAlgOfEq ℂ hker))

/-- If `O` is an open subscheme of `W` smooth over an affine space and `z` a point of `O`, then the
local ring of `W` at `z` is flat over the polynomial ring, and every set of coordinates vanishing
at `z` generates a prime ideal. -/
@[blueprint "HodgeAtoms.exists_flat_stalk_of_smooth_chart"]
theorem exists_flat_stalk_of_smooth_chart {W : Scheme.{0}} (O : W.Opens) (ι : Type) [Finite ι]
    (b : O.toScheme ⟶ 𝔸(ι; 𝐒)) [Smooth b] (z : W) (hz : z ∈ O) :
    ∃ (φ : MvPolynomial ι ℂ →+* W.presheaf.stalk z)
      (jO : Spec (W.presheaf.stalk z) ⟶ O.toScheme),
      φ.Flat ∧ jO ≫ O.ι = W.fromSpecStalk z ∧
      jO ≫ b = Spec.map (CommRingCat.ofHom φ) ≫ (AffineSpace.SpecIso ι (.of ℂ)).inv ∧
      ((∀ i, φ (X i) ∈ maximalIdeal (W.presheaf.stalk z)) → ∀ S : Set ι,
        ((Ideal.span ((fun i => (X i : MvPolynomial ι ℂ)) '' S)).map φ).IsPrime) := by
  have hrange : Set.range (W.fromSpecStalk z) ⊆ Set.range O.ι := by
    rw [Scheme.range_fromSpecStalk, Scheme.Opens.range_ι]
    exact fun y hy => hy.mem_open O.isOpen hz
  let jO := IsOpenImmersion.lift O.ι (W.fromSpecStalk z) hrange
  have hjO : jO ≫ O.ι = W.fromSpecStalk z := IsOpenImmersion.lift_fac _ _ _
  have hflat : Flat jO := by
    have h1 : IsPullback (𝟙 _) jO (jO ≫ O.ι) O.ι :=
      (IsPullback.of_horiz_isIso (fst := 𝟙 _) (snd := jO) (f := jO) (g := 𝟙 _)
        ⟨by simp⟩).paste_vert (IsPullback.of_horiz_isIso_mono
          (fst := 𝟙 _) (snd := 𝟙 _) (f := O.ι) (g := O.ι) ⟨rfl⟩) |>.of_iso (Iso.refl _)
        (Iso.refl _) (Iso.refl _) (Iso.refl _) (by simp) (by simp) (by simp) (by simp)
    have h2 : Flat (jO ≫ O.ι) := by
      rw [hjO]
      infer_instance
    exact MorphismProperty.of_isPullback (P := @Flat) h1 h2
  let g : Spec (W.presheaf.stalk z) ⟶ Spec (.of (MvPolynomial ι ℂ)) :=
    jO ≫ b ≫ (AffineSpace.SpecIso ι (.of ℂ)).hom
  let φ : MvPolynomial ι ℂ →+* W.presheaf.stalk z := (Spec.preimage g).hom
  have hφ : Spec.map (CommRingCat.ofHom φ) = g := Spec.map_preimage g
  have hφflat : φ.Flat := by
    have : Flat g := by
      unfold g
      infer_instance
    rw [← hφ] at this
    exact (HasRingHomProperty.Spec_iff (P := @Flat)).1 this
  refine ⟨φ, jO, hφflat, hjO, ?_, fun hm S => ?_⟩
  · rw [hφ]
    simp [g]
  · let J : Ideal (MvPolynomial ι ℂ) := Ideal.span ((fun i => (X i : MvPolynomial ι ℂ)) '' S)
    let R := W.presheaf.stalk z
    let : Algebra (MvPolynomial ι ℂ) R := φ.toAlgebra
    let I : Ideal R := J.map (algebraMap (MvPolynomial ι ℂ) R)
    change I.IsPrime
    have hI : I ≤ maximalIdeal R := by
      refine Ideal.map_le_iff_le_comap.2 (Ideal.span_le.2 ?_)
      rintro _ ⟨i, -, rfl⟩
      exact hm i
    have : Nontrivial (R ⧸ I) :=
      Ideal.Quotient.nontrivial_iff.2
        fun h => (IsLocalRing.maximalIdeal.isMaximal R).ne_top (top_unique (h ▸ hI))
    have : IsLocalRing (R ⧸ I) :=
      IsLocalRing.of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
    let A := MvPolynomial ι ℂ ⧸ J
    let T := R ⊗[MvPolynomial ι ℂ] A
    let e : (R ⧸ I) ≃+* T :=
      (Algebra.TensorProduct.quotIdealMapEquivTensorQuot (A := MvPolynomial ι ℂ) R J).toRingEquiv
    have : Nontrivial T := e.symm.toEquiv.nontrivial
    have : IsLocalRing T := e.isLocalRing
    let i : Spec (.of A) ⟶ Spec (.of (MvPolynomial ι ℂ)) :=
      Spec.map (CommRingCat.ofHom (algebraMap (MvPolynomial ι ℂ) A))
    let β : O.toScheme ⟶ Spec (.of (MvPolynomial ι ℂ)) := b ≫ (AffineSpace.SpecIso ι (.of ℂ)).hom
    let ρ := pullbackSpecIso (MvPolynomial ι ℂ) R A
    have hg : Spec.map (CommRingCat.ofHom (algebraMap (MvPolynomial ι ℂ) R)) = jO ≫ β := hφ
    have big : IsPullback (ρ.inv ≫ pullback.snd _ _) (ρ.inv ≫ pullback.fst _ _) i (jO ≫ β) :=
      (IsPullback.of_hasPullback
        (Spec.map (CommRingCat.ofHom (algebraMap (MvPolynomial ι ℂ) R))) i).flip.of_iso ρ
        (Iso.refl _) (Iso.refl _) (Iso.refl _)
        (by rw [Iso.refl_hom, Category.comp_id, Iso.hom_inv_id_assoc])
        (by rw [Iso.refl_hom, Category.comp_id, Iso.hom_inv_id_assoc])
        (by rw [Iso.refl_hom, Iso.refl_hom, Category.comp_id, Category.id_comp])
        (by rw [Iso.refl_hom, Iso.refl_hom, Category.comp_id, Category.id_comp]; exact hg)
    have right : IsPullback (pullback.snd β i) (pullback.fst β i) i β :=
      (IsPullback.of_hasPullback β i).flip
    let m : Spec (.of T) ⟶ pullback β i :=
      pullback.lift (ρ.inv ≫ pullback.fst _ _ ≫ jO) (ρ.inv ≫ pullback.snd _ _) (by
        have := big.w
        simp only [Category.assoc] at this ⊢
        exact this.symm)
    have left : IsPullback m (ρ.inv ≫ pullback.fst _ _) (pullback.fst β i) jO := by
      refine IsPullback.of_right (h₁₂ := pullback.snd β i) (v₁₃ := i) (h₂₂ := β) ?_ ?_ right
      · rw [show m ≫ pullback.snd β i = ρ.inv ≫ pullback.snd _ _ from pullback.lift_snd _ _ _]
        exact big
      · rw [show m ≫ pullback.fst β i = ρ.inv ≫ pullback.fst _ _ ≫ jO from pullback.lift_fst _ _ _,
          Category.assoc]
    have : Flat m := MorphismProperty.of_isPullback (P := @Flat) left.flip hflat
    have : IsPreimmersion jO := by
      have : IsPreimmersion (jO ≫ O.ι) := by
        rw [hjO]
        infer_instance
      exact IsPreimmersion.of_comp jO O.ι
    have : IsPreimmersion m := MorphismProperty.of_isPullback (P := @IsPreimmersion) left.flip this
    have hsm : Algebra.Smooth ℂ A := smooth_quotient_span_X ι S
    have : Smooth (Spec.map (CommRingCat.ofHom (algebraMap ℂ A))) := by
      rw [HasRingHomProperty.Spec_iff (P := @Smooth)]
      exact RingHom.smooth_algebraMap.2 hsm
    have : Smooth β := by
      unfold β
      infer_instance
    have : Smooth (pullback.snd β i) :=
      MorphismProperty.of_isPullback (P := @Smooth) (IsPullback.of_hasPullback β i) this
    let x : Spec (.of T) := closedPoint T
    have : Smooth (pullback.snd β i ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ A))) :=
      inferInstance
    have hreg : IsRegularLocalRing ((pullback β i).presheaf.stalk (m x)) :=
      Smooth.isRegularLocalRing_stalk_complex
        (f := pullback.snd β i ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ A))) (m x)
    have : IsIso (m.stalkMap x) := Stacks.AlgebraicGeometry.isIso_stalkMap_of_flat_preimmersion m x
    have : IsDomain ((pullback β i).presheaf.stalk (m x)) :=
      IsLocalRing.isDomain_of_isRegularLocalRing _
    have : IsDomain ((Spec (.of T)).presheaf.stalk x) :=
      (asIso (m.stalkMap x)).commRingCatIsoToRingEquiv.symm.toMulEquiv.isDomain
    have : IsDomain (Localization.AtPrime x.asIdeal) :=
      (Spec.stalkIso (.of T) x).commRingCatIsoToRingEquiv.symm.toMulEquiv.isDomain
    have hunits : ∀ y ∈ x.asIdeal.primeCompl, IsUnit y := fun y hy =>
      IsLocalRing.notMem_maximalIdeal.1 hy
    have : IsDomain T :=
      (IsLocalization.atUnits T x.asIdeal.primeCompl
        (S := Localization.AtPrime x.asIdeal) hunits).injective.isDomain _
    have : IsDomain (R ⧸ I) := e.toMulEquiv.isDomain T
    exact (Ideal.Quotient.isDomain_iff_prime I).1 this

/-- The pullback of an ideal sheaf to the spectrum of a local ring is its stalk. -/
@[blueprint "HodgeAtoms.comap_fromSpecStalk_eq_ofIdealTop_stalkIdeal"]
theorem comap_fromSpecStalk_eq_ofIdealTop_stalkIdeal {W : Scheme.{0}} (I : W.IdealSheafData)
    (z : W) : I.comap (W.fromSpecStalk z) =
      Scheme.IdealSheafData.ofIdealTop
        ((I.stalkIdeal z).map (Scheme.ΓSpecIso (W.presheaf.stalk z)).inv.hom) := by
  refine Scheme.IdealSheafData.ext_of_isAffine ?_
  rw [Scheme.IdealSheafData.ideal_comap_fromSpecStalk_top, ofIdealTop_ideal_top]

/-- A generization of `z` lies in the support of an ideal sheaf exactly when the prime of the local
ring at `z` that names it contains the stalk of the ideal sheaf. -/
@[blueprint "HodgeAtoms.fromSpecStalk_mem_support_iff"]
theorem fromSpecStalk_mem_support_iff {W : Scheme.{0}} (I : W.IdealSheafData) (z : W)
    (q : PrimeSpectrum (W.presheaf.stalk z)) :
    W.fromSpecStalk z q ∈ I.support ↔ I.stalkIdeal z ≤ q.asIdeal := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hzU, -⟩ :=
    W.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ z) isOpen_univ
  have hfac : W.fromSpecStalk z = Spec.map (W.presheaf.germ U z hzU) ≫ hU.fromSpec :=
    (hU.fromSpecStalk_eq_fromSpecStalk hzU).symm
  let q' : PrimeSpectrum Γ(W, U) := PrimeSpectrum.comap (W.presheaf.germ U z hzU).hom q
  have hq' : W.fromSpecStalk z q = hU.fromSpec q' := by
    rw [hfac]
    rfl
  have hqU : hU.fromSpec q' ∈ U := by
    have : hU.fromSpec q' ∈ Set.range hU.fromSpec := ⟨q', rfl⟩
    rwa [hU.range_fromSpec] at this
  have hz : hU.fromSpec q' ∈ W.zeroLocus (U := U) (I.ideal ⟨U, hU⟩) ↔
      q' ∈ PrimeSpectrum.zeroLocus (I.ideal ⟨U, hU⟩) := by
    rw [← hU.fromSpec_preimage_zeroLocus]
    rfl
  rw [hq', Scheme.IdealSheafData.mem_support_iff_of_mem (U := ⟨U, hU⟩) hqU, hz,
    I.stalkIdeal_eq_map ⟨U, hU⟩ z hzU, Ideal.map_le_iff_le_comap]
  rfl

/-- If the points of a closed set `D` in the local scheme at `z` are those of the zero locus of a
prime element `x`, then the stalk at `z` of the ideal of `D` is generated by `x`. -/
@[blueprint "HodgeAtoms.stalkIdeal_vanishingIdeal_eq_span_of_forall_mem_iff"]
theorem stalkIdeal_vanishingIdeal_eq_span_of_forall_mem_iff {W : Scheme.{0}}
    (D : TopologicalSpace.Closeds W) (z : W) (x : W.presheaf.stalk z)
    (hprime : (Ideal.span {x}).IsPrime)
    (h : ∀ p : PrimeSpectrum (W.presheaf.stalk z), x ∈ p.asIdeal ↔ W.fromSpecStalk z p ∈ D) :
    (Scheme.IdealSheafData.vanishingIdeal D).stalkIdeal z = Ideal.span {x} := by
  let I := Scheme.IdealSheafData.vanishingIdeal D
  have hrad : I.radical = I := by
    rw [← Scheme.IdealSheafData.vanishingIdeal_support, Scheme.IdealSheafData.support_vanishingIdeal]
  have hPrad : (I.stalkIdeal z).radical = I.stalkIdeal z := by
    rw [← Hironaka.Sequence.stalkIdeal_radical, hrad]
  have hmem (q : PrimeSpectrum (W.presheaf.stalk z)) :
      W.fromSpecStalk z q ∈ D ↔ I.stalkIdeal z ≤ q.asIdeal := by
    rw [← fromSpecStalk_mem_support_iff, Scheme.IdealSheafData.support_vanishingIdeal]
  have hzero : PrimeSpectrum.zeroLocus (I.stalkIdeal z : Set (W.presheaf.stalk z)) =
      PrimeSpectrum.zeroLocus (Ideal.span {x} : Set (W.presheaf.stalk z)) := by
    ext q
    rw [PrimeSpectrum.mem_zeroLocus, PrimeSpectrum.mem_zeroLocus, SetLike.coe_subset_coe,
      SetLike.coe_subset_coe, Ideal.span_singleton_le_iff_mem, ← hmem, ← h]
  rw [PrimeSpectrum.zeroLocus_eq_iff, hPrad, hprime.radical] at hzero
  exact hzero

/-- The ideal generated by the products of powers of prime ideals of weight at least `n`, when the
ideals of positive weight are generated by coordinates, is the image of a monomial ideal. -/
@[blueprint "HodgeAtoms.iSup_prod_pow_eq_map_monomial"]
theorem iSup_prod_pow_eq_map_monomial {κ k R : Type*} [CommRing k] [CommRing R] (S : Set κ)
    (φ : MvPolynomial S k →+* R) (P : κ → Ideal R)
    (hP : ∀ r : S, P r.1 = Ideal.span {φ (X r)}) (u : κ → ℕ) (hu : ∀ r ∉ S, u r = 0) (n : ℕ) :
    (⨆ (a : κ →₀ ℕ) (_ : n ≤ Finsupp.weight u a), ∏ r ∈ a.support, P r ^ a r) =
      (Ideal.span ((fun a => MvPolynomial.monomial a (1 : k)) ''
        {a : S →₀ ℕ | n ≤ Finsupp.weight (fun r : S => u r.1) a})).map φ := by
  classical
  have hmon (a : S →₀ ℕ) : φ (MvPolynomial.monomial a 1) =
      ∏ r ∈ a.support, φ (X r) ^ a r := by
    rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod, map_prod]
    simp only [map_pow]
  have hprod (a : S →₀ ℕ) : ∏ r ∈ (a.mapDomain Subtype.val).support,
      P r ^ (a.mapDomain Subtype.val) r = Ideal.span {φ (MvPolynomial.monomial a 1)} := by
    change (a.mapDomain Subtype.val).prod (fun r e => P r ^ e) = _
    rw [Finsupp.prod_mapDomain_index_inj Subtype.val_injective, hmon, ← Ideal.prod_span_singleton,
      Finsupp.prod]
    refine Finset.prod_congr rfl fun r _ => ?_
    rw [hP, Ideal.span_singleton_pow]
  have hweight (a : S →₀ ℕ) : Finsupp.weight u (a.mapDomain Subtype.val) =
      Finsupp.weight (fun r : S => u r.1) a := by
    rw [Finsupp.weight_apply, Finsupp.weight_apply,
      Finsupp.sum_mapDomain_index_inj Subtype.val_injective]
  rw [Ideal.map_span]
  refine le_antisymm (iSup₂_le fun a ha => ?_) (Ideal.span_le.2 ?_)
  · let a' : S →₀ ℕ := a.comapDomain Subtype.val Subtype.val_injective.injOn
    have hle : ∏ r ∈ a.support, P r ^ a r ≤
        ∏ r ∈ (a'.mapDomain Subtype.val).support, P r ^ (a'.mapDomain Subtype.val) r := by
      have happ (r : κ) (hr : r ∈ S) : (a'.mapDomain Subtype.val) r = a r := by
        exact Finsupp.mapDomain_apply_of_injective (M := ℕ) Subtype.val_injective a' ⟨r, hr⟩
      have hsupp : (a'.mapDomain Subtype.val).support ⊆ a.support := by
        intro r hr
        obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hr)
        rw [Finsupp.mem_support_iff] at hs ⊢
        simpa [a'] using hs
      have heq : ∏ r ∈ (a'.mapDomain Subtype.val).support, P r ^ (a'.mapDomain Subtype.val) r =
          ∏ r ∈ (a'.mapDomain Subtype.val).support, P r ^ a r := by
        refine Finset.prod_congr rfl fun r hr => ?_
        obtain ⟨s, -, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hr)
        rw [happ s.1 s.2]
      rw [heq, ← Finset.prod_sdiff hsupp]
      exact Ideal.mul_le_right
    refine hle.trans ?_
    rw [hprod]
    refine Ideal.span_mono (Set.singleton_subset_iff.2 ⟨_, ⟨a', ?_, rfl⟩, rfl⟩)
    refine ha.trans (le_of_eq ?_)
    rw [← hweight, Finsupp.weight_apply, Finsupp.weight_apply]
    refine (Finsupp.sum_of_support_subset a (s := a.support) subset_rfl
      (fun r c => c • u r) fun r _ => zero_smul ℕ _).trans
        ((Finsupp.sum_of_support_subset (a'.mapDomain Subtype.val) (s := a.support) ?_
          (fun r c => c • u r) fun r _ => zero_smul ℕ _).trans
          (Finset.sum_congr rfl fun r _ => ?_)).symm
    · intro r hr
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hr)
      rw [Finsupp.mem_support_iff] at hs ⊢
      simpa [a'] using hs
    · by_cases hr : r ∈ S
      · rw [show (a'.mapDomain Subtype.val) r = a' ⟨r, hr⟩ from
          Finsupp.mapDomain_apply_of_injective (M := ℕ) Subtype.val_injective a' ⟨r, hr⟩]
        rfl
      · simp only [hu r hr, smul_zero]
  · rintro _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    refine le_iSup₂_of_le (f := fun (a : κ →₀ ℕ) (_ : n ≤ Finsupp.weight u a) =>
      ∏ r ∈ a.support, P r ^ a r) (a.mapDomain Subtype.val) (ha.trans_eq (hweight a).symm) ?_
      (Ideal.mem_span_singleton_self _)
    exact (hprod a).ge

/-- Containment in an ideal of a valuation filtration can be checked in a localization at a prime
containing the first step of the filtration. -/
@[blueprint "HodgeAtoms.map_le_map_iff_of_addValuation"]
theorem map_le_map_iff_of_addValuation {R T : Type*} [CommRing R] [CommRing T] [Algebra R T]
    (p : Ideal R) [p.IsPrime] [IsLocalization.AtPrime T p] (F : ℕ → Ideal R)
    (v : AddValuation R ℕ∞) (hv : ∀ (n : ℕ) (g : R), (n : ℕ∞) ≤ v g ↔ g ∈ F n) (hF : F 1 ≤ p)
    (I : Ideal R) (n : ℕ) : I.map (algebraMap R T) ≤ (F n).map (algebraMap R T) ↔ I ≤ F n := by
  refine ⟨fun h g hg => ?_, fun h => Ideal.map_mono h⟩
  obtain ⟨s, hs, hsg⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff p.primeCompl T
    (F n) g).1 (h (Ideal.mem_map_of_mem _ hg))
  have hvs : v s = 0 := by
    by_contra h0
    exact hs (hF ((hv 1 s).1 (by exact_mod_cast Order.one_le_iff_pos.2 (pos_iff_ne_zero.2 h0))))
  have := (hv n _).2 hsg
  rw [v.map_mul, hvs, zero_add] at this
  exact (hv n g).1 this

end HodgeAtoms
