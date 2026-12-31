module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
public import Mathlib.AlgebraicGeometry.Restrict
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import TauCeti.AlgebraicGeometry.Fibers.Finite
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.FiniteStability
import Mathlib.RingTheory.RingHom.FiniteType
import Mathlib.RingTheory.RingHom.Finite
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.RingTheory.Spectrum.Prime.TensorProduct
import Mathlib.RingTheory.SurjectiveOnStalks
import Mathlib.RingTheory.QuasiFinite.Basic

public section

open CategoryTheory AlgebraicGeometry Polynomial

open scoped TensorProduct

namespace HodgeAtoms.Stack

universe u

section AwayIntegral

attribute [local instance] Algebra.TensorProduct.rightAlgebra

variable {A B : Type u} [CommRing A] [IsDomain A] [CommRing B] [Algebra A B]

/-- An element of an algebra over a domain which becomes integral over the fraction field is
integral over the source of `Localization.awayMap` at some nonzero element. -/
private lemma exists_isIntegral_away_of_isIntegral_fractionRing (b : B)
    (hb : _root_.IsIntegral (FractionRing A)
      (b ⊗ₜ[A] (1 : FractionRing A))) :
    ∃ r : A, r ≠ 0 ∧
      (Localization.awayMap (algebraMap A B) r).IsIntegralElem
        (algebraMap B (Localization.Away (algebraMap A B r)) b) := by
  classical
  let BK := TensorProduct A B (FractionRing A)
  obtain ⟨p, hpmonic, hp0⟩ := hb
  let q : A[X] := IsLocalization.integerNormalization (nonZeroDivisors A) p
  have hq0 : aeval (b ⊗ₜ[A] (1 : FractionRing A)) q = 0 :=
    IsLocalization.integerNormalization_aeval_eq_zero (nonZeroDivisors A) p hp0
  have hbt : algebraMap B BK b = b ⊗ₜ[A] (1 : FractionRing A) := by
    simp [BK]
  have hcomm : aeval (b ⊗ₜ[A] (1 : FractionRing A)) q = algebraMap B BK (aeval b q) := by
    induction q using Polynomial.induction_on' with
    | add f g hf hg => simp [hf, hg]
    | monomial n c =>
        simp only [aeval_monomial, map_mul, map_pow, hbt]
        exact (IsScalarTower.algebraMap_apply A B BK c).symm ▸ rfl
  have hmap : algebraMap B BK (aeval b q) = 0 := hcomm.symm.trans hq0
  have hloc : IsLocalization (Algebra.algebraMapSubmonoid B (nonZeroDivisors A)) BK :=
    inferInstance
  obtain ⟨m, hm⟩ :=
    (IsLocalization.map_eq_zero_iff (M := Algebra.algebraMapSubmonoid B (nonZeroDivisors A))
      (S := BK) (aeval b q)).mp hmap
  obtain ⟨a, ha, haeq⟩ := Submonoid.mem_map.mp m.property
  have ha0 : a ≠ 0 := nonZeroDivisors.ne_zero ha
  have hkill : (algebraMap A B a) * aeval b q = 0 := by
    simpa [haeq] using hm
  have hlead : q.leadingCoeff ≠ 0 := by
    have hcoeff : q.coeff p.natDegree ≠ 0 := by
      intro hzero
      have hpc : p.coeff p.natDegree = 0 :=
        (IsFractionRing.coeff_integerNormalization_eq_zero_iff p p.natDegree).mp hzero
      rw [← leadingCoeff, hpmonic.leadingCoeff] at hpc
      exact one_ne_zero hpc
    have hdeg_le : q.natDegree ≤ p.natDegree := by
      rw [natDegree_le_iff_coeff_eq_zero]
      intro n hn
      have hpz : p.coeff n = 0 := coeff_eq_zero_of_natDegree_lt hn
      exact (IsFractionRing.coeff_integerNormalization_eq_zero_iff p n).mpr hpz
    have hdeg_ge : p.natDegree ≤ q.natDegree := le_natDegree_of_ne_zero hcoeff
    have hdeg : q.natDegree = p.natDegree := le_antisymm hdeg_le hdeg_ge
    rw [leadingCoeff, hdeg]
    exact hcoeff
  let r := a * q.leadingCoeff
  have hr0 : r ≠ 0 := mul_ne_zero ha0 hlead
  let S := Localization.Away r
  let Br := Localization.Away (algebraMap A B r)
  let φ : S →+* Br := Localization.awayMap (algebraMap A B) r
  let br : Br := algebraMap B Br b
  have hrUnit : IsUnit (algebraMap A Br r) := by
    rw [IsScalarTower.algebraMap_apply A B Br]
    exact IsLocalization.Away.algebraMap_isUnit (algebraMap A B r)
  have haUnit : IsUnit (algebraMap A Br a) := by
    have hr_eq : algebraMap A Br r =
        algebraMap A Br a * algebraMap A Br q.leadingCoeff := by simp [r, map_mul]
    rw [hr_eq] at hrUnit
    exact isUnit_of_mul_isUnit_left hrUnit
  let qS : S[X] := q.map (algebraMap A S)
  have hu : IsUnit qS.leadingCoeff := by
    have himg : algebraMap A S q.leadingCoeff ≠ 0 :=
      IsLocalization.to_map_ne_zero_of_mem_nonZeroDivisors S
        (powers_le_nonZeroDivisors_of_noZeroDivisors hr0)
        (mem_nonZeroDivisors_of_ne_zero hlead)
    rw [leadingCoeff_map_of_leadingCoeff_ne_zero (algebraMap A S) himg]
    have hrS : IsUnit (algebraMap A S r) := IsLocalization.Away.algebraMap_isUnit r
    have hr_eq : algebraMap A S r =
        algebraMap A S a * algebraMap A S q.leadingCoeff := by simp [r, map_mul]
    rw [hr_eq] at hrS
    exact isUnit_of_mul_isUnit_right hrS
  have hqSe : eval₂ φ br qS = 0 := by
    have hfac : φ.comp (algebraMap A S) = algebraMap A Br := by
      ext x
      simp only [RingHom.comp_apply, φ]
      unfold Localization.awayMap IsLocalization.Away.map
      simp [IsLocalization.map_eq, IsScalarTower.algebraMap_apply A B Br, Br]
    have heval : eval₂ φ br qS = algebraMap B Br (aeval b q) := by
      have hqS : qS = q.map (algebraMap A S) := rfl
      rw [hqS, eval₂_map (algebraMap A S) φ br, hfac, ← aeval_def]
      simpa [br, IsScalarTower.toAlgHom_apply] using
        aeval_algHom_apply (IsScalarTower.toAlgHom A B Br) b q
    rw [heval]
    have hmul : algebraMap A Br a * algebraMap B Br (aeval b q) = 0 := by
      rw [IsScalarTower.algebraMap_apply A B Br, ← map_mul, hkill, map_zero]
    exact (haUnit.mul_right_eq_zero).mp hmul
  refine ⟨r, hr0, C (Units.val (hu.unit⁻¹)) * qS, ?_, ?_⟩
  · rw [Monic.def, leadingCoeff_C_mul_of_isUnit (hu.unit⁻¹).isUnit]
    exact hu.val_inv_mul
  · rw [eval₂_mul, eval₂_C, hqSe, mul_zero]

omit [IsDomain A] in
/-- Integrality after inverting `r` survives inverting `r * s`. -/
private lemma isIntegralElem_awayMap_mul {r s : A} {b : B}
    (h : (Localization.awayMap (algebraMap A B) r).IsIntegralElem
      (algebraMap B (Localization.Away (algebraMap A B r)) b)) :
    (Localization.awayMap (algebraMap A B) (r * s)).IsIntegralElem
      (algebraMap B (Localization.Away (algebraMap A B (r * s))) b) := by
  obtain ⟨p, hp, hp0⟩ := h
  let Ar := Localization.Away r
  let Ars := Localization.Away (r * s)
  let Br := Localization.Away (algebraMap A B r)
  let Brs := Localization.Away (algebraMap A B (r * s))
  have hrA : IsUnit ((algebraMap A Ars) r) :=
    IsLocalization.Away.isUnit_of_dvd (x := r * s) (S := Ars) (Dvd.intro s rfl)
  have hrB : IsUnit ((algebraMap B Brs) (algebraMap A B r)) :=
    IsLocalization.Away.isUnit_of_dvd (x := algebraMap A B (r * s)) (S := Brs)
      (Dvd.intro (algebraMap A B s) (by simp [map_mul]))
  let ψA : Ar →+* Ars := IsLocalization.Away.lift (S := Ar) (g := algebraMap A Ars) r hrA
  let ψB : Br →+* Brs :=
    IsLocalization.Away.lift (S := Br) (g := algebraMap B Brs) (algebraMap A B r) hrB
  have hcomp : ψB.comp (Localization.awayMap (algebraMap A B) r) =
      (Localization.awayMap (algebraMap A B) (r * s)).comp ψA := by
    apply IsLocalization.ringHom_ext (Submonoid.powers r)
    ext x
    change ψB ((Localization.awayMap (algebraMap A B) r) (algebraMap A Ar x)) =
      (Localization.awayMap (algebraMap A B) (r * s)) (ψA (algebraMap A Ar x))
    rw [IsLocalization.Away.lift_eq (S := Ar) r hrA]
    have hmapA : (Localization.awayMap (algebraMap A B) r) (algebraMap A Ar x) =
        algebraMap B Br (algebraMap A B x) := by
      unfold Localization.awayMap IsLocalization.Away.map
      rw [IsLocalization.map_eq]
    have hmapAs : (Localization.awayMap (algebraMap A B) (r * s)) (algebraMap A Ars x) =
        algebraMap B Brs (algebraMap A B x) := by
      unfold Localization.awayMap IsLocalization.Away.map
      rw [IsLocalization.map_eq]
    rw [hmapA, IsLocalization.Away.lift_eq, hmapAs]
  refine ⟨p.map ψA, hp.map ψA, ?_⟩
  have hbmap : ψB (algebraMap B Br b) = algebraMap B Brs b := by
    simp [ψB, IsLocalization.Away.lift_eq]
  rw [eval₂_map, ← hcomp, ← hbmap, ← hom_eval₂, hp0, map_zero]

/-- A finite-type algebra over a domain, finite over the fraction field, is finite after
inverting one nonzero element. -/
private lemma exists_finite_awayMap_of_moduleFinite_fractionRing
    [Algebra.FiniteType A B]
    [Module.Finite (FractionRing A) (TensorProduct A B (FractionRing A))] :
    ∃ r : A, r ≠ 0 ∧ (Localization.awayMap (algebraMap A B) r).Finite := by
  classical
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := A) (A := B)
  have hBK : Algebra.IsIntegral (FractionRing A) (TensorProduct A B (FractionRing A)) :=
    Algebra.IsIntegral.of_finite _ _
  have haway : ∀ b ∈ s, ∃ r : A, r ≠ 0 ∧
      (Localization.awayMap (algebraMap A B) r).IsIntegralElem
        (algebraMap B (Localization.Away (algebraMap A B r)) b) := by
    intro b hb
    refine exists_isIntegral_away_of_isIntegral_fractionRing b ?_
    exact hBK.isIntegral (b ⊗ₜ[A] (1 : FractionRing A))
  let r : A := ∏ b ∈ s.attach, Classical.choose (haway b.1 b.2)
  have hr0 : r ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr ?_
    intro b _
    exact (Classical.choose_spec (haway b.1 b.2)).1
  refine ⟨r, hr0, ?_⟩
  have hft : (Localization.awayMap (algebraMap A B) r).FiniteType :=
    RingHom.localization_away_map_finiteType A B (Localization.Away r)
      (Localization.Away (algebraMap A B r)) (algebraMap A B) r
      ((RingHom.finiteType_algebraMap).mpr ‹Algebra.FiniteType A B›)
  have hint : (Localization.awayMap (algebraMap A B) r).IsIntegral := by
    let Ar := Localization.Away r
    let Br := Localization.Away (algebraMap A B r)
    let φ : Ar →+* Br := Localization.awayMap (algebraMap A B) r
    let : Algebra Ar Br := φ.toAlgebra
    let gens : Set Br := (algebraMap B Br) '' (s : Set B)
    have hgen : ∀ b ∈ s, _root_.IsIntegral Ar (algebraMap B Br b) := by
      intro b hb
      have hi : (⟨b, hb⟩ : {x // x ∈ s}) ∈ s.attach := Finset.mem_attach _ _
      let rb := Classical.choose (haway b hb)
      let t : A := ∏ i ∈ s.attach.erase ⟨b, hb⟩, Classical.choose (haway i.1 i.2)
      have hr_eq : rb * t = r := by
        simpa [r, rb, t] using
          (Finset.mul_prod_erase s.attach
            (fun i : {x // x ∈ s} => Classical.choose (haway i.1 i.2)) hi)
      have hintb :=
        isIntegralElem_awayMap_mul (r := rb) (s := t) (b := b)
          (Classical.choose_spec (haway b hb)).2
      rw [hr_eq] at hintb
      rw [_root_.IsIntegral, RingHom.algebraMap_toAlgebra]
      exact hintb
    have hle : Algebra.adjoin Ar gens ≤ integralClosure Ar Br := by
      rw [Algebra.adjoin_le_iff]
      rintro y ⟨b, hb, rfl⟩
      exact (hgen b hb)
    have htop : Algebra.adjoin Ar gens = ⊤ := by
      have hfac : φ.comp (algebraMap A Ar) = algebraMap A Br := by
        ext x
        simp only [RingHom.comp_apply, φ]
        unfold Localization.awayMap IsLocalization.Away.map
        rw [IsLocalization.map_eq, ← IsScalarTower.algebraMap_apply A B Br]
      let : IsScalarTower A Ar Br :=
        IsScalarTower.of_algebraMap_eq fun x => by
          rw [RingHom.algebraMap_toAlgebra (i := φ)]
          exact ((RingHom.ext_iff.mp hfac) x).symm
      rw [eq_top_iff]
      intro z _
      obtain ⟨b, y, rfl⟩ :=
        IsLocalization.exists_mk'_eq (Submonoid.powers (algebraMap A B r)) z
      obtain ⟨n, hn⟩ := y.property
      have himg : ∀ t : B, algebraMap B Br t ∈ Algebra.adjoin Ar gens := by
        intro t
        have ht : t ∈ Algebra.adjoin A (s : Set B) := by simp [hs]
        have hmem : algebraMap B Br t ∈
            (Algebra.adjoin A (s : Set B)).map (IsScalarTower.toAlgHom A B Br) :=
          ⟨t, ht, rfl⟩
        rw [AlgHom.map_adjoin] at hmem
        have hA : Algebra.adjoin A ((IsScalarTower.toAlgHom A B Br) '' (s : Set B)) ≤
            (Algebra.adjoin Ar gens).restrictScalars A := by
          rw [Algebra.adjoin_le_iff]
          intro w hw
          obtain ⟨u, hu, rfl⟩ := hw
          exact Algebra.subset_adjoin ⟨u, hu, by simp [IsScalarTower.toAlgHom_apply]⟩
        exact hA hmem
      have hrimg : algebraMap B Br (algebraMap A B r) = φ (algebraMap A Ar r) := by
        simp only [φ]
        unfold Localization.awayMap IsLocalization.Away.map
        rw [IsLocalization.map_eq]
      have hpow : algebraMap B Br y.1 = φ ((algebraMap A Ar r) ^ n) := by
        rw [← hn, map_pow, hrimg, ← map_pow]
      have hu : IsUnit ((algebraMap A Ar r) ^ n) :=
        (IsLocalization.Away.algebraMap_isUnit r).pow n
      have hinv : IsLocalization.mk' Br (1 : B) y = φ ↑(hu.unit⁻¹) := by
        symm
        rw [IsLocalization.eq_mk'_iff_mul_eq (S := Br), map_one, hpow, ← map_mul,
          IsUnit.val_inv_mul, map_one]
      rw [IsLocalization.mk'_eq_mul_mk'_one (S := Br), hinv]
      refine mul_mem (himg b) ?_
      rw [← RingHom.algebraMap_toAlgebra φ]
      exact Subalgebra.algebraMap_mem _ _
    rw [htop, top_le_iff, integralClosure_eq_top_iff] at hle
    intro x
    have hx : _root_.IsIntegral Ar x := hle.isIntegral x
    rw [_root_.IsIntegral, RingHom.algebraMap_toAlgebra] at hx
    exact hx
  exact hint.to_finite hft

end AwayIntegral

/-- If the map on two affine charts becomes finite after inverting a section, then the
morphism is quasi-finite at every point of the resulting source basic open. -/
private lemma quasiFiniteAt_of_finite_awayMap {X Y : Scheme.{u}} (f : X ⟶ Y)
    {A : Y.Opens} {B : X.Opens} (hA : IsAffineOpen A) (hB : IsAffineOpen B)
    (hBA : B ≤ f ⁻¹ᵁ A) (r : Γ(Y, A))
    (hr : (Localization.awayMap (f.appLE A B hBA).hom r).Finite)
    {x : X} (hx : x ∈ X.basicOpen (f.appLE A B hBA r)) : f.QuasiFiniteAt x := by
  let b := f.appLE A B hBA r
  let A' := Y.basicOpen r
  let B' := X.basicOpen b
  have he : B' ≤ f ⁻¹ᵁ A' := by
    dsimp [A', B', b]
    rw [Scheme.basicOpen_appLE]
    exact inf_le_right
  let _ := hA.isLocalization_basicOpen r
  let _ := hB.isLocalization_basicOpen b
  have hfinite : (f.appLE A' B' he).hom.Finite := by
    rw [hA.appLE_eq_away_map f hB hBA r, CommRingCat.hom_ofHom]
    exact (RingHom.finite_respectsIso.isLocalization_away_iff
      Γ(Y, A') Γ(X, B') (f.appLE A B hBA).hom r).mp hr
  have : IsAffine A'.toScheme := hA.basicOpen r
  have : IsAffine B'.toScheme := hB.basicOpen b
  have : LocallyQuasiFinite (f.resLE A' B' he) :=
    (HasRingHomProperty.iff_of_isAffine (P := @LocallyQuasiFinite)).mpr
      ((RingHom.QuasiFinite.respectsIso.arrow_mk_iso_iff (arrowResLEAppIso f A' B' he)).mpr
        (RingHom.QuasiFinite.of_finite hfinite))
  let x' : B' := ⟨x, hx⟩
  exact (RingHom.QuasiFinite.respectsIso.arrow_mk_iso_iff (f.resLEStalkMap he x')).mp
    ((f.resLE A' B' he).quasiFiniteAt x')

/-- On an affine chart `B ⊆ f⁻¹(A)` over an affine open `A` containing the generic point, a
finite generic fibre makes the ring map of the chart finite after inverting one nonzero section
of `A`. -/
theorem exists_finite_awayMap_appLE_of_genericFiber_finite {X U : Scheme.{u}} [IsIntegral U]
    (f : X ⟶ U) [LocallyOfFiniteType f]
    (hgf : IsFinite (Limits.pullback.snd f (U.fromSpecResidueField (genericPoint U))))
    {A : U.Opens} (hA : IsAffineOpen A) (hηA : (genericPoint U : U) ∈ A)
    {B : X.Opens} (hB : IsAffineOpen B) (hBA : B ≤ f ⁻¹ᵁ A) :
    ∃ r : Γ(U, A), r ≠ 0 ∧ (Localization.awayMap (f.appLE A B hBA).hom r).Finite := by
  have : Nonempty A := ⟨⟨genericPoint U, hηA⟩⟩
  have hft : (f.appLE A B hBA).hom.FiniteType :=
    f.finiteType_appLE hA hB hBA
  algebraize [(f.appLE A B hBA).hom]
  have : Algebra.FiniteType Γ(U, A) Γ(X, B) :=
    (RingHom.finiteType_algebraMap).mp hft
  let : Algebra (FractionRing Γ(U, A))
      (Γ(X, B) ⊗[Γ(U, A)] FractionRing Γ(U, A)) :=
    Algebra.TensorProduct.rightAlgebra
  have : Module.Finite (FractionRing Γ(U, A))
      (Γ(X, B) ⊗[Γ(U, A)] FractionRing Γ(U, A)) := by
    let AΓ := Γ(U, A)
    let BΓ := Γ(X, B)
    let K := FractionRing AΓ
    have hstalk : (algebraMap AΓ K).SurjectiveOnStalks :=
      RingHom.surjectiveOnStalks_of_isLocalization (M := nonZeroDivisors AΓ) (S := K)
    have hembed :=
      PrimeSpectrum.isEmbedding_tensorProductTo_of_surjectiveOnStalks AΓ BΓ K hstalk
    have hgen_eq :
        Limits.pullback.snd f (U.fromSpecResidueField (genericPoint U)) =
          f.fiberToSpecResidueField (genericPoint U) := rfl
    have : IsFinite (f.fiberToSpecResidueField (genericPoint U)) := hgen_eq ▸ hgf
    have hfiber : (f ⁻¹' {(genericPoint U : U)}).Finite :=
      f.finite_preimage_singleton_of_isFinite_fiberToSpecResidueField _
    have hinjTo : Function.Injective
        (fun q : PrimeSpectrum (BΓ ⊗[AΓ] K) =>
          (PrimeSpectrum.tensorProductTo AΓ BΓ K q).1) := by
      intro q₁ q₂ hq
      apply hembed.injective
      exact Prod.ext hq (Subsingleton.elim _ _)
    let fs : Spec BΓ ⟶ X := IsAffineOpen.fromSpec hB
    have : IsOpenImmersion fs := hB.isOpenImmersion_fromSpec
    have hinjFrom : Function.Injective (⇑fs) := fs.isOpenEmbedding.injective
    have hmem (q : PrimeSpectrum (BΓ ⊗[AΓ] K)) :
        fs (PrimeSpectrum.tensorProductTo AΓ BΓ K q).1 ∈
          f ⁻¹' {(genericPoint U : U)} := by
      rw [Set.mem_preimage, Set.mem_singleton_iff]
      let qB := (PrimeSpectrum.tensorProductTo AΓ BΓ K q).1
      have hsq := IsAffineOpen.SpecMap_appLE_fromSpec f hA hB (hBA)
      have hcomap : PrimeSpectrum.comap (algebraMap AΓ BΓ) qB = ⊥ := by
        have hcomp :
            (algebraMap BΓ (BΓ ⊗[AΓ] K)).comp (algebraMap AΓ BΓ) =
              (Algebra.TensorProduct.includeRight : K →ₐ[AΓ] BΓ ⊗[AΓ] K).toRingHom.comp
                (algebraMap AΓ K) := by
          ext a
          simp [RingHom.comp_apply]
        have hbot : PrimeSpectrum.comap (algebraMap AΓ K) (⊥ : PrimeSpectrum K) = ⊥ := by
          ext a
          simp [PrimeSpectrum.comap]
        have hKpt : PrimeSpectrum.comap
            (Algebra.TensorProduct.includeRight : K →ₐ[AΓ] BΓ ⊗[AΓ] K).toRingHom q = ⊥ :=
          Subsingleton.elim _ _
        calc PrimeSpectrum.comap (algebraMap AΓ BΓ) qB
            = PrimeSpectrum.comap
                ((algebraMap BΓ (BΓ ⊗[AΓ] K)).comp (algebraMap AΓ BΓ)) q := by
              simp [qB, PrimeSpectrum.tensorProductTo, PrimeSpectrum.comap_comp]
          _ = (PrimeSpectrum.comap (algebraMap AΓ K) ∘
                PrimeSpectrum.comap
                  (Algebra.TensorProduct.includeRight :
                    K →ₐ[AΓ] BΓ ⊗[AΓ] K).toRingHom) q := by
              rw [hcomp, PrimeSpectrum.comap_comp]
          _ = ⊥ := by rw [Function.comp_apply, hKpt, hbot]
      have hmap : Spec.map (f.appLE A B hBA) qB =
          genericPoint (Spec AΓ) :=
        set_option backward.isDefEq.respectTransparency false in by
          rw [Spec.map_apply, genericPoint_eq_bot_of_affine]
          rw [← RingHom.algebraMap_toAlgebra (f.appLE A B hBA).hom]
          exact hcomap
      have happ : f ((IsAffineOpen.fromSpec hB) qB) =
          ((IsAffineOpen.fromSpec hB) ≫ f) qB :=
        (Scheme.Hom.comp_apply (IsAffineOpen.fromSpec hB) f qB).symm
      have hcompPt : ((IsAffineOpen.fromSpec hB) ≫ f) qB =
          (Spec.map (f.appLE A B hBA) ≫ hA.fromSpec) qB := by
        rw [← hsq]
      have hpull : (Spec.map (f.appLE A B hBA) ≫ hA.fromSpec) qB =
          hA.fromSpec (Spec.map (f.appLE A B hBA) qB) :=
        Scheme.Hom.comp_apply (Spec.map (f.appLE A B hBA)) hA.fromSpec qB
      have hgen : hA.fromSpec (Spec.map (f.appLE A B hBA) qB) =
          hA.fromSpec (genericPoint (Spec AΓ)) :=
        congrArg (⇑(hA.fromSpec)) hmap
      have hη : hA.fromSpec (genericPoint (Spec AΓ)) = (genericPoint U : U) := by
        rw [← hA.primeIdealOf_genericPoint]
        exact hA.fromSpec_primeIdealOf _
      exact happ.trans (hcompPt.trans (hpull.trans (hgen.trans hη)))
    let φ : PrimeSpectrum (BΓ ⊗[AΓ] K) → f ⁻¹' {(genericPoint U : U)} :=
      fun q => ⟨fs (PrimeSpectrum.tensorProductTo AΓ BΓ K q).1, hmem q⟩
    have hψ (q : PrimeSpectrum (BΓ ⊗[AΓ] K)) :
        (φ q).1 = fs (PrimeSpectrum.tensorProductTo AΓ BΓ K q).1 := rfl
    have hinjφ : Function.Injective φ := by
      intro q₁ q₂ hq
      apply hinjTo
      apply hinjFrom
      have hcoe := congrArg (fun z : f ⁻¹' {(genericPoint U : U)} => z.1) hq
      rw [← hψ q₁, ← hψ q₂]
      exact hcoe
    have : Finite (f ⁻¹' {(genericPoint U : U)}) := hfiber.to_subtype
    have : Finite (PrimeSpectrum (BΓ ⊗[AΓ] K)) := Finite.of_injective φ hinjφ
    have : Algebra.FiniteType K (K ⊗[AΓ] BΓ) :=
      Algebra.FiniteType.baseChange (R := AΓ) (A := BΓ) K
    have : Algebra.FiniteType K (BΓ ⊗[AΓ] K) :=
      Algebra.FiniteType.equiv (R := K) (A := K ⊗[AΓ] BΓ) (B := BΓ ⊗[AΓ] K)
        inferInstance (Algebra.TensorProduct.commRight AΓ K BΓ)
    have : Algebra.QuasiFinite K (BΓ ⊗[AΓ] K) := by
      rw [Algebra.QuasiFinite.iff_finite_comap_preimage_singleton]
      intro x
      exact Set.toFinite _
    exact Module.Finite.of_quasiFinite
  exact exists_finite_awayMap_of_moduleFinite_fractionRing
    (A := Γ(U, A)) (B := Γ(X, B))

variable {X U : Scheme.{u}} [IsIntegral U] (f : X ⟶ U)
  [LocallyOfFiniteType f]

/-- A locally finite type morphism that is quasi-compact over some nonempty open, and whose
generic fibre is finite, is locally quasi-finite over an open containing the generic point. -/
@[blueprint "exists_nonempty_open_locallyQuasiFinite_of_genericFiber_finite"]
theorem exists_nonempty_open_locallyQuasiFinite_of_genericFiber_finite
    (hW : ∃ W : U.Opens, (W : Set U).Nonempty ∧ QuasiCompact (f ∣_ W))
    (hgf : IsFinite (Limits.pullback.snd f (U.fromSpecResidueField (genericPoint U)))) :
    ∃ V : U.Opens, (genericPoint U : U) ∈ V ∧ LocallyQuasiFinite (f ∣_ V) := by
  -- Shrink so the preimage of `V` lies in the quasi-finite locus.
  have key : ∃ V : U.Opens, (genericPoint U : U) ∈ V ∧ f ⁻¹ᵁ V ≤ f.quasiFiniteLocus := by
    classical
    obtain ⟨W, hWne, hWqc⟩ := hW
    have hηW : (genericPoint U : U) ∈ (W : Set U) :=
      ((genericPoint_spec U).mem_open_set_iff W.isOpen).mpr (by simpa using hWne)
    obtain ⟨_, ⟨A, hA, rfl⟩, hηA, hAW⟩ :=
      U.isBasis_affineOpens.exists_subset_of_mem_open hηW W.isOpen
    have : Nonempty A := ⟨⟨genericPoint U, hηA⟩⟩
    have : QuasiCompact (f ∣_ W) := hWqc
    have hAcompact : IsCompact (A : Set U) := hA.isCompact
    have hcompactPreW : IsCompact ((W.ι ⁻¹ᵁ A : Set W.toScheme)) := by
      rw [Scheme.Hom.coe_preimage]
      exact Topology.IsInducing.isCompact_preimage' W.ι.isOpenEmbedding.toIsEmbedding.toIsInducing
        hAcompact (fun y hy => ⟨⟨y, hAW hy⟩, rfl⟩)
    have hpreW : IsCompact
        (((f ∣_ W) ⁻¹ᵁ (W.ι ⁻¹ᵁ A) : (f ⁻¹ᵁ W).toScheme.Opens) :
          Set (f ⁻¹ᵁ W).toScheme) :=
      (f ∣_ W).isCompact_preimage hcompactPreW
    have hpre : IsCompact (f ⁻¹ᵁ A : Set X) := by
      have hembed := (f ⁻¹ᵁ W).ι.isOpenEmbedding.toIsEmbedding
      have himg : IsCompact ((f ⁻¹ᵁ W).ι ''
          (((f ∣_ W) ⁻¹ᵁ (W.ι ⁻¹ᵁ A) : (f ⁻¹ᵁ W).toScheme.Opens) : Set _)) :=
        (Topology.IsEmbedding.isCompact_iff hembed).1 hpreW
      have hset :
          (f ⁻¹ᵁ W).ι '' (((f ∣_ W) ⁻¹ᵁ (W.ι ⁻¹ᵁ A) : (f ⁻¹ᵁ W).toScheme.Opens) : Set _) =
            (f ⁻¹ᵁ A : Set X) := by
        rw [← Scheme.Hom.coe_image, image_morphismRestrict_preimage]
        have hAW' : W.ι ''ᵁ (W.ι ⁻¹ᵁ A) = A := by
          rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι, inf_eq_right]
          exact hAW
        rw [hAW']
      rwa [hset] at himg
    obtain ⟨s, hs, hscover⟩ :=
      (isCompact_and_isOpen_iff_finite_and_eq_biUnion_affineOpens
        (U := (f ⁻¹ᵁ A : Set X))).mp ⟨hpre, (f ⁻¹ᵁ A).isOpen⟩
    have hle (i : X.affineOpens) (hi : i ∈ s) : (i : X.Opens) ≤ f ⁻¹ᵁ A := by
      intro x hx
      show x ∈ (f ⁻¹ᵁ A : Set X)
      rw [hscover]
      exact Set.mem_biUnion hi hx
    have hchart (i : X.affineOpens) (hi : i ∈ s) :
        ∃ r : Γ(U, A), r ≠ 0 ∧
          (Localization.awayMap (f.appLE A (i : X.Opens) (hle i hi)).hom r).Finite :=
      exists_finite_awayMap_appLE_of_genericFiber_finite f hgf hA hηA i.property (hle i hi)
    let t := hs.toFinset
    have ht (i : X.affineOpens) (hi : i ∈ t) : i ∈ s := by simpa [t] using hi
    let chartFactor (i : {i // i ∈ t}) : Γ(U, A) :=
      Classical.choose (hchart i.1 (ht i.1 i.2))
    let ρ : Γ(U, A) := ∏ i ∈ t.attach, chartFactor i
    have hρ0 : ρ ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr ?_
      intro i _
      exact (Classical.choose_spec (hchart i.1 (ht i.1 i.2))).1
    refine ⟨U.basicOpen ρ, ?_, ?_⟩
    · rw [hA.mem_basicOpen_iff_notMem_primeIdealOf ⟨genericPoint U, hηA⟩ ρ,
        hA.primeIdealOf_genericPoint, genericPoint_eq_bot_of_affine]
      simpa using hρ0
    · intro x hx
      rw [Scheme.Hom.mem_quasiFiniteLocus]
      have hxA : x ∈ f ⁻¹ᵁ A := f.preimage_mono (U.basicOpen_le ρ) hx
      have hxS : ∃ i : X.affineOpens, i ∈ s ∧ x ∈ (i : X.Opens) := by
        have hxAset : x ∈ (f ⁻¹ᵁ A : Set X) := hxA
        rw [hscover] at hxAset
        simpa [Set.mem_iUnion] using hxAset
      obtain ⟨i, hi, hxi⟩ := hxS
      let j : {j // j ∈ t} := ⟨i, by simp [t, hi]⟩
      let ri := chartFactor j
      have hri := Classical.choose_spec (hchart i hi)
      have hρfactor : ri * (∏ k ∈ t.attach.erase j, chartFactor k) = ρ :=
        Finset.mul_prod_erase t.attach chartFactor (Finset.mem_attach t j)
      have hbasic_le : U.basicOpen ρ ≤ U.basicOpen ri := by
        rw [← hρfactor, Scheme.basicOpen_mul]
        exact inf_le_left
      have hxbasic : x ∈ X.basicOpen (f.appLE A (i : X.Opens) (hle i hi) ri) := by
        rw [Scheme.basicOpen_appLE]
        exact ⟨hxi, f.preimage_mono hbasic_le hx⟩
      exact quasiFiniteAt_of_finite_awayMap f hA i.property (hle i hi) ri hri.2 hxbasic
  obtain ⟨V, hVη, hVsub⟩ := key
  refine ⟨V, hVη, ?_⟩
  -- A point of the restriction is quasi-finite iff its image in `X` is.
  have hpt : ∀ x : (f ⁻¹ᵁ V).toScheme, (f ∣_ V).QuasiFiniteAt x := by
    intro x
    have hiff : (f ∣_ V).QuasiFiniteAt x ↔ f.QuasiFiniteAt x.val := by
      simp only [Scheme.Hom.QuasiFiniteAt]
      exact RingHom.QuasiFinite.respectsIso.arrow_mk_iso_iff (morphismRestrictStalkMap f V x)
    rw [hiff, ← Scheme.Hom.mem_quasiFiniteLocus]
    exact hVsub x.property
  rw [← Scheme.Hom.quasiFiniteLocus_eq_top_iff]
  exact top_le_iff.mp (by intro x _; exact hpt x)

end HodgeAtoms.Stack
