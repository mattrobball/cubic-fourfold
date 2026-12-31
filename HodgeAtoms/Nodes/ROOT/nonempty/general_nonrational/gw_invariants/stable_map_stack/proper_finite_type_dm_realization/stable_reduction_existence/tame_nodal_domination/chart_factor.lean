module

public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Scheme.Resolution.Defs
public import TauCeti.AlgebraicGeometry.Curves.StableReduction.Model.Basic
public import TauCeti.AlgebraicGeometry.SpecialFiber.Basic
public import TauCeti.AlgebraicGeometry.IdealSheaf.Stalk
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.UniqueFactorizationDomain.Defs
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.Ideal.Cotangent
import Mathlib.RingTheory.Flat.Localization
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Stalk
import Hironaka.Algebra.RegularSmooth.ParameterCount
import Hironaka.Resolution.Algebraic.Snc.DictionaryGenericPoints
import TauCeti.RingTheory.RegularLocalRing.Basic
import TauCeti.RingTheory.Flat.NonZeroDivisors
import StacksFrontier.RingTheory.RegularLocalRing.UniqueFactorization
import StacksFrontier.AlgebraicGeometry.Spaces.Chow.ComponentChartZeroCycleGrouping
import StacksFrontier.AlgebraicGeometry.Chow.Vocabulary

public section

open AlgebraicGeometry CategoryTheory Limits

universe u

namespace HodgeAtoms.Stack

/-- In a unique factorization domain, a nonzero nonunit element whose every prime divisor is
associated to one of two elements `z 0`, `z 1` factors as a unit times `z j ^ a * z (1 - j) ^ b`
with `0 < a`. -/
theorem exists_unit_monomial {O : Type u} [CommRing O] [IsDomain O]
    [UniqueFactorizationMonoid O] (z : Fin 2 → O) {t : O} (ht0 : t ≠ 0) (htu : ¬ IsUnit t)
    (h : ∀ q, Prime q → q ∣ t → ∃ j, Associated q (z j)) :
    ∃ (w : Oˣ) (j : Fin 2) (a b : ℕ), 0 < a ∧ t = w * z j ^ a * z (1 - j) ^ b := by
  have hgen : ∀ x : O, x ≠ 0 → (∀ q, Prime q → q ∣ x → ∃ j, Associated q (z j)) →
      ∃ (w : Oˣ) (a b : ℕ), x = w * z 0 ^ a * z 1 ^ b := by
    intro x
    refine UniqueFactorizationMonoid.induction_on_prime x ?_ ?_ ?_
    · intro hx0 _
      exact absurd rfl hx0
    · intro u hu _ _
      exact ⟨hu.unit, 0, 0, by simp⟩
    · intro y p hy0 hp ih _ hpy
      have hdiv_p : p ∣ p * y := dvd_mul_right p y
      obtain ⟨j, hj⟩ := hpy p hp hdiv_p
      obtain ⟨u, hu⟩ := hj.symm
      obtain ⟨w, a, b, hy⟩ := ih hy0 fun q hq hqy => hpy q hq (dvd_mul_of_dvd_right hqy p)
      fin_cases j
      · refine ⟨u * w, a + 1, b, ?_⟩
        rw [← hu, hy]
        push_cast
        ring
      · refine ⟨u * w, a, b + 1, ?_⟩
        rw [← hu, hy]
        push_cast
        ring
  obtain ⟨w, a, b, ht⟩ := hgen t ht0 h
  by_cases ha : 0 < a
  · exact ⟨w, 0, a, b, ha, by simpa using ht⟩
  · have ha0 : a = 0 := Nat.eq_zero_of_not_pos ha
    have hb : 0 < b := by
      by_contra hb0
      have hb' : b = 0 := Nat.eq_zero_of_not_pos hb0
      rw [ha0, hb', pow_zero, pow_zero, mul_one, mul_one] at ht
      exact htu (ht ▸ w.isUnit)
    refine ⟨w, 1, b, 0, hb, ?_⟩
    rw [ha0, pow_zero, mul_one] at ht
    simpa [pow_zero, mul_one] using ht

/-- A prime ideal of the stalk `𝒪_{X,x}` contains the TauCeti/Hironaka stalk ideal `I.stalkIdeal x`
if and only if its image under `fromSpecStalk x` lies in the support of `I`. -/
theorem stalkIdeal_le_iff_mem_support_fromSpecStalk {X : Scheme.{u}} (I : X.IdealSheafData)
    (x : X) (q : PrimeSpectrum (X.presheaf.stalk x)) :
    I.stalkIdeal x ≤ q.asIdeal ↔ X.fromSpecStalk x q ∈ I.support := by
  obtain ⟨U, hxU⟩ := Stacks.Divisors.exists_affineOpens_mem x
  rw [I.stalkIdeal_eq_map U x hxU,
    ← Stacks.AlgebraicGeometry.IdealSheafData.stalk_eq_map_germ I x U hxU]
  exact Stacks.Chow.stalk_le_iff_mem_support_fromSpecStalk I x q

/-- At a special-fibre point of a model whose special fibre has simple normal crossings support
and whose stalk is a two-dimensional regular local ring, there is a regular system of parameters
`(z 0, z 1)` of the stalk such that the image of a uniformizer `π` factors as
`w * z 0 ^ a * z 1 ^ b` with `w` a unit and `0 < a`. -/
theorem exists_monomial_factorization_stalk {R K : Type u} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    {C : Scheme.{u}} {toK : C ⟶ Spec (.of K)}
    (M : TauCeti.Model R K C toK)
    (hsnc : Scheme.IsSncDivisor (Set.range (TauCeti.specialFiberι R M.toBase)))
    {π : R} (hπ : Irreducible π) (x : M.total)
    (hx : M.toBase x = IsLocalRing.closedPoint R)
    [IsRegularLocalRing (M.total.presheaf.stalk x)]
    (hdim : ringKrullDim (M.total.presheaf.stalk x) = 2) :
    ∃ (z : Fin 2 → M.total.presheaf.stalk x) (w : (M.total.presheaf.stalk x)ˣ) (a b : ℕ),
      0 < a ∧
      Ideal.span (Set.range z) = IsLocalRing.maximalIdeal (M.total.presheaf.stalk x) ∧
      ((Scheme.ΓSpecIso (.of R)).inv ≫ M.toBase.appTop ≫
        M.total.presheaf.germ ⊤ x trivial).hom π =
        (w : M.total.presheaf.stalk x) * z 0 ^ a * z 1 ^ b := by
  classical
  set O := M.total.presheaf.stalk x
  have : UniqueFactorizationMonoid O := Stacks.IsRegularLocalRing.uniqueFactorizationMonoid O
  have : Flat M.toBase := M.flat
  let ψ : CommRingCat.of R ⟶ O :=
    (Scheme.ΓSpecIso (.of R)).inv ≫ M.toBase.appTop ≫ M.total.presheaf.germ ⊤ x trivial
  set t : O := ψ.hom π
  -- Identify `M.total.fromSpecStalk x ≫ M.toBase` with `Spec.map ψ`.
  have hfrom_eq : M.total.fromSpecStalk x ≫ M.toBase = Spec.map ψ := by
    obtain ⟨φ, hφ⟩ := Spec.map_surjective (M.total.fromSpecStalk x ≫ M.toBase)
    suffices φ = ψ by rw [← hφ, this]
    have hφ_rec : φ = (Scheme.ΓSpecIso (.of R)).inv ≫ (Spec.map φ).appTop ≫
        (Scheme.ΓSpecIso O).hom := by
      rw [← Scheme.ΓSpecIso_inv_naturality_assoc, Iso.inv_hom_id, Category.comp_id]
    rw [hφ_rec, hφ, Scheme.Hom.comp_appTop, Scheme.fromSpecStalk_appTop]
    have hid : (Spec O).presheaf.map (homOfLE (le_top : _ ≤ ⊤)).op = 𝟙 _ := by
      convert (Spec O).presheaf.map_id (Opposite.op ⊤)
    rw [hid, Category.comp_id, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  -- Flatness of `ψ.hom : R →+* O` gives `t ≠ 0`.
  have hψ_flat : ψ.hom.Flat := by
    have hfac : ψ = ((Scheme.ΓSpecIso (.of R)).inv ≫
        (Spec (.of R)).presheaf.germ ⊤ (M.toBase x) trivial) ≫ M.toBase.stalkMap x := by
      dsimp [ψ]
      rw [Category.assoc]
      exact congrArg ((Scheme.ΓSpecIso (.of R)).inv ≫ ·) (M.toBase.germ_stalkMap ⊤ x trivial).symm
    have hloc := (isAffineOpen_top (Spec (.of R))).isLocalization_stalk ⟨M.toBase x, trivial⟩
    let : Algebra Γ(Spec (.of R), ⊤) ((Spec (.of R)).presheaf.stalk (M.toBase x)) :=
      ((Spec (.of R)).presheaf.germ ⊤ (M.toBase x) trivial).hom.toAlgebra
    have hg_flat : ((Spec (.of R)).presheaf.germ ⊤ (M.toBase x) trivial).hom.Flat :=
      RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat _ ((isAffineOpen_top (Spec (.of R))).primeIdealOf
        ⟨M.toBase x, trivial⟩).asIdeal.primeCompl)
    have h1_flat : ((Scheme.ΓSpecIso (.of R)).inv ≫
        (Spec (.of R)).presheaf.germ ⊤ (M.toBase x) trivial).hom.Flat :=
      (RingHom.Flat.of_bijective
        (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of R)).inv)).comp hg_flat
    have h2_flat : (M.toBase.stalkMap x).hom.Flat := Flat.stalkMap M.toBase x
    rw [hfac]
    exact h1_flat.comp h2_flat
  have ht0 : t ≠ 0 := by
    let : Algebra R O := ψ.hom.toAlgebra
    have : Module.Flat R O := RingHom.flat_algebraMap_iff.mp hψ_flat
    have hmem : π ∈ nonZeroDivisors R := mem_nonZeroDivisors_of_ne_zero hπ.ne_zero
    have hmemO : algebraMap R O π ∈ nonZeroDivisors O :=
      Module.Flat.algebraMap_mem_nonZeroDivisors (A := O) hmem
    intro h0
    change algebraMap R O π = 0 at h0
    rw [h0] at hmemO
    exact zero_notMem_nonZeroDivisors hmemO
  -- `t` is not a unit because `x` lies over the closed point of `Spec R`.
  have htu : ¬ IsUnit t := by
    have hpt : M.toBase (M.total.fromSpecStalk x (IsLocalRing.closedPoint O)) =
        PrimeSpectrum.comap ψ.hom (IsLocalRing.closedPoint O) := by
      have := congrArg (fun f : Spec O ⟶ Spec (.of R) => f (IsLocalRing.closedPoint O)) hfrom_eq
      exact this
    rw [Scheme.fromSpecStalk_closedPoint, hx] at hpt
    have hπm : π ∈ IsLocalRing.maximalIdeal R :=
      (IsLocalRing.mem_maximalIdeal _).mpr hπ.not_isUnit
    have htm : t ∈ IsLocalRing.maximalIdeal O := by
      have hmem : π ∈ (PrimeSpectrum.comap ψ.hom (IsLocalRing.closedPoint O)).asIdeal := by
        rw [← hpt]
        exact hπm
      exact hmem
    exact (IsLocalRing.mem_maximalIdeal _).mp htm
  -- Unpack the SNC divisor family at `x`.
  obtain ⟨F, hF, hFsupp⟩ := hsnc
  obtain ⟨n, z₀, ⟨hspan₀, hdim₀⟩, c, _, hc_eq⟩ := hF.2 x
  have hn : n = 2 := by
    rw [hdim] at hdim₀
    exact WithBot.coe_injective (by simpa using hdim₀) |> ENat.natCast_inj.mp
  subst hn
  have hz₀_mem : ∀ j : Fin 2, z₀ j ∈ IsLocalRing.maximalIdeal O := fun j => by
    rw [← hspan₀]
    exact Ideal.subset_span ⟨j, rfl⟩
  have hli := IsRegularLocalRing.linearIndependent_toCotangent_of_span_eq z₀ hz₀_mem hspan₀ hdim₀
  have hz₀_not_sq : ∀ j : Fin 2, z₀ j ∉ IsLocalRing.maximalIdeal O ^ 2 := fun j hmem => by
    have hzero : (IsLocalRing.maximalIdeal O).toCotangent ⟨z₀ j, hz₀_mem j⟩ = 0 :=
      (Ideal.toCotangent_eq_zero _ _).mpr hmem
    exact hli.ne_zero j hzero
  have hz₀_ne : ∀ j : Fin 2, z₀ j ≠ 0 := fun j h0 => by
    apply hz₀_not_sq j
    rw [h0]
    exact Ideal.zero_mem _
  have hz₀_prime : ∀ j : Fin 2, Prime (z₀ j) := fun j => by
    have hP : (Ideal.span {z₀ j}).IsPrime :=
      TauCeti.IsRegularLocalRing.span_singleton_isPrime_of_notMem_sq (hz₀_mem j) (hz₀_not_sq j)
    exact (Ideal.span_singleton_prime (hz₀_ne j)).mp hP
  -- Every prime divisor of `t` in `O` is associated to some `z₀ j`.
  have hdiv : ∀ q : O, Prime q → q ∣ t → ∃ j : Fin 2, Associated q (z₀ j) := by
    intro q hq hqt
    let P : PrimeSpectrum O := ⟨Ideal.span {q}, (Ideal.span_singleton_prime hq.ne_zero).mpr hq⟩
    have htP : t ∈ P.asIdeal := Ideal.mem_span_singleton.mpr hqt
    let y : M.total := M.total.fromSpecStalk x P
    have hy_base : M.toBase y = IsLocalRing.closedPoint R := by
      have hpt : M.toBase y = PrimeSpectrum.comap ψ.hom P :=
        congrArg (fun f : Spec O ⟶ Spec (.of R) => f P) hfrom_eq
      apply PrimeSpectrum.ext
      rw [hpt]
      have hmax : IsLocalRing.maximalIdeal R = Ideal.span {π} :=
        (IsDiscreteValuationRing.irreducible_iff_uniformizer π).mp hπ
      have hle : IsLocalRing.maximalIdeal R ≤ (PrimeSpectrum.comap ψ.hom P).asIdeal := by
        rw [hmax, Ideal.span_singleton_le_iff_mem]
        exact htP
      exact (IsLocalRing.maximalIdeal.isMaximal R).eq_of_le
        (PrimeSpectrum.comap ψ.hom P).isPrime.ne_top hle |>.symm
    have hy_supp : y ∈ F.support := by
      have hmem : y ∈ (F.support : Set M.total) := by
        rw [hFsupp, TauCeti.range_specialFiberι R M.toBase]
        exact hy_base
      exact hmem
    obtain ⟨i, hyi⟩ := (AlgebraicGeometry.Scheme.DivisorFamily.mem_support_iff_exists F y).mp hy_supp
    have hspec : y ⤳ x := Stacks.Chow.specializes_fromSpecStalk x P
    have hxi : x ∈ (F.component i).support :=
      hspec.mem_closed (F.component i).support.isClosed hyi
    have hleP : (F.component i).stalkIdeal x ≤ P.asIdeal :=
      (stalkIdeal_le_iff_mem_support_fromSpecStalk (F.component i) x P).mpr hyi
    rw [hc_eq ⟨i, hxi⟩] at hleP
    have hqz : q ∣ z₀ (c ⟨i, hxi⟩) :=
      Ideal.mem_span_singleton.mp (hleP (Ideal.subset_span rfl))
    exact ⟨c ⟨i, hxi⟩, hq.irreducible.associated_of_dvd (hz₀_prime _).irreducible hqz⟩
  -- Apply the UFD monomial factorization lemma and reorder `(z₀ j, z₀ (1 - j))`.
  obtain ⟨w, j, a, b, ha, ht⟩ := exists_unit_monomial z₀ ht0 htu hdiv
  let z : Fin 2 → O := fun k => if k = 0 then z₀ j else z₀ (1 - j)
  have hrange : Set.range z = Set.range z₀ := by
    ext r
    constructor
    · rintro ⟨k, rfl⟩
      by_cases hk : k = 0
      · exact ⟨j, by simp [z, hk]⟩
      · exact ⟨1 - j, by simp [z, hk]⟩
    · rintro ⟨k, rfl⟩
      fin_cases j <;> fin_cases k
      · exact ⟨0, by simp [z]⟩
      · exact ⟨1, by simp [z]⟩
      · exact ⟨1, by simp [z]⟩
      · exact ⟨0, by simp [z]⟩
  refine ⟨z, w, a, b, ha, ?_, ?_⟩
  · rw [hrange, hspan₀]
  · simpa [z] using ht

end HodgeAtoms.Stack
