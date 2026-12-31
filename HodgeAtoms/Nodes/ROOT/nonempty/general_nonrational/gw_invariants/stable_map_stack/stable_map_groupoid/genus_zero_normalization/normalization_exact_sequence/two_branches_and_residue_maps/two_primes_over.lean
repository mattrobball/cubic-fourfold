module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.two_branches_and_residue_maps.completion_node_facts
public import Mathlib.RingTheory.DiscreteValuationRing.TFAE
public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
public import Hironaka.Scheme.Smooth.Adapted
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import Mathlib.RingTheory.AdicCompletion.Algebra

@[expose] public section

open IsLocalRing

namespace HodgeAtoms

/-- If `c` multiplies `T` into the image of `R`, it multiplies the extension of an ideal `J` of
`R` into the image of `J`. -/
theorem conductor_mul_mem_map {R T : Type*} [CommRing R] [CommRing T] [Algebra R T] (c : R)
    (hcT : ∀ t : T, ∃ a : R, algebraMap R T c * t = algebraMap R T a) (J : Ideal R) (z : T)
    (hz : z ∈ J.map (algebraMap R T)) : ∃ b ∈ J, algebraMap R T c * z = algebraMap R T b := by
  have hz' : z ∈ (J • ⊤ : Submodule R T) := by
    rw [Ideal.smul_top_eq_map]
    exact hz
  refine Submodule.smul_induction_on hz' ?_ ?_
  · intro π hπ τ _
    obtain ⟨a, ha⟩ := hcT τ
    refine ⟨π * a, Ideal.mul_mem_right _ _ hπ, ?_⟩
    rw [map_mul, ← ha, Algebra.smul_def]
    ring
  · rintro x y ⟨b, hb, hx⟩ ⟨b', hb', hy⟩
    exact ⟨b + b', Ideal.add_mem _ hb hb', by rw [mul_add, hx, hy, map_add]⟩

/-- Over a maximal ideal `p`, a finite algebra has finitely many primes, each maximal, and each
one is separated from the others by an element. -/
theorem prime_over_separator {R T : Type*} [CommRing R] [CommRing T] [IsNoetherianRing T]
    [Algebra R T] [Algebra.IsIntegral R T] (p : Ideal R) [p.IsMaximal]
    (P : {P : PrimeSpectrum T // P.asIdeal.comap (algebraMap R T) = p}) :
    ∃ g : T, g ∉ P.1.asIdeal ∧
      ∀ Q : {P : PrimeSpectrum T // P.asIdeal.comap (algebraMap R T) = p}, Q ≠ P →
        g ∈ Q.1.asIdeal := by
  classical
  have hint : (algebraMap R T).IsIntegral := fun x => Algebra.IsIntegral.isIntegral x
  have hmaxP : ∀ P : Ideal T, P.IsPrime → P.comap (algebraMap R T) = p → P.IsMaximal := by
    intro P hP h
    exact Ideal.isMaximal_of_isIntegral_of_isMaximal_comap _ hint P (h ▸ inferInstance)
  have hprimes : ∀ P : Ideal T, P.IsPrime → p.map (algebraMap R T) ≤ P →
      P.comap (algebraMap R T) = p := by
    intro P hP hle
    exact ((inferInstance : p.IsMaximal).eq_of_le (Ideal.IsPrime.comap _).ne_top
      (Ideal.map_le_iff_le_comap.1 hle)).symm
  have hFfin : Finite {P : PrimeSpectrum T // P.asIdeal.comap (algebraMap R T) = p} := by
    have : Finite (p.map (algebraMap R T)).minimalPrimes :=
      (p.map (algebraMap R T)).finite_minimalPrimes_of_isNoetherianRing
    refine Finite.of_injective (β := (p.map (algebraMap R T)).minimalPrimes)
      (fun P => ⟨P.1.asIdeal, ⟨⟨P.1.2, Ideal.map_le_iff_le_comap.2 P.2.ge⟩, ?_⟩⟩) ?_
    · rintro Q ⟨hQ, hQle⟩ hQP
      exact ((hmaxP Q hQ (hprimes Q hQ hQle)).eq_of_le P.1.2.ne_top hQP).ge
    · intro P Q h
      exact Subtype.ext (PrimeSpectrum.ext (congrArg (fun x => x.1) h))
  let _ := Fintype.ofFinite {P : PrimeSpectrum T // P.asIdeal.comap (algebraMap R T) = p}
  by_contra hcon
  push Not at hcon
  have hle : (Finset.univ.erase P).inf (fun Q => Q.1.asIdeal) ≤ P.1.asIdeal := by
    intro g hg
    by_contra hgP
    obtain ⟨Q, hQ, hgQ⟩ := hcon g hgP
    exact hgQ ((Finset.inf_le (Finset.mem_erase.2 ⟨hQ, Finset.mem_univ Q⟩) :
      (Finset.univ.erase P).inf (fun Q => Q.1.asIdeal) ≤ Q.1.asIdeal) hg)
  obtain ⟨Q, hQ, hQP⟩ := (Ideal.IsPrime.inf_le' P.1.2).1 hle
  have hEq := (hmaxP _ Q.1.2 Q.2).eq_of_le P.1.2.ne_top hQP
  exact (Finset.mem_erase.1 hQ).1 (Subtype.ext (PrimeSpectrum.ext hEq))

/-- For a prime `P` over `p` with domain localization and a nonzerodivisor `c`, there is an `s`
such that no element of `R` mapping to `c` times a power of an element outside `P` has image in
the `s`-th power of the maximal ideal of `A`. -/
theorem conductor_power_notMem {R A T : Type*} [CommRing R] [CommRing A] [IsLocalRing A]
    [Algebra R A] [CommRing T] [IsNoetherianRing T] [Algebra R T] (p : Ideal R) [p.IsMaximal]
    [IsLocalization.AtPrime A p] (c : R) (hc : algebraMap R T c ∈ nonZeroDivisors T)
    (P : {P : PrimeSpectrum T // P.asIdeal.comap (algebraMap R T) = p})
    (hdom : IsDomain (Localization.AtPrime P.1.asIdeal)) :
    ∃ s : ℕ, ∀ g : T, g ∉ P.1.asIdeal → ∀ (N : ℕ) (a : R),
      algebraMap R T a = algebraMap R T c * g ^ N →
        algebraMap R A a ∉ maximalIdeal A ^ s := by
  let W := Localization.AtPrime P.1.asIdeal
  have hWne : algebraMap T W (algebraMap R T c) ≠ 0 := by
    have := IsLocalization.map_nonZeroDivisors_le P.1.asIdeal.primeCompl W
      (Submonoid.mem_map_of_mem _ hc)
    exact nonZeroDivisors.ne_zero this
  have hK : ⨅ i : ℕ, (maximalIdeal W) ^ i = ⊥ :=
    Ideal.iInf_pow_eq_bot_of_isDomain (maximalIdeal W) (Ideal.IsPrime.ne_top inferInstance)
  obtain ⟨s, hs⟩ : ∃ s : ℕ, algebraMap T W (algebraMap R T c) ∉ (maximalIdeal W) ^ s := by
    by_contra hcon
    push Not at hcon
    have : algebraMap T W (algebraMap R T c) ∈ ⨅ i : ℕ, (maximalIdeal W) ^ i :=
      (Submodule.mem_iInf _).2 hcon
    rw [hK] at this
    exact hWne (by simpa using this)
  refine ⟨s, fun g hg N a ha hmemA => hs ?_⟩
  have hmap : p.map (algebraMap R A) = maximalIdeal A :=
    IsLocalization.AtPrime.map_eq_maximalIdeal p A
  rw [← hmap, ← Ideal.map_pow] at hmemA
  obtain ⟨u, hu, huA⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff p.primeCompl A (p ^ s) a).1 hmemA
  have hle : p ≤ Ideal.comap ((algebraMap T W).comp (algebraMap R T)) (maximalIdeal W) := by
    intro x hx
    have hxP : algebraMap R T x ∈ P.1.asIdeal := by
      have : x ∈ P.1.asIdeal.comap (algebraMap R T) := by rw [P.2]; exact hx
      exact this
    exact (IsLocalization.AtPrime.to_map_mem_maximal_iff W P.1.asIdeal _).2 hxP
  have hpow := Ideal.le_comap_pow ((algebraMap T W).comp (algebraMap R T)) s
    (Ideal.pow_right_mono hle s huA)
  have hval : (algebraMap T W) (algebraMap R T u) * ((algebraMap T W) (g ^ N) *
      algebraMap T W (algebraMap R T c)) ∈ (maximalIdeal W) ^ s := by
    have h3 : ((algebraMap T W).comp (algebraMap R T)) (u * a) =
        (algebraMap T W) (algebraMap R T u) *
          ((algebraMap T W) (g ^ N) * algebraMap T W (algebraMap R T c)) := by
      simp only [RingHom.comp_apply, map_mul, ha]
      ring
    rw [← h3]
    exact hpow
  have hunit : ∀ x : T, x ∉ P.1.asIdeal → IsUnit (algebraMap T W x) := fun x hx =>
    IsLocalization.map_units W (⟨x, hx⟩ : P.1.asIdeal.primeCompl)
  have huP : algebraMap R T u ∉ P.1.asIdeal := by
    intro h
    have h' : u ∈ P.1.asIdeal.comap (algebraMap R T) := h
    rw [P.2] at h'
    exact hu h'
  have hgN : g ^ N ∉ P.1.asIdeal := fun h => hg (P.1.2.mem_of_pow_mem N h)
  exact (Ideal.unit_mul_mem_iff_mem _ (hunit _ hgN)).1
    ((Ideal.unit_mul_mem_iff_mem _ (hunit _ huP)).1 hval)

/-- Under the finite-level condition (2) of `completion_node_facts`, a finite extension with a
conductor element has at most two primes over `p`. -/
theorem primes_over_no_three {R A T : Type*} [CommRing R] [CommRing A] [IsLocalRing A]
    [Algebra R A] [CommRing T] [IsNoetherianRing T] [Algebra R T] [Algebra.IsIntegral R T]
    (p : Ideal R) [p.IsMaximal] [IsLocalization.AtPrime A p]
    (hinj : Function.Injective (algebraMap R T))
    (c : R) (hc : algebraMap R T c ∈ nonZeroDivisors T)
    (hcT : ∀ t : T, ∃ a : R, algebraMap R T c * t = algebraMap R T a)
    (hdom : ∀ P : {P : PrimeSpectrum T // P.asIdeal.comap (algebraMap R T) = p},
      IsDomain (Localization.AtPrime P.1.asIdeal))
    (h2 : ∀ (s : ℕ) (a b c : A), a ∉ maximalIdeal A ^ s → b ∉ maximalIdeal A ^ s →
      c ∉ maximalIdeal A ^ s → a * b ∉ maximalIdeal A ^ (2 * s) ∨
        a * c ∉ maximalIdeal A ^ (2 * s) ∨ b * c ∉ maximalIdeal A ^ (2 * s))
    (P1 P2 P3 : {P : PrimeSpectrum T // P.asIdeal.comap (algebraMap R T) = p})
    (h12 : P1 ≠ P2) (h13 : P1 ≠ P3) (h23 : P2 ≠ P3) : False := by
  have hrad : ∀ y : T, (∀ P : {P : PrimeSpectrum T // P.asIdeal.comap (algebraMap R T) = p},
      y ∈ P.1.asIdeal) → ∃ t : ℕ, y ^ t ∈ p.map (algebraMap R T) := by
    intro y hy
    have : y ∈ (p.map (algebraMap R T)).radical := by
      rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
      rintro Q ⟨hle, hQ⟩
      exact hy ⟨⟨Q, hQ⟩, ((inferInstance : p.IsMaximal).eq_of_le (Ideal.IsPrime.comap _).ne_top
        (Ideal.map_le_iff_le_comap.1 hle)).symm⟩
    exact this
  obtain ⟨g1, hg1, hg1'⟩ := prime_over_separator p P1
  obtain ⟨g2, hg2, hg2'⟩ := prime_over_separator p P2
  obtain ⟨g3, hg3, hg3'⟩ := prime_over_separator p P3
  obtain ⟨σ1, hσ1⟩ := conductor_power_notMem (A := A) p c hc P1 (hdom P1)
  obtain ⟨σ2, hσ2⟩ := conductor_power_notMem (A := A) p c hc P2 (hdom P2)
  obtain ⟨σ3, hσ3⟩ := conductor_power_notMem (A := A) p c hc P3 (hdom P3)
  have hprodmem : ∀ (P P' : {P : PrimeSpectrum T // P.asIdeal.comap (algebraMap R T) = p})
      (g g' : T), P ≠ P' → (∀ Q, Q ≠ P → g ∈ Q.1.asIdeal) → (∀ Q, Q ≠ P' → g' ∈ Q.1.asIdeal) →
      ∀ Q : {P : PrimeSpectrum T // P.asIdeal.comap (algebraMap R T) = p},
        g * g' ∈ Q.1.asIdeal := by
    intro P P' g g' hPP' hg hg' Q
    by_cases hQ : Q = P
    · subst hQ
      exact Ideal.mul_mem_left _ _ (hg' _ hPP')
    · exact Ideal.mul_mem_right _ _ (hg _ hQ)
  obtain ⟨t12, ht12⟩ := hrad _ (hprodmem P1 P2 g1 g2 h12 hg1' hg2')
  obtain ⟨t13, ht13⟩ := hrad _ (hprodmem P1 P3 g1 g3 h13 hg1' hg3')
  obtain ⟨t23, ht23⟩ := hrad _ (hprodmem P2 P3 g2 g3 h23 hg2' hg3')
  obtain ⟨s, hs⟩ : ∃ s, s = σ1 + σ2 + σ3 := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = t12 + t13 + t23 := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N, N = t * (2 * s) := ⟨_, rfl⟩
  obtain ⟨a1, ha1⟩ := hcT (g1 ^ N)
  obtain ⟨a2, ha2⟩ := hcT (g2 ^ N)
  obtain ⟨a3, ha3⟩ := hcT (g3 ^ N)
  have hnot : ∀ (σ : ℕ) (a : R), σ ≤ s → algebraMap R A a ∉ maximalIdeal A ^ σ →
      algebraMap R A a ∉ maximalIdeal A ^ s := fun σ a hσ h h' =>
    h (Ideal.pow_le_pow_right hσ h')
  have hA1 := hnot σ1 a1 (by omega) (hσ1 g1 hg1 N a1 ha1.symm)
  have hA2 := hnot σ2 a2 (by omega) (hσ2 g2 hg2 N a2 ha2.symm)
  have hA3 := hnot σ3 a3 (by omega) (hσ3 g3 hg3 N a3 ha3.symm)
  have hprod : ∀ (x y : T) (a b : R) (τ : ℕ), τ ≤ t → (x * y) ^ τ ∈ p.map (algebraMap R T) →
      algebraMap R T a = algebraMap R T c * x ^ N → algebraMap R T b = algebraMap R T c * y ^ N →
      algebraMap R A a * algebraMap R A b ∈ maximalIdeal A ^ (2 * s) := by
    intro x y a b τ hτ hxy ha hb
    have h1' : (x * y) ^ t ∈ p.map (algebraMap R T) := by
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hτ
      rw [hd, pow_add]
      exact Ideal.mul_mem_right _ _ hxy
    have h2' : (x * y) ^ N ∈ (p ^ (2 * s)).map (algebraMap R T) := by
      have hNe : (x * y) ^ N = ((x * y) ^ t) ^ (2 * s) := by rw [hN, pow_mul]
      rw [hNe, Ideal.map_pow]
      exact Ideal.pow_mem_pow h1' _
    obtain ⟨d, hd, hcd⟩ := conductor_mul_mem_map c hcT _ _ h2'
    have h3 : a * b = c * d := hinj (by
      rw [map_mul, map_mul, ha, hb, ← hcd, mul_pow]
      ring)
    rw [← map_mul, h3, ← IsLocalization.AtPrime.map_eq_maximalIdeal p A, ← Ideal.map_pow]
    exact Ideal.mem_map_of_mem _ (Ideal.mul_mem_left _ _ hd)
  rcases h2 s _ _ _ hA1 hA2 hA3 with h | h | h
  · exact h (hprod g1 g2 a1 a2 t12 (by omega) ht12 ha1.symm ha2.symm)
  · exact h (hprod g1 g3 a1 a3 t13 (by omega) ht13 ha1.symm ha3.symm)
  · exact h (hprod g2 g3 a2 a3 t23 (by omega) ht23 ha2.symm ha3.symm)

/-- In a Noetherian local normal domain whose maximal ideal is the only prime containing some
element of it, the order along the maximal ideal is superadditive on products. -/
theorem mul_notMem_pow_of_unique_prime {W : Type*} [CommRing W] [IsDomain W] [IsLocalRing W]
    [IsNoetherianRing W] [IsIntegrallyClosed W] (r : W) (hr : r ∈ maximalIdeal W)
    (hQ : ∀ Q : Ideal W, Q.IsPrime → r ∈ Q → Q = maximalIdeal W)
    (t : ℕ) (ht : 1 ≤ t) (x y : W) (hx : x ∉ maximalIdeal W ^ t) (hy : y ∉ maximalIdeal W ^ t) :
    x * y ∉ maximalIdeal W ^ (2 * t) := by
  intro hxy
  by_cases hfield : IsField W
  · have hbot : maximalIdeal W = ⊥ := IsLocalRing.isField_iff_maximalIdeal_eq.1 hfield
    have hb : ∀ j : ℕ, j ≠ 0 → maximalIdeal W ^ j = ⊥ := fun j hj => by
      rw [hbot, ← Ideal.zero_eq_bot]
      exact zero_pow hj
    rw [hb t (by omega)] at hx hy
    rw [hb (2 * t) (by omega)] at hxy
    simp only [Ideal.mem_bot] at hx hy hxy
    exact (mul_ne_zero hx hy) hxy
  have hne : maximalIdeal W ≠ ⊥ := fun h => hfield (IsLocalRing.isField_iff_maximalIdeal_eq.2 h)
  have hmin : maximalIdeal W ∈ (Ideal.span {r}).minimalPrimes :=
    ⟨⟨inferInstance, (Ideal.span_singleton_le_iff_mem _).2 hr⟩, fun Q hQ' _ =>
      (hQ Q hQ'.1 (hQ'.2 (Ideal.mem_span_singleton_self r))).ge⟩
  have hht := Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes (Ideal.span {r}) _ hmin
  have huniq : ∃! Q : Ideal W, Q ≠ ⊥ ∧ Q.IsPrime := by
    refine ⟨maximalIdeal W, ⟨hne, inferInstance⟩, ?_⟩
    rintro Q ⟨hQne, hQp⟩
    by_contra hQn
    have hlt : Q < maximalIdeal W := lt_of_le_of_ne (le_maximalIdeal hQp.ne_top) hQn
    have hbotlt : (⊥ : Ideal W) < Q := bot_lt_iff_ne_bot.2 hQne
    have h1 := Ideal.height_strict_mono_of_isPrime hbotlt
    have h2 := Ideal.height_strict_mono_of_isPrime hlt
    have h3 : Q.height < 1 := lt_of_lt_of_le h2 hht
    rw [Order.lt_one_iff] at h3
    rw [h3] at h1
    exact not_lt_zero h1
  have h4 : IsIntegrallyClosed W ∧ ∃! Q : Ideal W, Q ≠ ⊥ ∧ Q.IsPrime := ⟨inferInstance, huniq⟩
  have hDVR : IsDiscreteValuationRing W :=
    ((IsDiscreteValuationRing.TFAE W hfield).out 1 4).mpr h4
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible W
  rw [hϖ.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hx hy hxy
  rw [pow_dvd_iff_le_emultiplicity] at hx hy hxy
  rw [emultiplicity_mul hϖ.prime] at hxy
  push Not at hx hy
  generalize emultiplicity ϖ x = α at *
  generalize emultiplicity ϖ y = β at *
  lift α to ℕ using ne_top_of_lt hx
  lift β to ℕ using ne_top_of_lt hy
  norm_cast at *
  omega

/-- Under conditions (1) and (3) of `completion_node_facts`, a finite extension with a conductor
element, normal at the primes over `p`, has a second prime over `p`. -/
theorem primes_over_exists_other {R A T : Type*} [CommRing R] [CommRing A] [IsLocalRing A]
    [IsNoetherianRing A] [Algebra R A] [CommRing T] [IsNoetherianRing T] [Algebra R T]
    [Algebra.IsIntegral R T] (p : Ideal R) [p.IsMaximal] [IsLocalization.AtPrime A p]
    (hinj : Function.Injective (algebraMap R T))
    (c : R) (hc : algebraMap R T c ∈ nonZeroDivisors T)
    (hcT : ∀ t : T, ∃ a : R, algebraMap R T c * t = algebraMap R T a)
    (hnorm : ∀ P : Ideal T, ∀ _ : P.IsPrime, P.comap (algebraMap R T) = p →
      IsDomain (Localization.AtPrime P) ∧ IsIntegrallyClosed (Localization.AtPrime P))
    (h1 : ∃ s : ℕ, ∀ N : ℕ, ∃ a b : A, a ∉ maximalIdeal A ^ s ∧ b ∉ maximalIdeal A ^ s ∧
      a * b ∈ maximalIdeal A ^ N)
    (h3 : ∃ w ∈ maximalIdeal A, maximalIdeal A ^ 2 ≤ Ideal.span {w})
    (P0 : {P : PrimeSpectrum T // P.asIdeal.comap (algebraMap R T) = p}) :
    ∃ Q : {P : PrimeSpectrum T // P.asIdeal.comap (algebraMap R T) = p}, Q ≠ P0 := by
  by_contra hne
  push Not at hne
  obtain ⟨s1, h1⟩ := h1
  obtain ⟨w, hwm, hw⟩ := h3
  have hmap : p.map (algebraMap R A) = maximalIdeal A :=
    IsLocalization.AtPrime.map_eq_maximalIdeal p A
  have hmem : ∀ (n : ℕ) (a : R), algebraMap R A a ∈ maximalIdeal A ^ n →
      ∃ u, u ∉ p ∧ u * a ∈ p ^ n := by
    intro n a ha
    rw [← hmap, ← Ideal.map_pow] at ha
    exact (IsLocalization.algebraMap_mem_map_algebraMap_iff p.primeCompl A (p ^ n) a).1 ha
  have hιmem : ∀ (n : ℕ) (a : R), a ∈ p ^ n → algebraMap R A a ∈ maximalIdeal A ^ n := by
    intro n a ha
    rw [← hmap, ← Ideal.map_pow]
    exact Ideal.mem_map_of_mem _ ha
  obtain ⟨P, hPdef⟩ : ∃ P : Ideal T, P = P0.1.asIdeal := ⟨_, rfl⟩
  have hP : P.IsPrime := hPdef ▸ P0.1.2
  have hPc : P.comap (algebraMap R T) = p := hPdef ▸ P0.2
  have hint : (algebraMap R T).IsIntegral := fun x => Algebra.IsIntegral.isIntegral x
  have hPmax : P.IsMaximal :=
    Ideal.isMaximal_of_isIntegral_of_isMaximal_comap _ hint P (hPc ▸ inferInstance)
  have hall : ∀ Q : Ideal T, Q.IsPrime → Q.comap (algebraMap R T) = p → Q = P := by
    intro Q hQ hQc
    have := hne ⟨⟨Q, hQ⟩, hQc⟩
    rw [hPdef, ← this]
  obtain ⟨hdom, hic⟩ := hnorm P hP hPc
  let W := Localization.AtPrime P
  have hWN : IsNoetherianRing W := IsLocalization.isNoetherianRing P.primeCompl W inferInstance
  let ρ : R →+* W := (algebraMap T W).comp (algebraMap R T)
  have hρp : ∀ x ∈ p, ρ x ∈ maximalIdeal W := by
    intro x hx
    have hxP : algebraMap R T x ∈ P := by
      have : x ∈ P.comap (algebraMap R T) := by rw [hPc]; exact hx
      exact this
    exact (IsLocalization.AtPrime.to_map_mem_maximal_iff W P _).2 hxP
  have hρpow : ∀ (n : ℕ) (x : R), x ∈ p ^ n → ρ x ∈ maximalIdeal W ^ n := by
    intro n x hx
    have hle : p ≤ Ideal.comap ρ (maximalIdeal W) := hρp
    exact Ideal.le_comap_pow ρ n (Ideal.pow_right_mono hle n hx)
  have hρu : ∀ u, u ∉ p → IsUnit (ρ u) := by
    intro u hu
    have huP : algebraMap R T u ∉ P := fun h => hu (by
      have h' : u ∈ P.comap (algebraMap R T) := h
      rwa [hPc] at h')
    exact IsLocalization.map_units W (⟨_, huP⟩ : P.primeCompl)
  obtain ⟨⟨r0, u0⟩, hr0⟩ := IsLocalization.surj p.primeCompl w
  have hu0 : IsUnit (algebraMap R A (u0 : R)) := IsLocalization.map_units A u0
  have hr0p : r0 ∈ p := by
    have h4 : algebraMap R A r0 ∈ maximalIdeal A ^ 1 := by
      rw [pow_one, ← hr0]
      exact Ideal.mul_mem_right _ _ hwm
    obtain ⟨u, hu, hur⟩ := hmem 1 r0 h4
    rw [pow_one] at hur
    exact ((inferInstance : p.IsMaximal).isPrime.mem_or_mem hur).resolve_left hu
  have hsq : ∀ z ∈ p, ∃ u, u ∉ p ∧ u * z ^ 2 ∈ Ideal.span {r0} := by
    intro z hz
    have h4 : algebraMap R A z ^ 2 ∈ maximalIdeal A ^ 2 :=
      Ideal.pow_mem_pow (by rw [← hmap]; exact Ideal.mem_map_of_mem _ hz) 2
    obtain ⟨x, hx⟩ := Ideal.mem_span_singleton'.1 (hw h4)
    obtain ⟨v, hv⟩ := hu0.exists_right_inv
    refine (IsLocalization.algebraMap_mem_map_algebraMap_iff p.primeCompl A _ _).1 ?_
    rw [Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton]
    refine ⟨v * x, ?_⟩
    rw [map_pow, ← hx, ← hr0]
    linear_combination (-(x * w)) * hv
  have hQeq : ∀ Q : Ideal W, Q.IsPrime → ρ r0 ∈ Q → Q = maximalIdeal W := by
    intro Q hQ hr
    have hQ0 : (Q.comap (algebraMap T W)).IsPrime := Ideal.IsPrime.comap _
    have hQ0P : Q.comap (algebraMap T W) ≤ P := by
      intro x hx
      by_contra hxP
      exact hQ.ne_top (Ideal.eq_top_of_isUnit_mem _ hx
        (IsLocalization.map_units W (⟨x, hxP⟩ : P.primeCompl)))
    have hle : (Q.comap (algebraMap T W)).comap (algebraMap R T) ≤ p := by
      rw [← hPc]
      exact Ideal.comap_mono hQ0P
    have hcomap : (Q.comap (algebraMap T W)).comap (algebraMap R T) = p := by
      refine le_antisymm hle fun z hz => ?_
      obtain ⟨u, hu, hmemu⟩ := hsq z hz
      have hprime : ((Q.comap (algebraMap T W)).comap (algebraMap R T)).IsPrime :=
        Ideal.IsPrime.comap _
      have hsp : Ideal.span {r0} ≤ (Q.comap (algebraMap T W)).comap (algebraMap R T) :=
        (Ideal.span_singleton_le_iff_mem _).2 hr
      rcases hprime.mem_or_mem (hsp hmemu) with h | h
      · exact (hu (hle h)).elim
      · exact hprime.mem_of_pow_mem 2 h
    have hQP := hall _ hQ0 hcomap
    refine le_antisymm (le_maximalIdeal hQ.ne_top) ?_
    have hn : maximalIdeal W = P.map (algebraMap T W) :=
      Localization.AtPrime.map_eq_maximalIdeal.symm
    rw [hn]
    exact (Ideal.map_mono hQP.ge).trans Ideal.map_comap_le
  have hcnzd : c ∈ nonZeroDivisors R := by
    refine mem_nonZeroDivisors_iff_right.2 fun y hy => hinj ?_
    have h0 : algebraMap R T y * algebraMap R T c = 0 := by rw [← map_mul, hy, map_zero]
    rw [map_zero]
    exact (mem_nonZeroDivisors_iff_right.1 hc) _ h0
  have hιc : algebraMap R A c ∈ nonZeroDivisors A :=
    IsLocalization.map_nonZeroDivisors_le p.primeCompl A (Submonoid.mem_map_of_mem _ hcnzd)
  obtain ⟨k0, hk0⟩ := Ideal.exists_pow_inf_eq_pow_smul (maximalIdeal A)
    (Ideal.span {algebraMap R A c} : Submodule A A)
  have hcancel : ∀ x : A, algebraMap R A c * x ∈ maximalIdeal A ^ (s1 + k0 + 1) →
      x ∈ maximalIdeal A ^ s1 := by
    intro x hx
    have hin : algebraMap R A c * x ∈ (maximalIdeal A ^ (s1 + k0 + 1) • ⊤ : Submodule A A) ⊓
        (Ideal.span {algebraMap R A c} : Submodule A A) :=
      ⟨by simpa using hx, Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)⟩
    rw [hk0 _ (by omega)] at hin
    have hexp : s1 + k0 + 1 - k0 = s1 + 1 := by omega
    rw [hexp] at hin
    have hle : (maximalIdeal A ^ (s1 + 1) • ((maximalIdeal A ^ k0 • ⊤ : Submodule A A) ⊓
        (Ideal.span {algebraMap R A c} : Submodule A A))) ≤
        maximalIdeal A ^ (s1 + 1) * Ideal.span {algebraMap R A c} :=
      Submodule.smul_mono le_rfl inf_le_right
    obtain ⟨z, hz, hzeq⟩ := Ideal.mem_mul_span_singleton.1 (hle hin)
    have hzx : z = x := by
      have h0 : (z - x) * algebraMap R A c = 0 := by rw [sub_mul, hzeq]; ring
      exact sub_eq_zero.1 ((mem_nonZeroDivisors_iff_right.1 hιc) _ h0)
    exact hzx ▸ Ideal.pow_le_pow_right (by omega) hz
  obtain ⟨n1, hn1⟩ : ∃ n1, n1 = s1 + k0 + 1 := ⟨_, rfl⟩
  rw [← hn1] at hcancel
  have hIrad : ((p ^ n1).map (algebraMap R T)).radical = P := by
    apply le_antisymm
    · rw [hP.radical_le_iff, Ideal.map_le_iff_le_comap, hPc]
      exact Ideal.pow_le_self (by omega)
    · intro y hy
      have hyr : y ∈ (p.map (algebraMap R T)).radical := by
        rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
        rintro Q ⟨hle, hQ⟩
        have hQc : Q.comap (algebraMap R T) = p :=
          ((inferInstance : p.IsMaximal).eq_of_le (Ideal.IsPrime.comap _).ne_top
            (Ideal.map_le_iff_le_comap.1 hle)).symm
        rw [hall Q hQ hQc]
        exact hy
      obtain ⟨t, ht⟩ := hyr
      refine ⟨t * n1, ?_⟩
      rw [pow_mul, Ideal.map_pow]
      exact Ideal.pow_mem_pow ht n1
  obtain ⟨t0, ht0⟩ := Ideal.exists_radical_pow_le_of_fg ((p ^ n1).map (algebraMap R T))
    (IsNoetherian.noetherian _)
  rw [hIrad] at ht0
  have hprim : ((p ^ n1).map (algebraMap R T)).IsPrimary :=
    Ideal.isPrimary_of_isMaximal_radical (by rw [hIrad]; exact hPmax)
  have hAR : ∀ r : R, ρ r ∈ maximalIdeal W ^ t0 → algebraMap R A r ∈ maximalIdeal A ^ s1 := by
    intro r hr
    have hn : maximalIdeal W = P.map (algebraMap T W) :=
      Localization.AtPrime.map_eq_maximalIdeal.symm
    rw [hn, ← Ideal.map_pow] at hr
    obtain ⟨⟨x, σ⟩, hxσ⟩ := (IsLocalization.mem_map_algebraMap_iff P.primeCompl W).1 hr
    have hxσ' : algebraMap T W (algebraMap R T r * σ) = algebraMap T W x := by
      rw [map_mul]
      exact hxσ
    obtain ⟨τ, hτ⟩ := (IsLocalization.eq_iff_exists P.primeCompl W).1 hxσ'
    have hin : algebraMap R T r * ((τ : T) * σ) ∈ (p ^ n1).map (algebraMap R T) := by
      have : algebraMap R T r * ((τ : T) * σ) = τ * x := by rw [← hτ]; ring
      rw [this]
      exact Ideal.mul_mem_left _ _ (ht0 x.2)
    rcases (Ideal.isPrimary_iff.1 hprim).2 hin with h | h
    · obtain ⟨b, hb, hcb⟩ := conductor_mul_mem_map c hcT _ _ h
      have hcr : c * r = b := hinj (by rw [map_mul]; exact hcb)
      apply hcancel
      rw [← map_mul, hcr]
      exact hιmem _ _ hb
    · rw [hIrad] at h
      exact ((P.primeCompl.mul_mem τ.2 σ.2 : _) h).elim
  obtain ⟨a, b, ha, hb, hab⟩ := h1 (2 * (t0 + 1))
  obtain ⟨⟨ra, ua⟩, hua⟩ := IsLocalization.surj p.primeCompl a
  obtain ⟨⟨rb, ub⟩, hub⟩ := IsLocalization.surj p.primeCompl b
  have hraW : ρ ra ∉ maximalIdeal W ^ (t0 + 1) := by
    intro h
    have h4 := hAR ra (Ideal.pow_le_pow_right (by omega) h)
    rw [← hua] at h4
    exact ha ((Ideal.mul_unit_mem_iff_mem _ (IsLocalization.map_units A ua)).1 h4)
  have hrbW : ρ rb ∉ maximalIdeal W ^ (t0 + 1) := by
    intro h
    have h4 := hAR rb (Ideal.pow_le_pow_right (by omega) h)
    rw [← hub] at h4
    exact hb ((Ideal.mul_unit_mem_iff_mem _ (IsLocalization.map_units A ub)).1 h4)
  have hprod : ρ ra * ρ rb ∈ maximalIdeal W ^ (2 * (t0 + 1)) := by
    have h4 : algebraMap R A (ra * rb) ∈ maximalIdeal A ^ (2 * (t0 + 1)) := by
      rw [map_mul, ← hua, ← hub]
      have : a * algebraMap R A (ua : R) * (b * algebraMap R A (ub : R)) =
          a * b * (algebraMap R A (ua : R) * algebraMap R A (ub : R)) := by ring
      rw [this]
      exact Ideal.mul_mem_right _ _ hab
    obtain ⟨u, hu, huA⟩ := hmem _ _ h4
    have h5 := hρpow _ _ huA
    rw [map_mul, map_mul] at h5
    exact (Ideal.unit_mul_mem_iff_mem _ (hρu u hu)).1 h5
  exact mul_notMem_pow_of_unique_prime (ρ r0) (hρp r0 hr0p) hQeq (t0 + 1) (by omega) _ _
    hraW hrbW hprod

/-- A finite birational extension `T` of `R`, normal at the primes over a maximal ideal `p` whose
local ring has completion `k[[u,v]]/(uv)`, has exactly two primes over `p`. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.two_branches_and_residue_maps.two_primes_over"]
theorem two_primes_over_of_completion_node
    {k R A T : Type*} [Field k] [CommRing R] [CommRing A] [IsLocalRing A]
    [IsNoetherianRing A] [Algebra R A] [CommRing T] [IsNoetherianRing T] [Algebra R T]
    [Algebra.IsIntegral R T]
    (p : Ideal R) [p.IsMaximal] [IsLocalization.AtPrime A p]
    (hinj : Function.Injective (algebraMap R T))
    (c : R) (hc : algebraMap R T c ∈ nonZeroDivisors T)
    (hcT : ∀ t : T, ∃ a : R, algebraMap R T c * t = algebraMap R T a)
    (hnorm : ∀ P : Ideal T, ∀ _ : P.IsPrime, P.comap (algebraMap R T) = p →
      IsDomain (Localization.AtPrime P) ∧ IsIntegrallyClosed (Localization.AtPrime P))
    (e : AdicCompletion (maximalIdeal A) A ≃+*
      (MvPowerSeries (Fin 2) k ⧸ Ideal.span
        ({MvPowerSeries.X (σ := Fin 2) (R := k) 0 * MvPowerSeries.X (σ := Fin 2) (R := k) 1} :
          Set (MvPowerSeries (Fin 2) k)))) :
    Nonempty (Fin 2 ≃ {P : PrimeSpectrum T // P.asIdeal.comap (algebraMap R T) = p}) := by
  obtain ⟨h1, h2, h3⟩ := completion_node_facts e
  obtain ⟨Q0, hQ0, hQ0u⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := T) p
    (by rw [(RingHom.injective_iff_ker_eq_bot _).1 hinj]; exact bot_le)
  let P0 : {P : PrimeSpectrum T // P.asIdeal.comap (algebraMap R T) = p} :=
    ⟨⟨Q0, hQ0.isPrime⟩, hQ0u⟩
  obtain ⟨P1, hP1⟩ := primes_over_exists_other (A := A) p hinj c hc hcT hnorm h1 h3 P0
  have hdom : ∀ P : {P : PrimeSpectrum T // P.asIdeal.comap (algebraMap R T) = p},
      IsDomain (Localization.AtPrime P.1.asIdeal) := fun P => (hnorm _ P.1.2 P.2).1
  have hfin2 : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
  refine ⟨Equiv.ofBijective ![P0, P1] ⟨?_, ?_⟩⟩
  · intro i j hij
    rcases hfin2 i with rfl | rfl <;> rcases hfin2 j with rfl | rfl
    · rfl
    · exact (hP1 (show P0 = P1 from hij).symm).elim
    · exact (hP1 (show P1 = P0 from hij)).elim
    · rfl
  · intro Q
    by_cases h0 : Q = P0
    · exact ⟨0, h0.symm⟩
    by_cases h1' : Q = P1
    · exact ⟨1, h1'.symm⟩
    exact (primes_over_no_three (A := A) p hinj c hc hcT hdom h2 P0 P1 Q
      (Ne.symm hP1) (Ne.symm h0) (Ne.symm h1')).elim

end HodgeAtoms
