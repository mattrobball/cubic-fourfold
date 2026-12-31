module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.RingTheory.Valuation.Basic
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.Data.Finsupp.Weight

/-!
# The exponent of a cone

Given an ideal `I` in an algebra over a polynomial ring with monomial valuations, and a cone on
whose chart `I` is principal and whose coordinate functions are fractions of powers of `I`, there
is a monomial which realizes a power of `I` exactly along the rays of the cone.
-/

public section

open MvPolynomial

namespace HodgeAtoms

/-- **The exponent of a cone.** Let `R` be an algebra over `k[t_i]` with, for every weight `u`, an
additive valuation giving each monomial its weight, such that an element of order at least `n u`
for all `u` in a finite set lies in the ideal of the monomials meeting all these bounds. Let `G ⊆ U`
be finite sets of weights and `I` an ideal containing a monomial `t^K`. Suppose that there is
`g₀ ∈ I` dividing all of `I` on the chart of `G`, that every Laurent monomial `t^s` which is
nonnegative on `G` is a quotient of two elements of a power of `I`, the denominator generating that
power at the center of `∑ G`, and that every weight of `U` outside `G` is negative on some such `s`.
Then some monomial `t^a` has order at least `N` times that of `I` for all weights of `U`, with
equality exactly on `G`. -/
theorem exists_weight_exponent {k ι R : Type*} [CommRing k] [CommRing R]
    [Algebra (MvPolynomial ι k) R] [Fintype ι]
    (val : (ι → ℕ) → AddValuation R ℕ∞)
    (hmon : ∀ (u : ι → ℕ) (a : ι →₀ ℕ),
      val u (algebraMap (MvPolynomial ι k) R (monomial a 1)) = Finsupp.weight u a)
    (hinter : ∀ (G : Finset (ι → ℕ)) (n : (ι → ℕ) → ℕ) (g : R), (∀ u ∈ G, (n u : ℕ∞) ≤ val u g) →
      g ∈ (Ideal.span ((fun a => monomial a (1 : k)) ''
        {a | ∀ u ∈ G, n u ≤ Finsupp.weight u a})).map (algebraMap (MvPolynomial ι k) R))
    (U G : Finset (ι → ℕ)) (hGU : G ⊆ U) (I : Ideal R) (K : ι →₀ ℕ)
    (hK : algebraMap (MvPolynomial ι k) R (monomial K 1) ∈ I)
    (g₀ : R) (hg₀ : g₀ ∈ I)
    (hinv : ∀ g ∈ I, ∃ (M : ι →₀ ℕ) (P Q : R),
      (∀ u ∈ G, (Finsupp.weight u M : ℕ∞) ≤ val u P) ∧
      (∀ u ∈ G, (Finsupp.weight u M : ℕ∞) ≤ val u Q) ∧
      val (∑ u ∈ G, u) Q = Finsupp.weight (∑ u ∈ G, u) M ∧ g * Q = g₀ * P)
    (hup : ∀ s : ι → ℤ, (∀ u ∈ G, 0 ≤ ∑ i, s i * u i) →
      ∃ (N : ℕ) (h h' : R), h ∈ I ^ N ∧ h' ∈ I ^ N ∧
        val (∑ u ∈ G, u) h' = N • val (∑ u ∈ G, u) g₀ ∧
        algebraMap (MvPolynomial ι k) R
            (monomial (Finsupp.equivFunOnFinite.symm fun i => (-s i).toNat) 1) * h =
          algebraMap (MvPolynomial ι k) R
            (monomial (Finsupp.equivFunOnFinite.symm fun i => (s i).toNat) 1) * h')
    (hsep : ∀ u ∈ U, u ∉ G → ∃ s : ι → ℤ, (∀ u' ∈ G, 0 ≤ ∑ i, s i * u' i) ∧
      ∑ i, s i * u i < 0) :
    ∃ N : ℕ, 0 < N ∧ ∃ a : ι →₀ ℕ, ∀ u ∈ U,
      (N : ℕ∞) * (⨅ g ∈ I, val u g) ≤ Finsupp.weight u a ∧
      ((Finsupp.weight u a : ℕ∞) = N * (⨅ g ∈ I, val u g) ↔ u ∈ G) := by
  classical
  set φ := algebraMap (MvPolynomial ι k) R with hφ
  set v : ι → ℕ := ∑ u ∈ G, u with hv
  have hweight : ∀ a : ι →₀ ℕ, Finsupp.weight v a = ∑ u ∈ G, Finsupp.weight u a := by
    intro a
    simp only [Finsupp.weight_apply, Finsupp.sum, hv, Finset.sum_apply, Finset.smul_sum]
    exact Finset.sum_comm
  -- the elements of order at least `n` form an ideal
  have hideal : ∀ (u : ι → ℕ) (n : ℕ∞), ∃ J : Ideal R, ∀ g, g ∈ J ↔ n ≤ val u g := by
    intro u n
    refine ⟨{ carrier := {g | n ≤ val u g}
              add_mem' := fun {a b} ha hb => (le_min ha hb).trans ((val u).map_add a b)
              zero_mem' := by simp
              smul_mem' := fun c g hg => ?_ }, fun g => Iff.rfl⟩
    change n ≤ val u (c * g)
    rw [(val u).map_mul]
    exact le_add_left hg
  have hsuper : ∀ (g : R) (n : (ι → ℕ) → ℕ), (∀ u ∈ G, (n u : ℕ∞) ≤ val u g) →
      ((∑ u ∈ G, n u : ℕ) : ℕ∞) ≤ val v g := by
    intro g n hg
    obtain ⟨J, hJ⟩ := hideal v ((∑ u ∈ G, n u : ℕ) : ℕ∞)
    refine (hJ g).1 ?_
    refine (show _ ≤ J from ?_) (hinter G n g hg)
    rw [Ideal.map_le_iff_le_comap, Ideal.span_le]
    rintro _ ⟨a, ha, rfl⟩
    change φ (monomial a 1) ∈ J
    rw [hJ, hmon, hweight]
    exact_mod_cast Finset.sum_le_sum ha
  have hfin : ∀ (u : ι → ℕ), (⨅ g ∈ I, val u g) ≠ ⊤ := by
    intro u h
    have h1 : (⨅ g ∈ I, val u g) ≤ val u (φ (monomial K 1)) := iInf₂_le _ hK
    rw [h, hmon] at h1
    exact ENat.natCast_ne_top _ (top_le_iff.1 h1)
  have hex : ∀ u : ι → ℕ, ∃ m : ℕ, (⨅ g ∈ I, val u g) = m := fun u =>
    (ENat.ne_top_iff_exists.1 (hfin u)).imp fun _ h => h.symm
  choose m hm using hex
  have hmI : ∀ (u : ι → ℕ), ∀ g ∈ I, (m u : ℕ∞) ≤ val u g := by
    intro u g hg
    rw [← hm]
    exact iInf₂_le _ hg
  have hpow : ∀ (u : ι → ℕ) (N : ℕ), ∀ g ∈ I ^ N, ((N * m u : ℕ) : ℕ∞) ≤ val u g := by
    intro u N
    induction N with
    | zero => simp
    | succ N ih =>
      intro g hg
      rw [pow_succ] at hg
      obtain ⟨J, hJ⟩ := hideal u (((N + 1) * m u : ℕ) : ℕ∞)
      refine (hJ g).1 (Ideal.mul_le.2 (fun a ha b hb => (hJ _).2 ?_) hg)
      rw [(val u).map_mul, add_mul, one_mul, Nat.cast_add]
      exact add_le_add (ih a ha) (hmI u b hb)
  -- an element which is a unit at the center of `v` is a unit along each ray of `G`
  have hunit : ∀ (M : ι →₀ ℕ) (Q : R), (∀ u ∈ G, (Finsupp.weight u M : ℕ∞) ≤ val u Q) →
      val v Q = Finsupp.weight v M → ∀ u ∈ G, val u Q = Finsupp.weight u M := by
    intro M Q hQ hQv u hu
    refine le_antisymm (not_lt.1 fun hlt => ?_) (hQ u hu)
    have h1 := hsuper Q (fun w => Finsupp.weight w M + if w = u then 1 else 0) fun w hw => by
      split_ifs with h
      · subst h
        exact_mod_cast Order.add_one_le_of_lt hlt
      · simpa using hQ w hw
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos hu, ← hweight, hQv] at h1
    have h2 : Finsupp.weight v M + 1 ≤ Finsupp.weight v M := by exact_mod_cast h1
    omega
  -- `g₀` generates `I` along the rays of `G`
  have hg₀G : ∀ u ∈ G, val u g₀ = m u := by
    intro u hu
    refine le_antisymm ?_ (hmI u g₀ hg₀)
    rw [← hm]
    refine le_iInf₂ fun g hg => ?_
    obtain ⟨M, P, Q, hP, hQ, hQv, heq⟩ := hinv g hg
    have h1 := congrArg (val u) heq
    rw [(val u).map_mul, (val u).map_mul, hunit M Q hQ hQv u hu] at h1
    have h2 : val u g₀ + (Finsupp.weight u M : ℕ∞) ≤ val u g + Finsupp.weight u M := by
      rw [h1]
      gcongr
      exact hP u hu
    exact (ENat.addLECancellable_of_ne_top (ENat.natCast_ne_top _)).add_le_add_iff_right.1 h2
  have hg₀v : val v g₀ = ((∑ u ∈ G, m u : ℕ) : ℕ∞) := by
    obtain ⟨M, P, Q, hP, hQ, hQv, heq⟩ := hinv _ hK
    have hsum := hsuper g₀ m fun u hu => (hg₀G u hu).ge
    have h1 := congrArg (val v) heq
    rw [(val v).map_mul, (val v).map_mul, hmon, hQv] at h1
    have hPu : ∀ u ∈ G, ∃ p : ℕ, val u P = p ∧
        m u + p = Finsupp.weight u K + Finsupp.weight u M := by
      intro u hu
      have h2 := congrArg (val u) heq
      rw [(val u).map_mul, (val u).map_mul, hmon, hunit M Q hQ hQv u hu, hg₀G u hu] at h2
      have h3 : val u P ≠ ⊤ := fun h => by
        rw [h, add_top] at h2
        exact (WithTop.add_ne_top.2 ⟨ENat.natCast_ne_top _, ENat.natCast_ne_top _⟩) h2
      obtain ⟨p, hp⟩ := ENat.ne_top_iff_exists.1 h3
      rw [← hp] at h2
      exact ⟨p, hp.symm, by exact_mod_cast h2.symm⟩
    choose! p hp hpsum using hPu
    have hPv := hsuper P p fun u hu => (hp u hu).ge
    have htot : ∑ u ∈ G, m u + ∑ u ∈ G, p u =
        Finsupp.weight v K + Finsupp.weight v M := by
      rw [← Finset.sum_add_distrib, hweight, hweight, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl hpsum
    have h4 : val v g₀ ≠ ⊤ := fun h => by
      rw [h, top_add] at h1
      exact (WithTop.add_ne_top.2 ⟨ENat.natCast_ne_top _, ENat.natCast_ne_top _⟩) h1
    have h5 : val v P ≠ ⊤ := fun h => by
      rw [h, add_top] at h1
      exact (WithTop.add_ne_top.2 ⟨ENat.natCast_ne_top _, ENat.natCast_ne_top _⟩) h1
    obtain ⟨c, hc⟩ := ENat.ne_top_iff_exists.1 h4
    obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.1 h5
    rw [← hc] at hsum h1 ⊢
    rw [← hd] at hPv h1
    have h6 : ∑ u ∈ G, m u ≤ c := by exact_mod_cast hsum
    have h7 : ∑ u ∈ G, p u ≤ d := by exact_mod_cast hPv
    have h8 : Finsupp.weight v K + Finsupp.weight v M = c + d := by exact_mod_cast h1
    have h9 : c = ∑ u ∈ G, m u := by omega
    rw [h9]
  -- separating the rays outside `G`
  have hsepar : ∀ u ∈ U \ G, ∃ (N : ℕ) (h : R), h ∈ I ^ N ∧
      val v h = ((N * ∑ w ∈ G, m w : ℕ) : ℕ∞) ∧ ((N * m u + 1 : ℕ) : ℕ∞) ≤ val u h := by
    intro u hu
    obtain ⟨huU, huG⟩ := Finset.mem_sdiff.1 hu
    obtain ⟨s, hsG, hsu⟩ := hsep u huU huG
    obtain ⟨N, h, h', hh, hh', hh'v, heq⟩ := hup s hsG
    refine ⟨N, h', hh', ?_, ?_⟩
    · rw [hh'v, hg₀v, nsmul_eq_mul, Nat.cast_mul]
    have h1 := congrArg (val u) heq
    rw [(val u).map_mul, (val u).map_mul, hmon, hmon] at h1
    have h2 := hpow u N h hh
    have hw : ∀ a : ι → ℕ, Finsupp.weight u (Finsupp.equivFunOnFinite.symm a) =
        ∑ i, a i * u i := by
      intro a
      rw [Finsupp.weight_apply]
      exact Finsupp.sum_fintype (Finsupp.equivFunOnFinite.symm a) (fun i c => c • u i)
        (fun i => zero_smul ℕ (u i))
    have h3 : Finsupp.weight u (Finsupp.equivFunOnFinite.symm fun i => (s i).toNat) <
        Finsupp.weight u (Finsupp.equivFunOnFinite.symm fun i => (-s i).toNat) := by
      rw [hw, hw]
      have h4 : ∑ i, s i * u i = ((∑ i, (s i).toNat * u i : ℕ) : ℤ) -
          ((∑ i, (-s i).toNat * u i : ℕ) : ℤ) := by
        push_cast
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← sub_mul, Int.toNat_sub_toNat_neg]
      omega
    rcases eq_or_ne (val u h') ⊤ with htop | htop
    · rw [htop]
      exact le_top
    obtain ⟨c, hc⟩ := ENat.ne_top_iff_exists.1 htop
    rw [← hc] at h1 ⊢
    have h5 : val u h ≠ ⊤ := fun h => by
      rw [h, add_top] at h1
      exact (WithTop.add_ne_top.2 ⟨ENat.natCast_ne_top _, ENat.natCast_ne_top _⟩) h1.symm
    obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.1 h5
    rw [← hd] at h1 h2
    have h6 : N * m u ≤ d := by exact_mod_cast h2
    have h7 : Finsupp.weight u (Finsupp.equivFunOnFinite.symm fun i => (-s i).toNat) + d =
        Finsupp.weight u (Finsupp.equivFunOnFinite.symm fun i => (s i).toNat) + c := by
      exact_mod_cast h1
    have h8 : N * m u + 1 ≤ c := by omega
    exact_mod_cast h8
  choose! Nu hu' hhI hhv hhu using hsepar
  -- the product of the separating elements
  have hprod : ∀ (w : ι → ℕ) (T : Finset (ι → ℕ)), val w (∏ u ∈ T, hu' u) =
      ∑ u ∈ T, val w (hu' u) := by
    intro w T
    induction T using Finset.induction_on with
    | empty => simp
    | insert a T ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, (val w).map_mul, ih]
  have hpowprod : ∀ T : Finset (ι → ℕ), T ⊆ U \ G → ∏ u ∈ T, hu' u ∈ I ^ (∑ u ∈ T, Nu u) := by
    intro T
    induction T using Finset.induction_on with
    | empty => simp
    | insert a T ha ih =>
      intro hT
      rw [Finset.prod_insert ha, Finset.sum_insert ha, pow_add]
      exact Ideal.mul_mem_mul (hhI a (hT (Finset.mem_insert_self _ _)))
        (ih ((Finset.subset_insert _ _).trans hT))
  set N := 1 + ∑ u ∈ U \ G, Nu u with hN
  set g := g₀ * ∏ u ∈ U \ G, hu' u with hg
  have hgv : val v g = ((N * ∑ w ∈ G, m w : ℕ) : ℕ∞) := by
    rw [hg, (val v).map_mul, hprod, hg₀v, Finset.sum_congr rfl hhv, ← Nat.cast_sum,
      ← Finset.sum_mul, ← Nat.cast_add, hN, add_mul, one_mul]
  have hgu : ∀ u ∈ U, ((N * m u + (if u ∈ G then 0 else 1) : ℕ) : ℕ∞) ≤ val u g := by
    intro u hu
    split_ifs with huG
    · rw [add_zero]
      refine hpow u N g ?_
      rw [hN, pow_add, pow_one]
      exact Ideal.mul_mem_mul hg₀ (hpowprod _ Finset.Subset.rfl)
    · have huUG : u ∈ U \ G := Finset.mem_sdiff.2 ⟨hu, huG⟩
      rw [hg, (val u).map_mul, ← Finset.mul_prod_erase _ _ huUG, (val u).map_mul]
      have h1 : (((∑ w ∈ (U \ G).erase u, Nu w) * m u : ℕ) : ℕ∞) ≤
          val u (∏ w ∈ (U \ G).erase u, hu' w) :=
        hpow u _ _ (hpowprod _ (Finset.erase_subset _ _))
      have h2 : N * m u + 1 = m u + ((Nu u * m u + 1) +
          (∑ w ∈ (U \ G).erase u, Nu w) * m u) := by
        rw [hN, ← Finset.add_sum_erase _ _ huUG]
        ring
      rw [h2, Nat.cast_add, Nat.cast_add (Nu u * m u + 1)]
      exact add_le_add (hmI u g₀ hg₀) (add_le_add (hhu u huUG) h1)
  -- one of the monomials of `g` has the least weight
  have hga := hinter U (fun u => N * m u + (if u ∈ G then 0 else 1)) g hgu
  have hex : ∃ a : ι →₀ ℕ, (∀ u ∈ U, N * m u + (if u ∈ G then 0 else 1) ≤ Finsupp.weight u a) ∧
      Finsupp.weight v a ≤ N * ∑ w ∈ G, m w := by
    by_contra hcon
    push Not at hcon
    obtain ⟨J, hJ⟩ := hideal v ((N * ∑ w ∈ G, m w + 1 : ℕ) : ℕ∞)
    have h1 : g ∈ J := by
      refine (show _ ≤ J from ?_) hga
      rw [Ideal.map_le_iff_le_comap, Ideal.span_le]
      rintro _ ⟨a, ha, rfl⟩
      change φ (monomial a 1) ∈ J
      rw [hJ, hmon]
      exact_mod_cast hcon a ha
    rw [hJ, hgv] at h1
    have h2 : N * ∑ w ∈ G, m w + 1 ≤ N * ∑ w ∈ G, m w := by exact_mod_cast h1
    omega
  obtain ⟨a, ha, hav⟩ := hex
  have haG : ∀ u ∈ G, Finsupp.weight u a = N * m u := by
    intro u hu
    have hle : ∀ w ∈ G, N * m w ≤ Finsupp.weight w a := fun w hw => by
      have := ha w (hGU hw)
      rwa [if_pos hw, add_zero] at this
    have hsum : ∑ w ∈ G, N * m w = ∑ w ∈ G, Finsupp.weight w a := by
      refine le_antisymm (Finset.sum_le_sum hle) ?_
      rw [← hweight, ← Finset.mul_sum]
      exact hav
    exact ((Finset.sum_eq_sum_iff_of_le hle).1 hsum u hu).symm
  refine ⟨N, by omega, a, fun u hu => ?_⟩
  rw [hm]
  have h1 := ha u hu
  refine ⟨?_, ?_⟩
  · rw [← Nat.cast_mul]
    exact_mod_cast (Nat.le_add_right _ _).trans h1
  · rw [← Nat.cast_mul, Nat.cast_inj]
    refine ⟨fun h => ?_, haG u⟩
    by_contra huG
    rw [ite_eq_right huG, h] at h1
    omega

end HodgeAtoms
