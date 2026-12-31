module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.tightly_toroidal_complete_bridge.facet_ideal_inter
public import Mathlib.RingTheory.LocalRing.Defs
public import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.Algebra.MonoidAlgebra.Support
import Mathlib.RingTheory.Ideal.Maximal
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic

public section

namespace HodgeAtoms

variable {K : Type*} [Field K] {n : ℕ}
  {J1 J2 : Type*} [Fintype J1] [DecidableEq J1] [Fintype J2] [DecidableEq J2]
  {l1 : J1 → (Fin n → ℤ) →+ ℤ} {l2 : J2 → (Fin n → ℤ) →+ ℤ}
  {S1 S2 : AddSubmonoid (Fin n → ℤ)} {sf1 xx1 : J1 → Fin n → ℤ} {sf2 xx2 : J2 → Fin n → ℤ}
  {A : Type*} [CommRing A] [IsDomain A] [IsLocalRing A] [IsNoetherianRing A]
  [Algebra (AddMonoidAlgebra K S1) A] [Algebra (AddMonoidAlgebra K S2) A]

/-- Same boundary implies divisibility: in a local domain `A` carrying maps from
the two facet monoid algebras, if at every prime of `A` either all monomials of
the first chart lie outside the prime or all monomials of the second do, then
every monomial of the first chart divides a monomial of the second. -/
theorem exists_dvd_single_of_sameBoundary
    (hS1 : ∀ x, x ∈ S1 ↔ ∀ j, 0 ≤ l1 j x)
    (hS2 : ∀ x, x ∈ S2 ↔ ∀ j, 0 ≤ l2 j x)
    (hsfS2 : ∀ j, sf2 j ∈ S2) (hsf02 : ∀ j, l2 j (sf2 j) = 0)
    (hsfpos2 : ∀ j k, k ≠ j → 0 < l2 k (sf2 j)) (hxx2 : ∀ j, l2 j (xx2 j) = 1)
    (hbd : ∀ p : Ideal A, p.IsPrime →
      ((∀ x (hx : x ∈ S1),
        algebraMap (AddMonoidAlgebra K S1) A
            (AddMonoidAlgebra.single ⟨x, hx⟩ (1 : K)) ∉ p) ↔
       (∀ y (hy : y ∈ S2),
        algebraMap (AddMonoidAlgebra K S2) A
            (AddMonoidAlgebra.single ⟨y, hy⟩ (1 : K)) ∉ p)))
    (x : Fin n → ℤ) (hx : x ∈ S1) :
    ∃ t, ∃ ht : t ∈ S2,
      algebraMap (AddMonoidAlgebra K S1) A
          (AddMonoidAlgebra.single ⟨x, hx⟩ (1 : K)) ∣
        algebraMap (AddMonoidAlgebra K S2) A
          (AddMonoidAlgebra.single ⟨t, ht⟩ (1 : K)) := by
  classical
  let χ1 : S1 → A := fun y =>
    algebraMap (AddMonoidAlgebra K S1) A (AddMonoidAlgebra.single y (1 : K))
  let χ2 : S2 → A := fun y =>
    algebraMap (AddMonoidAlgebra K S2) A (AddMonoidAlgebra.single y (1 : K))
  have hχ2mul : ∀ (a : S2) (b : S2), χ2 (a + b) = χ2 a * χ2 b := by
    intro a b
    show algebraMap (AddMonoidAlgebra K S2) A
        (AddMonoidAlgebra.single (a + b) (1 : K)) =
      algebraMap (AddMonoidAlgebra K S2) A (AddMonoidAlgebra.single a (1 : K)) *
        algebraMap (AddMonoidAlgebra K S2) A (AddMonoidAlgebra.single b (1 : K))
    rw [← map_mul, AddMonoidAlgebra.single_mul_single, mul_one]
  have hχ2pow : ∀ (a : S2) (m : ℕ),
      (χ2 a) ^ m = χ2 (m • a) := by
    intro a m
    show (algebraMap (AddMonoidAlgebra K S2) A
        (AddMonoidAlgebra.single a (1 : K))) ^ m =
      algebraMap (AddMonoidAlgebra K S2) A (AddMonoidAlgebra.single (m • a) (1 : K))
    rw [← map_pow, AddMonoidAlgebra.single_pow, one_pow]
  by_cases hJ2 : Nonempty J2
  · obtain ⟨j0⟩ := hJ2
    obtain ⟨N, hN⟩ := facet_common_uniform (l := l2) hS2 (hsf02 j0)
      (fun k hk => hsfpos2 j0 k hk) {xx2 j0}
    have hxxN : xx2 j0 + N • sf2 j0 ∈ S2 :=
      hN _ (Finset.mem_singleton_self _) (by rw [hxx2 j0]; exact zero_le_one)
    set t0 := (∑ j, sf2 j) + (xx2 j0 + N • sf2 j0) with ht0def
    have ht0S : t0 ∈ S2 := add_mem (sum_mem fun j _ => hsfS2 j) hxxN
    have ht0pos : ∀ k, 0 < l2 k t0 := by
      intro k
      have hsumge : ∀ j, 0 ≤ l2 k (sf2 j) := fun j => (hS2 _).mp (hsfS2 j) k
      have htail2 : l2 k (xx2 j0 + N • sf2 j0) =
          l2 k (xx2 j0) + (N : ℤ) * l2 k (sf2 j0) := by
        rw [map_add, map_nsmul, nsmul_eq_mul]
      have htail : 0 ≤ l2 k (xx2 j0) + (N : ℤ) * l2 k (sf2 j0) := by
        rw [← htail2]
        exact (hS2 _).mp hxxN k
      have hval : l2 k t0 = (∑ j, l2 k (sf2 j)) +
          (l2 k (xx2 j0) + (N : ℤ) * l2 k (sf2 j0)) := by
        rw [ht0def, map_add, map_sum, htail2]
      by_cases hk : k = j0
      · subst hk
        have h1 : l2 k (xx2 k) + (N : ℤ) * l2 k (sf2 k) = 1 := by
          rw [hxx2 k, hsf02 k]; simp
        rw [hval, h1]
        have hsum0 : 0 ≤ ∑ j, l2 k (sf2 j) :=
          Finset.sum_nonneg fun j _ => hsumge j
        omega
      · have hle1 : l2 k (sf2 j0) ≤ ∑ j, l2 k (sf2 j) :=
          Finset.single_le_sum (fun j _ => hsumge j) (Finset.mem_univ j0)
        have hpos := hsfpos2 j0 k hk
        rw [hval]
        omega
    have hkey : ∀ p : Ideal A, p.IsPrime → χ1 ⟨x, hx⟩ ∈ p →
        χ2 ⟨t0, ht0S⟩ ∈ p := by
      intro p hp hxp
      haveI := hp
      have hnot1 : ¬ (∀ y (hy : y ∈ S1),
          algebraMap (AddMonoidAlgebra K S1) A
              (AddMonoidAlgebra.single ⟨y, hy⟩ (1 : K)) ∉ p) := by
        intro hall
        exact hall x hx hxp
      have hnot2 : ¬ (∀ y (hy : y ∈ S2),
          algebraMap (AddMonoidAlgebra K S2) A
              (AddMonoidAlgebra.single ⟨y, hy⟩ (1 : K)) ∉ p) :=
        fun h2 => hnot1 ((hbd p hp).mpr h2)
      push Not at hnot2
      obtain ⟨y, hy, hyp⟩ := hnot2
      have hyp' : χ2 ⟨y, hy⟩ ∈ p := hyp
      obtain ⟨M, hMpos, hMmem⟩ : ∃ M : ℕ, 0 < M ∧ M • t0 - y ∈ S2 := by
        refine ⟨(∑ k, (l2 k y).natAbs) + 1, Nat.succ_pos _, ?_⟩
        rw [hS2]
        intro k
        have ht0k := ht0pos k
        have hle1 : (l2 k y).natAbs ≤ ∑ k', (l2 k' y).natAbs :=
          Finset.single_le_sum (f := fun k' => (l2 k' y).natAbs)
            (fun k' _ => Nat.zero_le _) (Finset.mem_univ k)
        have hval : l2 k (((∑ k', (l2 k' y).natAbs) + 1) • t0 - y) =
            (((∑ k', (l2 k' y).natAbs) + 1 : ℕ) : ℤ) * l2 k t0 - l2 k y := by
          rw [map_sub, map_nsmul, nsmul_eq_mul]
        rw [hval]
        have hcast : ((l2 k y).natAbs : ℤ) ≤
            (((∑ k', (l2 k' y).natAbs) + 1 : ℕ) : ℤ) := by
          have hle : (l2 k y).natAbs ≤ (∑ k', (l2 k' y).natAbs) + 1 :=
            Nat.le_succ_of_le hle1
          exact_mod_cast hle
        have hle2 : (((∑ k', (l2 k' y).natAbs) + 1 : ℕ) : ℤ) ≤
            (((∑ k', (l2 k' y).natAbs) + 1 : ℕ) : ℤ) * l2 k t0 :=
          le_mul_of_one_le_right (by positivity) (by omega)
        have habs : l2 k y ≤ ((l2 k y).natAbs : ℤ) := Int.le_natAbs
        omega
      have hMt0 : M • t0 ∈ S2 := nsmul_mem ht0S _
      have hχsplit : χ2 ⟨M • t0, hMt0⟩ = χ2 ⟨M • t0 - y, hMmem⟩ * χ2 ⟨y, hy⟩ := by
        have hsub : (⟨M • t0 - y, hMmem⟩ : S2) + ⟨y, hy⟩ =
            (⟨M • t0, hMt0⟩ : S2) :=
          Subtype.ext (sub_add_cancel _ _)
        have h := hχ2mul ⟨M • t0 - y, hMmem⟩ ⟨y, hy⟩
        rw [hsub] at h
        exact h
      have hpowp : (χ2 ⟨t0, ht0S⟩) ^ M ∈ p := by
        have h1 : (χ2 ⟨t0, ht0S⟩) ^ M = χ2 ⟨M • t0, hMt0⟩ := by
          rw [hχ2pow]
          congr 1
        rw [h1, hχsplit]
        exact Ideal.mul_mem_left _ _ hyp'
      exact (hp.pow_mem_iff_mem M hMpos).mp hpowp
    by_cases hdvd : ∃ M : ℕ, χ1 ⟨x, hx⟩ ∣ (χ2 ⟨t0, ht0S⟩) ^ M
    · obtain ⟨M, hM⟩ := hdvd
      refine ⟨M • t0, nsmul_mem ht0S _, ?_⟩
      have h1 : (χ2 ⟨t0, ht0S⟩) ^ M =
          algebraMap (AddMonoidAlgebra K S2) A
            (AddMonoidAlgebra.single ⟨M • t0, nsmul_mem ht0S _⟩ (1 : K)) := by
        rw [show (χ2 ⟨t0, ht0S⟩) ^ M = χ2 (M • ⟨t0, ht0S⟩) from hχ2pow _ _]
        show algebraMap (AddMonoidAlgebra K S2) A
            (AddMonoidAlgebra.single (M • ⟨t0, ht0S⟩) (1 : K)) =
          algebraMap (AddMonoidAlgebra K S2) A
            (AddMonoidAlgebra.single ⟨M • t0, nsmul_mem ht0S _⟩ (1 : K))
        have hsub : (M • ⟨t0, ht0S⟩ : S2) = ⟨M • t0, nsmul_mem ht0S _⟩ :=
          Subtype.ext (by simp)
        rw [hsub]
      rw [← h1]
      exact hM
    · exfalso
      have hdisj : Disjoint (↑(Ideal.span {χ1 ⟨x, hx⟩}) : Set A)
          (↑(Submonoid.powers (χ2 ⟨t0, ht0S⟩)) : Set A) := by
        rw [Set.disjoint_left]
        intro a haI haS
        obtain ⟨M, hM⟩ := (Submonoid.mem_powers_iff _ _).mp haS
        refine hdvd ⟨M, ?_⟩
        rw [hM]
        exact Ideal.mem_span_singleton.mp haI
      obtain ⟨p, hp, hle, hdisjp⟩ :=
        Ideal.exists_le_prime_disjoint _ _ hdisj
      have hχ1p : χ1 ⟨x, hx⟩ ∈ p :=
        hle (Ideal.mem_span_singleton_self _)
      have hχ2p : χ2 ⟨t0, ht0S⟩ ∈ p := hkey p hp hχ1p
      exact Set.disjoint_left.mp hdisjp hχ2p
        ((Submonoid.mem_powers_iff _ _).mpr ⟨1, pow_one _⟩)
  · haveI : IsEmpty J2 := ⟨fun j => hJ2 ⟨j⟩⟩
    have hS2top : ∀ z : Fin n → ℤ, z ∈ S2 :=
      fun z => (hS2 z).mpr fun j => (IsEmpty.false j).elim
    have hunit : ∀ y (hy : y ∈ S2), IsUnit (χ2 ⟨y, hy⟩) := by
      intro y hy
      have h1 : (AddMonoidAlgebra.single (⟨y, hy⟩ : S2) (1 : K)) *
          AddMonoidAlgebra.single (⟨-y, hS2top _⟩ : S2) (1 : K) = 1 := by
        rw [AddMonoidAlgebra.single_mul_single, mul_one]
        have hsub : (⟨y, hy⟩ : S2) + ⟨-y, hS2top _⟩ = 0 :=
          Subtype.ext (add_neg_cancel y)
        rw [hsub]
        exact single_zero_one_eq_one
      have hu : IsUnit (AddMonoidAlgebra.single (⟨y, hy⟩ : S2) (1 : K)) :=
        ⟨Units.mkOfMulEqOne _ _ h1, rfl⟩
      obtain ⟨U, hU⟩ := hu
      exact ⟨Units.map (algebraMap (AddMonoidAlgebra K S2) A).toMonoidHom U, by
        show algebraMap (AddMonoidAlgebra K S2) A U.val =
          algebraMap (AddMonoidAlgebra K S2) A
            (AddMonoidAlgebra.single ⟨y, hy⟩ (1 : K))
        rw [hU]⟩
    have hχxunit : IsUnit (χ1 ⟨x, hx⟩) := by
      by_contra hnu
      have hmem : χ1 ⟨x, hx⟩ ∈ IsLocalRing.maximalIdeal A :=
        (IsLocalRing.mem_maximalIdeal _).mpr (mem_nonunits_iff.mpr hnu)
      have hp : (IsLocalRing.maximalIdeal A).IsPrime := inferInstance
      have hnot1 : ¬ (∀ y (hy : y ∈ S1),
          algebraMap (AddMonoidAlgebra K S1) A
              (AddMonoidAlgebra.single ⟨y, hy⟩ (1 : K)) ∉
            IsLocalRing.maximalIdeal A) := by
        intro hall
        exact hall x hx hmem
      have hnot2 : ¬ (∀ y (hy : y ∈ S2),
          algebraMap (AddMonoidAlgebra K S2) A
              (AddMonoidAlgebra.single ⟨y, hy⟩ (1 : K)) ∉
            IsLocalRing.maximalIdeal A) :=
        fun h2 => hnot1 ((hbd _ hp).mpr h2)
      push Not at hnot2
      obtain ⟨y, hy, hyp⟩ := hnot2
      have hunit' : IsUnit (χ2 ⟨y, hy⟩) := hunit y hy
      exact (mem_nonunits_iff.mp
        ((IsLocalRing.mem_maximalIdeal _).mp hyp)) hunit'
    obtain ⟨u, hu⟩ := hχxunit
    refine ⟨0, zero_mem _, (u⁻¹ : Aˣ).val, ?_⟩
    show algebraMap (AddMonoidAlgebra K S2) A
        (AddMonoidAlgebra.single (⟨0, zero_mem S2⟩ : S2) (1 : K)) =
      χ1 ⟨x, hx⟩ * ((u⁻¹ : Aˣ) : A)
    have h0sub : (⟨0, zero_mem S2⟩ : S2) = 0 := rfl
    rw [h0sub, single_zero_one_eq_one, map_one, ← hu, Units.mul_inv]

end HodgeAtoms
