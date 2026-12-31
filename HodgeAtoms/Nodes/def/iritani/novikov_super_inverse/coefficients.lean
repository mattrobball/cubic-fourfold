module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.novikov_super_inverse.sorted_products
public import TauCeti.RingTheory.NovikovSeries.Multiplication
public import Mathlib.Data.Finsupp.Antidiagonal
public import Mathlib.Data.Finsupp.Weight
import Mathlib.Algebra.BigOperators.Fin

public section

namespace HodgeAtoms

open TauCeti

set_option quotPrecheck false

variable {L D K : Type} [CommRing L] [AddCommMonoid D] [LinearOrder K]

local notation "𝓡[" p "," e "," L' "," D' "]" =>
  NovikovSeries (SuperMvPowerSeries p (AlgHom.id L' L')) D' e

local notation "mon[" V "," J "]" =>
  (List.map (fun i => V i ^ (J : K →₀ ℕ) i) ((J : K →₀ ℕ).support.sort)).prod

/-- There are finitely many ways of writing a class as a sum when the energy is positive away
from zero and has finite sublevel sets. -/
theorem finite_add_eq_of_energy {energy : D →+ ℝ} (hpos : ∀ β, β ≠ 0 → 0 < energy β)
    (hfin : ∀ C : ℝ, {d | energy d < C}.Finite) (d : D) :
    {q : D × D | q.1 + q.2 = d}.Finite := by
  have h0 (β : D) : 0 ≤ energy β := by
    rcases eq_or_ne β 0 with rfl | h
    · rw [map_zero]
    · exact (hpos β h).le
  refine ((hfin (energy d + 1)).prod (hfin (energy d + 1))).subset fun q hq => ?_
  have h : energy q.1 + energy q.2 = energy d := by rw [← map_add, hq]
  have h1 := h0 q.1
  have h2 := h0 q.2
  exact ⟨by show energy q.1 < _; linarith, by show energy q.2 < _; linarith⟩

/-- The coefficients of a finite sum of supercommuting power series. -/
theorem superCoeff_sum {par : K → ZMod 2} {I : Type*} (s : Finset I)
    (f : I → SuperMvPowerSeries par (AlgHom.id L L)) (n : K →₀ ℕ) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n :=
  map_sum ({ toFun := fun z => z.coeff n
             map_zero' := SuperMvPowerSeries.coeff_zero n
             map_add' := fun x y => SuperMvPowerSeries.coeff_add x y n } :
    SuperMvPowerSeries par (AlgHom.id L L) →+ L) f s

/-- The coefficients of a product of supercommuting power series over a commutative ring. -/
theorem superCoeff_mul {par : K → ZMod 2} (x y : SuperMvPowerSeries par (AlgHom.id L L))
    {n : K →₀ ℕ} (hn : OddSquarefree par n) :
    (x * y).coeff n = ∑ p ∈ Finset.antidiagonal n,
      ((-1 : ℤˣ) ^ koszulExponent par p.1 p.2) • (x.coeff p.1 * y.coeff p.2) := by
  rw [SuperMvPowerSeries.coeff_mul x y hn]
  refine Finset.sum_congr rfl fun p _ => ?_
  have h : (AlgHom.id L L) ^ oddDegree par p.1 = AlgHom.id L L := one_pow _
  rw [h, AlgHom.id_apply]

/-- The coefficients of a product of Novikov series of supercommuting power series. -/
theorem novikovSuper_coeff_mul {par : K → ZMod 2} {energy : D →+ ℝ}
    (x y : 𝓡[par, energy, L, D]) (d : D) (s : Finset (D × D))
    (hs : ∀ q, q ∈ s ↔ q.1 + q.2 = d) {n : K →₀ ℕ} (hn : OddSquarefree par n) :
    ((x * y).coeff d).coeff n = ∑ q ∈ s, ∑ p ∈ Finset.antidiagonal n,
      ((-1 : ℤˣ) ^ koszulExponent par p.1 p.2) •
        ((x.coeff q.1).coeff p.1 * (y.coeff q.2).coeff p.2) := by
  rw [NovikovSeries.coeff_mul_eq_sum (s := s) (fun p hp => (hs p).mp hp)
    fun u v huv _ _ => (hs (u, v)).mpr huv, superCoeff_sum]
  exact Finset.sum_congr rfl fun q _ => superCoeff_mul _ _ hn

/-- A nonzero coefficient of a product comes from nonzero coefficients of the factors. -/
theorem novikovSuper_exists_of_coeff_mul_ne_zero {par : K → ZMod 2} {energy : D →+ ℝ}
    {x y : 𝓡[par, energy, L, D]} {d : D} {n : K →₀ ℕ} (h : ((x * y).coeff d).coeff n ≠ 0) :
    ∃ d₁ d₂ n₁ n₂, d₁ + d₂ = d ∧ n₁ + n₂ = n ∧ (x.coeff d₁).coeff n₁ ≠ 0 ∧
      (y.coeff d₂).coeff n₂ ≠ 0 := by
  have hn : OddSquarefree par n := by
    by_contra hn
    exact h (SuperMvPowerSeries.coeff_eq_zero_of_not_oddSquarefree _ hn)
  rw [NovikovSeries.coeff_mul, superCoeff_sum] at h
  obtain ⟨q, hq, hq0⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [superCoeff_mul _ _ hn] at hq0
  obtain ⟨p, hp, hp0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hq0
  refine ⟨q.1, q.2, p.1, p.2, ((Set.Finite.mem_toFinset _).mp hq).1,
    Finset.mem_antidiagonal.mp hp, fun h0 => hp0 ?_, fun h0 => hp0 ?_⟩
  · rw [h0, zero_mul, smul_zero]
  · rw [h0, mul_zero, smul_zero]

/-- The coefficients of a monomial of a Novikov series ring. -/
theorem novikovSuper_coeff_single_ne_zero {par : K → ZMod 2} {energy : D →+ ℝ} {g d : D}
    {m n : K →₀ ℕ} {a : L}
    (h : ((NovikovSeries.single g (SuperMvPowerSeries.monomial par (AlgHom.id L L) m a) :
      𝓡[par, energy, L, D]).coeff d).coeff n ≠ 0) :
    d = g ∧ n = m ∧ ((NovikovSeries.single g (SuperMvPowerSeries.monomial par (AlgHom.id L L) m a) :
      𝓡[par, energy, L, D]).coeff d).coeff n = a := by
  have hd : d = g := by
    by_contra hd
    exact h (by rw [NovikovSeries.coeff_single_of_ne hd, SuperMvPowerSeries.coeff_zero])
  subst hd
  rw [NovikovSeries.coeff_single_same] at h ⊢
  have hn : n = m := by
    by_contra hn
    exact h (SuperMvPowerSeries.coeff_monomial_ne hn a)
  subst hn
  refine ⟨rfl, rfl, SuperMvPowerSeries.coeff_monomial_same ?_ a⟩
  by_contra hs
  exact h (SuperMvPowerSeries.coeff_eq_zero_of_not_oddSquarefree _ hs)

/-- A normal-ordered product at a monomial is the product of a list of as many of the
variables as the degree of the monomial. -/
theorem exists_list_sortedProd (J : K →₀ ℕ) : ∃ l : List K, l.length = J.degree ∧
    ∀ {A : Type} [Monoid A] (V : K → A), mon[V, J] = (l.map V).prod := by
  refine ⟨(J.support.sort).flatMap fun i => List.replicate (J i) i, ?_, fun {A} _ V => ?_⟩
  · have h (s : List K) :
        (s.flatMap fun i => List.replicate (J i) i).length = (s.map J).sum := by
      induction s with
      | nil => rfl
      | cons a s ih => rw [List.flatMap_cons, List.length_append, List.length_replicate, ih,
          List.map_cons, List.sum_cons]
    rw [h, ← List.sum_toFinset J (Finset.sort_nodup _ _), Finset.sort_toFinset]
    rfl
  · induction J.support.sort with
    | nil => rfl
    | cons a s ih => rw [List.map_cons, List.prod_cons, ih, List.flatMap_cons, List.map_append,
        List.prod_append, List.map_replicate, List.prod_replicate]

/-- **Length bound.** Let the constant coefficient of every series in the family vanish at the
class zero. If every nonzero class of energy at most `C` has energy at least `ε`, a product of
`N` members of the family has a nonzero coefficient at a class `d` of energy at most `C` and a
monomial `n` only if `N ε ≤ energy d + ε deg n`. -/
theorem novikovSuper_length_le {par : K → ZMod 2} {energy : D →+ ℝ}
    (hpos : ∀ β, β ≠ 0 → 0 < energy β) (V : K → 𝓡[par, energy, L, D])
    (hV : ∀ a, ((V a).coeff 0).coeff 0 = 0) {ε C : ℝ} (hε : 0 < ε)
    (hC : ∀ β, β ≠ 0 → energy β ≤ C → ε ≤ energy β) (l : List K) :
    ∀ (d : D) (n : K →₀ ℕ), energy d ≤ C → (((l.map V).prod).coeff d).coeff n ≠ 0 →
      (l.length : ℝ) * ε ≤ energy d + ε * (n.degree : ℝ) := by
  have h0 (β : D) : 0 ≤ energy β := by
    rcases eq_or_ne β 0 with rfl | h
    · rw [map_zero]
    · exact (hpos β h).le
  induction l with
  | nil =>
    intro d n _ _
    have h1 := h0 d
    have h2 : 0 ≤ ε * (n.degree : ℝ) := mul_nonneg hε.le (Nat.cast_nonneg _)
    rw [List.length_nil, Nat.cast_zero, zero_mul]
    linarith
  | cons a l ih =>
    intro d n hd hne
    rw [List.map_cons, List.prod_cons] at hne
    obtain ⟨d₁, d₂, n₁, n₂, hdd, hnn, h1, h2⟩ := novikovSuper_exists_of_coeff_mul_ne_zero hne
    have he : energy d₁ + energy d₂ = energy d := by rw [← map_add, hdd]
    have hn : (n.degree : ℝ) = n₁.degree + n₂.degree := by
      rw [← hnn, map_add, Nat.cast_add]
    have hd₁ := h0 d₁
    have hd₂ := h0 d₂
    have hl := ih d₂ n₂ (by linarith) h2
    have hkey : ε ≤ energy d₁ + ε * (n₁.degree : ℝ) := by
      rcases eq_or_ne d₁ 0 with rfl | hd0
      · have hn1 : n₁ ≠ 0 := fun h => h1 (by rw [h, hV])
        have h3 : (1 : ℝ) ≤ n₁.degree := by
          exact_mod_cast Nat.one_le_iff_ne_zero.mpr
            fun h => hn1 ((Finsupp.degree_eq_zero_iff _).mp h)
        nlinarith
      · have h3 := hC d₁ hd0 (by linarith)
        have h4 : 0 ≤ ε * (n₁.degree : ℝ) := mul_nonneg hε.le (Nat.cast_nonneg _)
        linarith
    rw [List.length_cons, Nat.cast_add, Nat.cast_one, hn]
    linarith

/-- **Finiteness of substitution.** When the constant coefficients of the substituted series
vanish at the class zero, only finitely many monomials contribute to a given coefficient. -/
theorem novikovSuper_monomials_finite [Finite K] {par : K → ZMod 2} {energy : D →+ ℝ}
    (hpos : ∀ β, β ≠ 0 → 0 < energy β) (hfin : ∀ C : ℝ, {d | energy d < C}.Finite)
    (V : K → 𝓡[par, energy, L, D]) (hV : ∀ a, ((V a).coeff 0).coeff 0 = 0)
    (d : D) (n : K →₀ ℕ) :
    {t : D × (K →₀ ℕ) |
      ((NovikovSeries.single t.1 1 * mon[V, t.2]).coeff d).coeff n ≠ 0}.Finite := by
  classical
  have h0 (β : D) : 0 ≤ energy β := by
    rcases eq_or_ne β 0 with rfl | h
    · rw [map_zero]
    · exact (hpos β h).le
  obtain ⟨ε, hε, hC⟩ : ∃ ε : ℝ, 0 < ε ∧ ∀ β, β ≠ 0 → energy β ≤ energy d → ε ≤ energy β := by
    rcases ((hfin (energy d + 1)).toFinset.filter (· ≠ 0)).eq_empty_or_nonempty with h | h
    · refine ⟨1, one_pos, fun β hβ hd => ?_⟩
      have hm : β ∈ (hfin (energy d + 1)).toFinset.filter (· ≠ 0) :=
        Finset.mem_filter.mpr ⟨(hfin _).mem_toFinset.mpr (by show energy β < _; linarith), hβ⟩
      rw [h] at hm
      exact absurd hm (Finset.notMem_empty _)
    · obtain ⟨β₀, hm, hmin⟩ := Finset.exists_min_image _ energy h
      refine ⟨energy β₀, hpos β₀ (Finset.mem_filter.mp hm).2, fun β hβ hd => hmin β ?_⟩
      exact Finset.mem_filter.mpr
        ⟨(hfin _).mem_toFinset.mpr (by show energy β < _; linarith), hβ⟩
  obtain ⟨M, hM⟩ := exists_nat_ge (energy d / ε + n.degree)
  refine ((hfin (energy d + 1)).prod (Finsupp.finite_of_degree_le (σ := K) M)).subset
    fun t ht => ?_
  obtain ⟨d₁, d₂, n₁, n₂, hdd, hnn, h1, h2⟩ := novikovSuper_exists_of_coeff_mul_ne_zero ht
  obtain ⟨rfl, -, -⟩ := novikovSuper_coeff_single_ne_zero (m := 0) (a := 1) h1
  have he : energy t.1 + energy d₂ = energy d := by rw [← map_add, hdd]
  have h3 := h0 t.1
  have h4 := h0 d₂
  obtain ⟨l, hl, hprod⟩ := exists_list_sortedProd t.2
  rw [hprod V] at h2
  have h5 := novikovSuper_length_le hpos V hV hε hC l d₂ n₂ (by linarith) h2
  have hn : (n.degree : ℝ) = n₁.degree + n₂.degree := by rw [← hnn, map_add, Nat.cast_add]
  refine ⟨by show energy t.1 < _; linarith, ?_⟩
  have h6 : (t.2.degree : ℝ) ≤ energy d / ε + n.degree := by
    rw [← hl, ← mul_le_mul_iff_left₀ hε, add_mul, div_mul_cancel₀ _ hε.ne']
    have h7 : 0 ≤ ε * (n₁.degree : ℝ) := mul_nonneg hε.le (Nat.cast_nonneg _)
    rw [hn]
    nlinarith
  exact_mod_cast h6.trans hM

end HodgeAtoms
