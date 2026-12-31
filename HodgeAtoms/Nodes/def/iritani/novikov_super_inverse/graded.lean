module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.novikov_super_inverse.coefficients
public import Mathlib.Data.ZMod.Basic

public section

namespace HodgeAtoms

open TauCeti

set_option quotPrecheck false

variable {L D K : Type} [CommRing L] [AddCommMonoid D] [LinearOrder K]

local notation "𝓡[" p "," e "," L' "," D' "]" =>
  NovikovSeries (SuperMvPowerSeries p (AlgHom.id L' L')) D' e

local notation "mon[" V "," J "]" =>
  (List.map (fun i => V i ^ (J : K →₀ ℕ) i) ((J : K →₀ ℕ).support.sort)).prod

/-- The two Koszul exponents of a pair of monomials whose product has no repeated odd variable
add up to the product of the odd degrees. -/
theorem koszulExponent_add_swap [Fintype K] (par : K → ZMod 2) {J J' : K →₀ ℕ}
    (h : OddSquarefree par (J + J')) :
    koszulExponent par J J' + koszulExponent par J' J = oddDegree par J * oddDegree par J' := by
  have hs (M M' : K →₀ ℕ) : koszulExponent par M M' =
      ∑ a, ∑ b, if b < a ∧ par a = 1 ∧ par b = 1 then M' b * M a else 0 := by
    rw [koszulExponent_apply, Finsupp.sum_fintype _ _ fun a => ?_]
    · exact Finset.sum_congr rfl fun a _ => Finsupp.sum_fintype _ _ fun b => by simp
    · exact Finset.sum_eq_zero fun b _ => by simp
  have ho (M : K →₀ ℕ) : oddDegree par M = ∑ a, if par a = 1 then M a else 0 := by
    rw [oddDegree_apply, Finsupp.sum_fintype _ _ fun a => by simp]
  rw [hs J J', hs J' J, ho, ho, Finset.sum_mul_sum,
    Finset.sum_comm (f := fun a b => if b < a ∧ par a = 1 ∧ par b = 1 then J b * J' a else 0),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases ha : par a = 1
  · by_cases hb : par b = 1
    · rcases lt_trichotomy a b with hab | rfl | hab
      · simp [ha, hb, hab, hab.not_gt]
      · have h1 := oddSquarefree_iff.mp h a ha
        rw [Finsupp.add_apply] at h1
        have h2 : J a = 0 ∨ J' a = 0 := by omega
        rcases h2 with h2 | h2 <;> simp [ha, h2]
      · simp [ha, hb, hab, hab.not_gt, mul_comm]
    · simp [hb]
  · simp [ha]

/-- Signs pass through the coefficients of a Novikov series. -/
theorem novikovSuper_coeff_units_smul {par : K → ZMod 2} {energy : D →+ ℝ} (u : ℤˣ)
    (x : 𝓡[par, energy, L, D]) (d : D) (n : K →₀ ℕ) :
    ((u • x).coeff d).coeff n = u • (x.coeff d).coeff n := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · rw [one_smul, one_smul]
  · rw [Units.neg_smul, one_smul, Units.neg_smul, one_smul, NovikovSeries.coeff_neg,
      SuperMvPowerSeries.coeff_neg]

/-- **Series of a definite parity supercommute.** -/
theorem novikovSuper_supercommute [Fintype K] {par : K → ZMod 2} {energy : D →+ ℝ}
    (hpos : ∀ β, β ≠ 0 → 0 < energy β) (hfin : ∀ C : ℝ, {d | energy d < C}.Finite)
    {x y : 𝓡[par, energy, L, D]} {p q : ZMod 2}
    (hx : ∀ d n, (x.coeff d).coeff n ≠ 0 → (oddDegree par n : ZMod 2) = p)
    (hy : ∀ d n, (y.coeff d).coeff n ≠ 0 → (oddDegree par n : ZMod 2) = q) :
    x * y = (if p = 1 ∧ q = 1 then (-1 : ℤˣ) else 1) • (y * x) := by
  classical
  refine NovikovSeries.ext fun d => SuperMvPowerSeries.ext_of_oddSquarefree fun n hn => ?_
  have hs (q : D × D) : q ∈ (finite_add_eq_of_energy hpos hfin d).toFinset ↔ q.1 + q.2 = d :=
    Set.Finite.mem_toFinset _
  rw [novikovSuper_coeff_units_smul, novikovSuper_coeff_mul x y d _ hs hn,
    novikovSuper_coeff_mul y x d _ hs hn, Finset.smul_sum]
  refine Finset.sum_nbij' Prod.swap Prod.swap
    (fun q hq => (hs _).mpr ((add_comm _ _).trans ((hs q).mp hq)))
    (fun q hq => (hs _).mpr ((add_comm _ _).trans ((hs q).mp hq)))
    (fun _ _ => rfl) (fun _ _ => rfl) fun r _ => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_nbij' Prod.swap Prod.swap
    (fun q hq => Finset.mem_antidiagonal.mpr
      ((add_comm _ _).trans (Finset.mem_antidiagonal.mp hq)))
    (fun q hq => Finset.mem_antidiagonal.mpr
      ((add_comm _ _).trans (Finset.mem_antidiagonal.mp hq)))
    (fun _ _ => rfl) (fun _ _ => rfl) fun s hs' => ?_
  show _ • ((x.coeff r.1).coeff s.1 * (y.coeff r.2).coeff s.2) =
    _ • (_ • ((y.coeff r.2).coeff s.2 * (x.coeff r.1).coeff s.1))
  by_cases h1 : (x.coeff r.1).coeff s.1 = 0
  · rw [h1, zero_mul, mul_zero, smul_zero, smul_zero, smul_zero]
  by_cases h2 : (y.coeff r.2).coeff s.2 = 0
  · rw [h2, zero_mul, mul_zero, smul_zero, smul_zero, smul_zero]
  rw [mul_comm, smul_smul]
  congr 1
  have hk := koszulExponent_add_swap par (J := s.1) (J' := s.2)
    ((Finset.mem_antidiagonal.mp hs').symm ▸ hn)
  have hsign : (-1 : ℤˣ) ^ (oddDegree par s.1 * oddDegree par s.2) =
      if p = 1 ∧ q = 1 then (-1 : ℤˣ) else 1 := by
    have hp := hx _ _ h1
    have hq := hy _ _ h2
    split_ifs with h
    · refine Odd.neg_one_pow (Nat.odd_mul.mpr ⟨?_, ?_⟩)
      · exact ZMod.natCast_eq_one_iff_odd.mp (hp.trans h.1)
      · exact ZMod.natCast_eq_one_iff_odd.mp (hq.trans h.2)
    · refine Even.neg_one_pow ?_
      by_contra ho
      have ho' := Nat.odd_mul.mp (Nat.not_even_iff_odd.mp ho)
      exact h ⟨hp.symm.trans (ZMod.natCast_eq_one_iff_odd.mpr ho'.1),
        hq.symm.trans (ZMod.natCast_eq_one_iff_odd.mpr ho'.2)⟩
  rw [← hsign, ← hk, pow_add]
  show _ = _ * (-1 : ℤˣ) ^ koszulExponent par s.2 s.1
  rw [mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, mul_one]

/-- The curve monomials are central. -/
theorem novikovSuper_single_mul_comm {par : K → ZMod 2} {energy : D →+ ℝ}
    (hpos : ∀ β, β ≠ 0 → 0 < energy β) (hfin : ∀ C : ℝ, {d | energy d < C}.Finite)
    (g : D) (x : 𝓡[par, energy, L, D]) :
    NovikovSeries.single g 1 * x = x * NovikovSeries.single g 1 := by
  classical
  refine NovikovSeries.ext fun d => ?_
  have hs (q : D × D) : q ∈ (finite_add_eq_of_energy hpos hfin d).toFinset ↔ q.1 + q.2 = d :=
    Set.Finite.mem_toFinset _
  rw [NovikovSeries.coeff_mul_eq_sum (fun q hq => (hs q).mp hq)
      fun u v huv _ _ => (hs (u, v)).mpr huv,
    NovikovSeries.coeff_mul_eq_sum (fun q hq => (hs q).mp hq)
      fun u v huv _ _ => (hs (u, v)).mpr huv]
  refine Finset.sum_nbij' Prod.swap Prod.swap
    (fun q hq => (hs _).mpr ((add_comm _ _).trans ((hs q).mp hq)))
    (fun q hq => (hs _).mpr ((add_comm _ _).trans ((hs q).mp hq)))
    (fun _ _ => rfl) (fun _ _ => rfl) fun r _ => ?_
  show _ = x.coeff r.2 * (NovikovSeries.single g 1 : 𝓡[par, energy, L, D]).coeff r.1
  by_cases h : r.1 = g
  · rw [h, NovikovSeries.coeff_single_same, one_mul, mul_one]
  · rw [NovikovSeries.coeff_single_of_ne h, zero_mul, mul_zero]

/-- The substituted monomials multiply like the monomials. -/
theorem novikovSuper_monomial_mul_monomial {par : K → ZMod 2} {energy : D →+ ℝ}
    (hpos : ∀ β, β ≠ 0 → 0 < energy β) (hfin : ∀ C : ℝ, {d | energy d < C}.Finite)
    {V : K → 𝓡[par, energy, L, D]}
    (hs : ∀ a b, V a * V b =
      (if par a = 1 ∧ par b = 1 then (-1 : ℤˣ) else 1) • (V b * V a))
    (t s : D × (K →₀ ℕ)) :
    (NovikovSeries.single t.1 1 * mon[V, t.2]) * (NovikovSeries.single s.1 1 * mon[V, s.2]) =
      ((-1 : ℤˣ) ^ koszulExponent par t.2 s.2) •
        (NovikovSeries.single (t + s).1 1 * mon[V, (t + s).2]) := by
  refine (mul_sortedProd_mul_mul_sortedProd hs _ _
    (novikovSuper_single_mul_comm hpos hfin s.1) t.2 s.2).trans ?_
  rw [NovikovSeries.single_mul_single, one_mul]
  rfl

section Graded

variable {Γ : Type} [AddCommGroup Γ] {G : Γ → AddSubgroup L}

/-- The product of homogeneous series is homogeneous. -/
theorem novikovSuper_homogeneous_mul {par : K → ZMod 2} {energy : D →+ ℝ}
    (hG : ∀ i j a b, a ∈ G i → b ∈ G j → a * b ∈ G (i + j)) (deg : D × (K →₀ ℕ) →+ Γ)
    {x y : 𝓡[par, energy, L, D]} {δ δ' : Γ}
    (hx : ∀ d n, (x.coeff d).coeff n ∈ G (δ - deg (d, n)))
    (hy : ∀ d n, (y.coeff d).coeff n ∈ G (δ' - deg (d, n))) (d : D) (n : K →₀ ℕ) :
    ((x * y).coeff d).coeff n ∈ G (δ + δ' - deg (d, n)) := by
  by_cases hn : OddSquarefree par n
  · rw [NovikovSeries.coeff_mul, superCoeff_sum]
    refine AddSubgroup.sum_mem _ fun q hq => ?_
    rw [superCoeff_mul _ _ hn]
    refine AddSubgroup.sum_mem _ fun p hp => ?_
    have hd : (d, n) = (q.1, p.1) + (q.2, p.2) := by
      rw [Prod.mk_add_mk, ((Set.Finite.mem_toFinset _).mp hq).1, Finset.mem_antidiagonal.mp hp]
    have h := hG _ _ _ _ (hx q.1 p.1) (hy q.2 p.2)
    rw [sub_add_sub_comm, ← map_add, ← hd] at h
    rcases Int.units_eq_one_or ((-1 : ℤˣ) ^ koszulExponent par p.1 p.2) with hu | hu
    · rwa [hu, one_smul]
    · rw [hu, Units.neg_smul, one_smul]
      exact AddSubgroup.neg_mem _ h
  · rw [SuperMvPowerSeries.coeff_eq_zero_of_not_oddSquarefree _ hn]
    exact AddSubgroup.zero_mem _

/-- A monomial is homogeneous. -/
theorem novikovSuper_homogeneous_single {par : K → ZMod 2} {energy : D →+ ℝ}
    (deg : D × (K →₀ ℕ) →+ Γ) (h1 : (1 : L) ∈ G 0) (g : D) (m : K →₀ ℕ) (d : D) (n : K →₀ ℕ) :
    ((NovikovSeries.single g (SuperMvPowerSeries.monomial par (AlgHom.id L L) m 1) :
      𝓡[par, energy, L, D]).coeff d).coeff n ∈ G (deg (g, m) - deg (d, n)) := by
  by_cases h : ((NovikovSeries.single g (SuperMvPowerSeries.monomial par (AlgHom.id L L) m 1) :
      𝓡[par, energy, L, D]).coeff d).coeff n = 0
  · rw [h]
    exact AddSubgroup.zero_mem _
  · obtain ⟨hd, hn, hv⟩ := novikovSuper_coeff_single_ne_zero h
    rw [hv, hd, hn, sub_self]
    exact h1

/-- A substituted monomial is homogeneous when the substituted series are. -/
theorem novikovSuper_homogeneous_monomial {par : K → ZMod 2} {energy : D →+ ℝ}
    (hG : ∀ i j a b, a ∈ G i → b ∈ G j → a * b ∈ G (i + j)) (deg : D × (K →₀ ℕ) →+ Γ)
    (h1 : (1 : L) ∈ G 0) {V : K → 𝓡[par, energy, L, D]}
    (hV : ∀ a d n, ((V a).coeff d).coeff n ∈ G (deg (0, Finsupp.single a 1) - deg (d, n)))
    (t : D × (K →₀ ℕ)) (d : D) (n : K →₀ ℕ) :
    ((NovikovSeries.single t.1 1 * mon[V, t.2]).coeff d).coeff n ∈ G (deg t - deg (d, n)) := by
  have hone (d : D) (n : K →₀ ℕ) :
      ((1 : 𝓡[par, energy, L, D]).coeff d).coeff n ∈ G (0 - deg (d, n)) := by
    have h := novikovSuper_homogeneous_single (par := par) (energy := energy) deg h1 0 0 d n
    rwa [show ((0 : D), (0 : K →₀ ℕ)) = 0 from rfl, map_zero] at h
  have hpow (a : K) (m : ℕ) (d : D) (n : K →₀ ℕ) :
      ((V a ^ m).coeff d).coeff n ∈ G (deg (0, Finsupp.single a m) - deg (d, n)) := by
    induction m generalizing d n with
    | zero =>
      rw [pow_zero, Finsupp.single_zero, show ((0 : D), (0 : K →₀ ℕ)) = 0 from rfl, map_zero]
      exact hone d n
    | succ m ih =>
      have h := novikovSuper_homogeneous_mul hG deg ih (hV a) d n
      rwa [← map_add, Prod.mk_add_mk, add_zero, ← Finsupp.single_add, ← pow_succ] at h
  have hmon (J : K →₀ ℕ) : ∀ d n, (mon[V, J].coeff d).coeff n ∈ G (deg (0, J) - deg (d, n)) := by
    induction J using Finsupp.induction_on_min with
    | zero =>
      intro d n
      rw [Finsupp.support_zero, Finset.sort_empty, List.map_nil, List.prod_nil,
        show ((0 : D), (0 : K →₀ ℕ)) = 0 from rfl, map_zero]
      exact hone d n
    | single_add a m J ha _ ih =>
      intro d n
      have h := novikovSuper_homogeneous_mul hG deg (hpow a m) ih d n
      rwa [← map_add, Prod.mk_add_mk, add_zero, ← sortedProd_single_add V a m J ha] at h
  have h := novikovSuper_homogeneous_mul hG deg
    (novikovSuper_homogeneous_single (par := par) (energy := energy) deg h1 t.1 0) (hmon t.2) d n
  rwa [← map_add, Prod.mk_add_mk, add_zero, zero_add] at h

end Graded

end HodgeAtoms
