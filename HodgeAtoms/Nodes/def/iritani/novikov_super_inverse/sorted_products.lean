module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.RingTheory.SuperMvPowerSeries.Basic
public import Mathlib.Data.Finset.Sort

public section

namespace HodgeAtoms

open TauCeti

set_option quotPrecheck false

variable {K A : Type*} [LinearOrder K] [Ring A]

local notation "mon[" V "," J "]" =>
  (List.map (fun i => V i ^ (J : K →₀ ℕ) i) ((J : K →₀ ℕ).support.sort)).prod

/-- The normal-ordered product at a monomial whose least variable is split off. -/
theorem sortedProd_single_add (V : K → A) (a : K) (m : ℕ) (J : K →₀ ℕ)
    (h : ∀ c ∈ J.support, a < c) :
    mon[V, Finsupp.single a m + J] = V a ^ m * mon[V, J] := by
  rcases eq_or_ne m 0 with rfl | hm
  · rw [Finsupp.single_zero, zero_add, pow_zero, one_mul]
  have ha : a ∉ J.support := fun hc => lt_irrefl a (h a hc)
  rw [Finsupp.support_single_add ha hm, Finset.sort_cons _ (fun b hb => (h b hb).le),
    List.map_cons, List.prod_cons]
  congr 1
  · rw [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.notMem_support_iff.mp ha, add_zero]
  · refine congrArg List.prod (List.map_congr_left fun b hb => ?_)
    have hb' : b ∈ J.support := (Finset.mem_sort _).mp hb
    rw [Finsupp.add_apply, Finsupp.single_eq_of_ne (h b hb').ne', zero_add]

/-- The Koszul exponent of a variable past a monomial in larger variables vanishes. -/
theorem koszulExponent_single_eq_zero (par : K → ZMod 2) (a : K) (m : ℕ) (J : K →₀ ℕ)
    (h : ∀ c ∈ J.support, a ≤ c) : koszulExponent par (Finsupp.single a m) J = 0 := by
  rw [koszulExponent_apply, Finsupp.sum_single_index]
  · refine Finset.sum_eq_zero fun c hc => ite_eq_right fun hh => ?_
    exact absurd hh.1 (h c hc).not_gt
  · exact Finset.sum_eq_zero fun c _ => by simp

/-- Moving a variable past a power of another one. -/
theorem mul_pow_of_supercommute {par : K → ZMod 2} {V : K → A}
    (hs : ∀ a b, V a * V b =
      (if par a = 1 ∧ par b = 1 then (-1 : ℤˣ) else 1) • (V b * V a)) (a b : K) (m : ℕ) :
    V a * V b ^ m =
      (if par a = 1 ∧ par b = 1 then (-1 : ℤˣ) else 1) ^ m • (V b ^ m * V a) := by
  induction m with
  | zero => rw [pow_zero, pow_zero, one_smul, mul_one, one_mul]
  | succ m ih =>
    rw [pow_succ (V b), ← mul_assoc, ih, smul_mul_assoc, mul_assoc, hs a b, mul_smul_comm,
      smul_smul, ← mul_assoc, pow_succ]

/-- In a supercommutative family, multiplying a normal-ordered product on the left by one of
the variables gives the normal-ordered product with that variable inserted, up to the Koszul
sign. -/
theorem mul_sortedProd_of_supercommute {par : K → ZMod 2} {V : K → A}
    (hs : ∀ a b, V a * V b =
      (if par a = 1 ∧ par b = 1 then (-1 : ℤˣ) else 1) • (V b * V a)) (a : K) (J : K →₀ ℕ) :
    V a * mon[V, J] = ((-1 : ℤˣ) ^ koszulExponent par (Finsupp.single a 1) J) •
      mon[V, Finsupp.single a 1 + J] := by
  induction J using Finsupp.induction_on_min with
  | zero =>
    rw [map_zero, pow_zero, one_smul, sortedProd_single_add V a 1 0 (by simp), pow_one]
  | single_add b m J hb hm ih =>
    have hmin (c : K) (hc : c ∈ (Finsupp.single b m + J).support) : b ≤ c := by
      rw [Finsupp.support_single_add (fun h => lt_irrefl b (hb b h)) hm, Finset.mem_cons] at hc
      rcases hc with rfl | hc
      · exact le_rfl
      · exact (hb c hc).le
    rcases lt_trichotomy a b with hab | rfl | hab
    · rw [koszulExponent_single_eq_zero par a 1 _ fun c hc => hab.le.trans (hmin c hc), pow_zero,
        one_smul, sortedProd_single_add V a 1 _ fun c hc => hab.trans_le (hmin c hc), pow_one]
    · rw [koszulExponent_single_eq_zero par a 1 _ hmin, pow_zero, one_smul, ← add_assoc,
        ← Finsupp.single_add, sortedProd_single_add V a _ J hb, sortedProd_single_add V a _ J hb,
        add_comm 1 m, pow_succ', mul_assoc]
    · have hb' (c : K) (hc : c ∈ (Finsupp.single a 1 + J).support) : b < c := by
        rcases Finset.mem_union.mp (Finsupp.support_add hc) with h | h
        · rw [Finset.mem_singleton.mp (Finsupp.support_single_subset h)]
          exact hab
        · exact hb c h
      rw [sortedProd_single_add V b m J hb, ← mul_assoc, mul_pow_of_supercommute hs, smul_mul_assoc,
        mul_assoc, ih, mul_smul_comm, smul_smul, ← sortedProd_single_add V b m _ hb',
        add_left_comm, map_add, koszulExponent_single_single, pow_add]
      congr 2
      by_cases hp : par a = 1 ∧ par b = 1
      · rw [ite_eq_left hp, ite_eq_left ⟨hab, hp⟩, mul_one]
      · rw [ite_eq_right hp, ite_eq_right fun h => hp h.2, one_pow, pow_zero]

/-- **Products of normal-ordered products.** In a supercommutative family the product of two
normal-ordered products is the normal-ordered product at the sum, up to the Koszul sign. -/
theorem sortedProd_mul_sortedProd {par : K → ZMod 2} {V : K → A}
    (hs : ∀ a b, V a * V b =
      (if par a = 1 ∧ par b = 1 then (-1 : ℤˣ) else 1) • (V b * V a)) (J J' : K →₀ ℕ) :
    mon[V, J] * mon[V, J'] = ((-1 : ℤˣ) ^ koszulExponent par J J') • mon[V, J + J'] := by
  have hpow (a : K) (m : ℕ) (M : K →₀ ℕ) : V a ^ m * mon[V, M] =
      ((-1 : ℤˣ) ^ koszulExponent par (Finsupp.single a m) M) •
        mon[V, Finsupp.single a m + M] := by
    induction m with
    | zero => rw [pow_zero, one_mul, Finsupp.single_zero, zero_add, map_zero,
        AddMonoidHom.zero_apply, pow_zero, one_smul]
    | succ m ih =>
      rw [pow_succ', mul_assoc, ih, mul_smul_comm, mul_sortedProd_of_supercommute hs, smul_smul,
        ← add_assoc, ← Finsupp.single_add, add_comm 1 m, map_add,
        koszulExponent_single_single, ite_eq_right fun h => lt_irrefl a h.1, zero_add,
        ← pow_add, Finsupp.single_add, map_add, AddMonoidHom.add_apply]
  induction J using Finsupp.induction_on_min with
  | zero => rw [Finsupp.support_zero, Finset.sort_empty, List.map_nil, List.prod_nil, one_mul,
      zero_add, map_zero, AddMonoidHom.zero_apply, pow_zero, one_smul]
  | single_add a m J ha hm ih =>
    rw [sortedProd_single_add V a m J ha, mul_assoc, ih, mul_smul_comm, hpow, smul_smul,
      ← add_assoc, map_add, map_add, AddMonoidHom.add_apply,
      koszulExponent_single_eq_zero par a m J fun c hc => (ha c hc).le, zero_add, ← pow_add,
      add_comm (koszulExponent par J J')]

/-- Products of normal-ordered products with coefficients, the second one central. -/
theorem mul_sortedProd_mul_mul_sortedProd {par : K → ZMod 2} {V : K → A}
    (hs : ∀ a b, V a * V b =
      (if par a = 1 ∧ par b = 1 then (-1 : ℤˣ) else 1) • (V b * V a)) (c c' : A)
    (hc : ∀ x, c' * x = x * c') (J J' : K →₀ ℕ) :
    (c * mon[V, J]) * (c' * mon[V, J']) =
      ((-1 : ℤˣ) ^ koszulExponent par J J') • ((c * c') * mon[V, J + J']) := by
  rw [mul_assoc, ← mul_assoc _ c' _, ← hc, mul_assoc c', sortedProd_mul_sortedProd hs,
    mul_smul_comm, mul_smul_comm, ← mul_assoc]

/-- A normal-ordered product at a monomial in which an odd variable occurs twice vanishes. -/
theorem sortedProd_eq_zero_of_not_oddSquarefree {par : K → ZMod 2} {V : K → A}
    (hq : ∀ a, par a = 1 → V a * V a = 0) (J : K →₀ ℕ) (hJ : ¬OddSquarefree par J) :
    mon[V, J] = 0 := by
  rw [oddSquarefree_iff] at hJ
  push Not at hJ
  obtain ⟨a, ha, h1⟩ := hJ
  refine List.prod_eq_zero (List.mem_map.mpr ⟨a, (Finset.mem_sort _).mpr ?_, ?_⟩)
  · exact Finsupp.mem_support_iff.mpr (by omega)
  · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (show 2 ≤ J a by omega)
    rw [hm, pow_add, pow_two, hq a ha, zero_mul]

/-- For the variables of a ring of supercommuting power series the normal-ordered product is
the monomial. -/
theorem sortedProd_X {L : Type*} [CommRing L] (par : K → ZMod 2) (J : K →₀ ℕ) :
    mon[SuperMvPowerSeries.X par (AlgHom.id L L), J] =
      SuperMvPowerSeries.monomial par (AlgHom.id L L) J 1 := by
  have hs (a b : K) : SuperMvPowerSeries.X par (AlgHom.id L L) a *
      SuperMvPowerSeries.X par (AlgHom.id L L) b =
      (if par a = 1 ∧ par b = 1 then (-1 : ℤˣ) else 1) •
        (SuperMvPowerSeries.X par (AlgHom.id L L) b *
          SuperMvPowerSeries.X par (AlgHom.id L L) a) := by
    rw [SuperMvPowerSeries.X_mul_X]
    congr 1
    have h2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
    rcases h2 (par a) with h | h <;> rcases h2 (par b) with h' | h' <;> simp [h, h']
  have hmon (a : K) (M : K →₀ ℕ) (hM : ∀ c ∈ M.support, a ≤ c) :
      SuperMvPowerSeries.X par (AlgHom.id L L) a *
        SuperMvPowerSeries.monomial par (AlgHom.id L L) M 1 =
      SuperMvPowerSeries.monomial par (AlgHom.id L L) (Finsupp.single a 1 + M) 1 := by
    rw [SuperMvPowerSeries.X_def, SuperMvPowerSeries.monomial_mul_monomial,
      koszulExponent_single_eq_zero par a 1 M hM, pow_zero, one_smul, map_one, mul_one]
  induction J using Finsupp.induction_on_min with
  | zero => rw [Finsupp.support_zero, Finset.sort_empty, List.map_nil, List.prod_nil,
      SuperMvPowerSeries.one_def]
  | single_add a m J ha hm ih =>
    rw [sortedProd_single_add _ a m J ha, ih]
    clear hm ih
    induction m with
    | zero => rw [pow_zero, one_mul, Finsupp.single_zero, zero_add]
    | succ m ih =>
      rw [pow_succ', mul_assoc, ih, hmon, ← add_assoc, ← Finsupp.single_add, add_comm 1 m]
      intro c hc
      rcases Finset.mem_union.mp (Finsupp.support_add hc) with h | h
      · rw [Finset.mem_singleton.mp (Finsupp.support_single_subset h)]
      · exact (ha c h).le

end HodgeAtoms
