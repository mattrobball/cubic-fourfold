module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_restriction_coefficient
import HodgeAtoms.Nodes.«def».iritani.finite_slice_restriction_coefficient.api
import HodgeAtoms.Nodes.«def».iritani.novikov_super_inverse.coefficients

public section

namespace HodgeAtoms

open TauCeti

/-- A nonzero coefficient of an ordered product of powers of weighted-homogeneous linear forms
sits at a monomial of the weight of the product. -/
theorem superLinearForms_prod_weight {K J : Type} [LinearOrder K]
    {par : K → ZMod 2} (wJ : J → ℤ) (wK : K → ℤ)
    (x : J → SuperMvPowerSeries par (AlgHom.id ℂ ℂ))
    (hx : ∀ j (n : K →₀ ℕ), (x j).coeff n ≠ 0 → n.sum (fun a e => (e : ℤ) * wK a) = wJ j)
    (m : J → ℕ) (l : List J) :
    ∀ n : K →₀ ℕ, ((l.map fun j => x j ^ m j).prod).coeff n ≠ 0 →
      n.sum (fun a e => (e : ℤ) * wK a) = (l.map fun j => (m j : ℤ) * wJ j).sum := by
  have hadd (a b : K →₀ ℕ) : (a + b).sum (fun a e => (e : ℤ) * wK a) =
      a.sum (fun a e => (e : ℤ) * wK a) + b.sum (fun a e => (e : ℤ) * wK a) :=
    Finsupp.sum_add_index' (fun _ => by rw [Nat.cast_zero, zero_mul])
      fun _ _ _ => by rw [Nat.cast_add, add_mul]
  have hone (n : K →₀ ℕ) (hn : (1 : SuperMvPowerSeries par (AlgHom.id ℂ ℂ)).coeff n ≠ 0) :
      n.sum (fun a e => (e : ℤ) * wK a) = 0 := by
    have h : n = 0 := by
      by_contra hne
      exact hn (SuperMvPowerSeries.coeff_monomial_ne hne 1)
    rw [h, Finsupp.sum_zero_index]
  have hmul (y z : SuperMvPowerSeries par (AlgHom.id ℂ ℂ)) (p q : ℤ)
      (hy : ∀ n : K →₀ ℕ, y.coeff n ≠ 0 → n.sum (fun a e => (e : ℤ) * wK a) = p)
      (hz : ∀ n : K →₀ ℕ, z.coeff n ≠ 0 → n.sum (fun a e => (e : ℤ) * wK a) = q)
      (n : K →₀ ℕ) (hn : (y * z).coeff n ≠ 0) :
      n.sum (fun a e => (e : ℤ) * wK a) = p + q := by
    have ho : OddSquarefree par n := by
      by_contra h
      exact hn (SuperMvPowerSeries.coeff_eq_zero_of_not_oddSquarefree _ h)
    rw [superCoeff_mul _ _ ho] at hn
    obtain ⟨r, hr, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
    have h0 : y.coeff r.1 * z.coeff r.2 ≠ 0 := fun h => hne (by rw [h, smul_zero])
    rw [← Finset.mem_antidiagonal.mp hr, hadd, hy _ (left_ne_zero_of_mul h0),
      hz _ (right_ne_zero_of_mul h0)]
  have hpow (j : J) (e : ℕ) (n : K →₀ ℕ) (hn : (x j ^ e).coeff n ≠ 0) :
      n.sum (fun a e => (e : ℤ) * wK a) = (e : ℤ) * wJ j := by
    induction e generalizing n with
    | zero => rw [pow_zero] at hn; rw [hone n hn, Nat.cast_zero, zero_mul]
    | succ e ih =>
      rw [pow_succ] at hn
      rw [hmul _ _ _ _ ih (hx j) n hn, Nat.cast_succ, add_mul, one_mul]
  induction l with
  | nil => exact fun n hn => hone n hn
  | cons j l ih =>
    intro n hn
    rw [List.map_cons, List.prod_cons] at hn
    rw [List.map_cons, List.sum_cons]
    exact hmul _ _ _ _ (hpow j (m j)) ih n hn

/-- **Weights in the restriction to a finite slice.** If every coordinate of the slice class
`c α` has weight `wK α`, then a nonzero value of a linear functional on the restricted
coefficient at `n` comes from a coefficient at a monomial of the same weight as `n`. -/
theorem finiteSliceRestrictionCoefficient_exists_term_weight
    {K J M M' : Type} [Fintype K] [LinearOrder K] [LinearOrder J]
    [AddCommGroup M] [Module ℂ M] [AddCommGroup M'] [Module ℂ M'] (φ : M →ₗ[ℂ] M')
    (parity : K → ZMod 2) (c : K → J →₀ ℂ) (f : (J →₀ ℕ) → M) (n : K →₀ ℕ)
    (wJ : J → ℤ) (wK : K → ℤ) (hc : ∀ α j, c α j ≠ 0 → wJ j = wK α)
    (h : φ (finiteSliceRestrictionCoefficient parity c f n) ≠ 0) :
    ∃ mu : J →₀ ℕ, φ (f mu) ≠ 0 ∧
      mu.sum (fun a e => (e : ℤ) * wJ a) = n.sum (fun α e => (e : ℤ) * wK α) := by
  classical
  rw [finiteSliceRestrictionCoefficient_def, map_sum] at h
  obtain ⟨mu, -, hmu⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [map_smul] at hmu
  refine ⟨mu, right_ne_zero_of_smul hmu, ?_⟩
  have h1 := superLinearForms_prod_weight wJ wK
    (fun j => ∑ α, (c α j) • SuperMvPowerSeries.X parity (AlgHom.id ℂ ℂ) α)
    (fun j n hn => ?_) mu mu.support.sort n (left_ne_zero_of_smul hmu)
  · rw [h1]
    refine Eq.trans ?_ (List.sum_toFinset _ (Finset.sort_nodup _ _))
    rw [Finset.sort_toFinset]
    rfl
  · rw [superCoeff_sum] at hn
    obtain ⟨α, -, hα⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
    rw [SuperMvPowerSeries.coeff_smul] at hα
    have h2 : n = Finsupp.single α 1 := by
      by_contra hne
      exact right_ne_zero_of_smul hα (SuperMvPowerSeries.coeff_X_ne hne)
    rw [h2, Finsupp.sum_single_index (by rw [Nat.cast_zero, zero_mul]), Nat.cast_one, one_mul,
      hc α j (left_ne_zero_of_smul hα)]

/-- The restricted coefficient at the trivial monomial is the coefficient at the trivial
monomial. -/
theorem finiteSliceRestrictionCoefficient_zero
    {K J M : Type} [Fintype K] [LinearOrder K] [LinearOrder J] [AddCommGroup M] [Module ℂ M]
    (parity : K → ZMod 2) (c : K → J →₀ ℂ) (f : (J →₀ ℕ) → M) :
    finiteSliceRestrictionCoefficient parity c f 0 = f 0 := by
  classical
  rw [finiteSliceRestrictionCoefficient_def, Finset.sum_eq_single 0]
  · rw [Finsupp.support_zero, Finset.sort_empty, List.map_nil, List.prod_nil]
    exact (congrArg (· • f 0) (SuperMvPowerSeries.coeff_monomial_same
      (oddSquarefree_iff.mpr fun i _ => by rw [Finsupp.zero_apply]; exact Nat.zero_le _) 1)).trans
      (one_smul ℂ _)
  · intro m hm hne
    have h := (Finset.mem_filter.mp hm).2
    rw [map_zero] at h
    exact absurd ((Finsupp.degree_eq_zero_iff m).mp h) hne
  · intro h
    refine (h (Finset.mem_filter.mpr
      ⟨Finset.mem_finsupp_iff.mpr ⟨?_, fun i hi => ?_⟩, rfl⟩)).elim
    · rw [Finsupp.support_zero]
      exact Finset.empty_subset _
    · rw [Finsupp.zero_apply]
      exact Finset.mem_range.mpr (Nat.succ_pos _)

/-- The restricted coefficient at one slice variable is the slice class read in the linear
coefficients. -/
theorem finiteSliceRestrictionCoefficient_single
    {K J M : Type} [Fintype K] [LinearOrder K] [LinearOrder J] [AddCommGroup M] [Module ℂ M]
    (parity : K → ZMod 2) (c : K → J →₀ ℂ) (f : (J →₀ ℕ) → M) (β : K) :
    finiteSliceRestrictionCoefficient parity c f (Finsupp.single β 1) =
      (c β).sum fun j a => a • f (Finsupp.single j 1) := by
  classical
  have hcoeff (j : J) : ((∑ α, (c α j) • SuperMvPowerSeries.X parity (AlgHom.id ℂ ℂ) α) :
      SuperMvPowerSeries parity (AlgHom.id ℂ ℂ)).coeff (Finsupp.single β 1) = c β j := by
    rw [superCoeff_sum, Finset.sum_eq_single_of_mem β (Finset.mem_univ β),
      SuperMvPowerSeries.coeff_smul, SuperMvPowerSeries.coeff_X_same, smul_eq_mul, mul_one]
    intro α _ hα
    rw [SuperMvPowerSeries.coeff_smul, SuperMvPowerSeries.coeff_X_ne, smul_zero]
    exact fun h => hα (Finsupp.single_left_injective one_ne_zero h).symm
  rw [finiteSliceRestrictionCoefficient_def]
  refine Eq.trans (b := ∑ m ∈ (Finset.univ.biUnion fun α => (c α).support).image
    fun j => Finsupp.single j 1, _) (Finset.sum_congr ?_ fun _ _ => rfl) ?_
  · ext m
    rw [Finset.mem_filter, Finsupp.degree_single, Finset.mem_finsupp_iff, Finset.mem_image]
    constructor
    · rintro ⟨⟨hsub, -⟩, hm⟩
      have h2 : m ≠ 0 := fun h3 => by rw [h3, map_zero] at hm; exact zero_ne_one hm
      obtain ⟨j, hj⟩ := Finsupp.support_nonempty_iff.mpr h2
      refine ⟨j, hsub hj, ?_⟩
      obtain ⟨d, hd⟩ := exists_add_of_le (Finsupp.single_le_iff.mpr
        (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hj)))
      have h4 : d = 0 := by
        refine (Finsupp.degree_eq_zero_iff _).mp ?_
        have h5 := congrArg Finsupp.degree hd
        rw [map_add, Finsupp.degree_single] at h5
        omega
      rw [hd, h4, add_zero]
    · rintro ⟨j, hj, rfl⟩
      refine ⟨⟨fun i hi => ?_, fun i _ => ?_⟩, Finsupp.degree_single j 1⟩
      · rw [Finsupp.support_single_ne_zero _ one_ne_zero, Finset.mem_singleton] at hi
        rwa [hi]
      · rw [Finset.mem_range, Finsupp.single_apply]
        split_ifs <;> omega
  · rw [Finset.sum_image fun _ _ _ _ h => Finsupp.single_left_injective one_ne_zero h]
    refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_)
      (Finsupp.sum_of_support_subset (c β) (Finset.subset_biUnion_of_mem
        (fun α => (c α).support) (Finset.mem_univ β)) (fun j a => a • f (Finsupp.single j 1))
        fun _ _ => zero_smul ℂ _).symm
    rw [Finsupp.support_single_ne_zero _ one_ne_zero, Finset.sort_singleton, List.map_singleton,
      List.prod_singleton, Finsupp.single_eq_same, pow_one, hcoeff]

end HodgeAtoms
