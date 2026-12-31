module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_restriction_coefficient
import HodgeAtoms.Nodes.«def».iritani.finite_slice_restriction_coefficient.api
import HodgeAtoms.Nodes.«def».iritani.finite_slice_restriction_coefficient.weight
import HodgeAtoms.Nodes.«def».iritani.novikov_super_inverse.coefficients

/-!
The restriction of a coefficient family to a finite slice as a finite sum over words in linear forms.
-/

public noncomputable section

open scoped BigOperators
open TauCeti

set_option quotPrecheck false

namespace HodgeAtoms

/-- The restriction of a coefficient family `g` to a finite slice: the coefficient of `n` is the finite
sum over the exponents `m` of `g m` times the coefficient of `n` in the ordered product of the linear
forms. Only exponents without repeated odd variables count. -/
theorem finiteSliceRestrictionCoefficient_eq_sum_words
    {K J A : Type} [Fintype K] [LinearOrder K] [LinearOrder J] [CommRing A] [Algebra ℂ A]
    (p : K → ZMod 2) (q : J → ZMod 2) (coords : K → J →₀ ℂ)
    (hq : ∀ i a, coords i a ≠ 0 → q a = p i) (n : K →₀ ℕ) :
    let L (a : J) : SuperMvPowerSeries p (AlgHom.id A A) :=
      ∑ i, algebraMap ℂ A (coords i a) • SuperMvPowerSeries.X p (AlgHom.id A A) i
    ∃ s : Finset (J →₀ ℕ),
      (∀ m, ((m.support.sort.map fun a => L a ^ m a).prod).coeff n ≠ 0 → m ∈ s) ∧
      (∀ m ∈ s, OddSquarefree q m) ∧
      ∀ g : (J →₀ ℕ) → A, finiteSliceRestrictionCoefficient p coords g n =
        ∑ m ∈ s, ((m.support.sort.map fun a => L a ^ m a).prod).coeff n * g m := by
  classical
  intro L
  let support : Finset J := Finset.univ.biUnion fun α => (coords α).support
  let Lc (a : J) : SuperMvPowerSeries p (AlgHom.id ℂ ℂ) :=
    ∑ i, (coords i a) • SuperMvPowerSeries.X p (AlgHom.id ℂ ℂ) i
  let base : Finset (J →₀ ℕ) :=
    (support.finsupp fun _ => Finset.range (Finsupp.degree n + 1)).filter
      (fun m => Finsupp.degree m = Finsupp.degree n)
  let s : Finset (J →₀ ℕ) := base.filter fun m => OddSquarefree q m
  let wordC (m : J →₀ ℕ) : SuperMvPowerSeries p (AlgHom.id ℂ ℂ) :=
    ((m.support.sort).map fun a => Lc a ^ m a).prod
  let wordA (m : J →₀ ℕ) : SuperMvPowerSeries p (AlgHom.id A A) :=
    ((m.support.sort).map fun a => L a ^ m a).prod
  let φf : SuperMvPowerSeries p (AlgHom.id ℂ ℂ) →
      SuperMvPowerSeries p (AlgHom.id A A) :=
    fun f => ⟨fun j => algebraMap ℂ A (f.coeff j), fun hj => by
      rw [f.coeff_eq_zero_of_not_oddSquarefree hj, map_zero]⟩
  have φf_coeff (f : SuperMvPowerSeries p (AlgHom.id ℂ ℂ)) (j : K →₀ ℕ) :
      (φf f).coeff j = algebraMap ℂ A (f.coeff j) := rfl
  let φ : SuperMvPowerSeries p (AlgHom.id ℂ ℂ) →+*
      SuperMvPowerSeries p (AlgHom.id A A) :=
    { toFun := φf
      map_one' := by
        refine SuperMvPowerSeries.ext (funext fun j => ?_)
        rw [φf_coeff, SuperMvPowerSeries.coeff_one, SuperMvPowerSeries.coeff_one]
        split_ifs <;> simp
      map_zero' := by
        refine SuperMvPowerSeries.ext (funext fun j => ?_)
        rw [φf_coeff, SuperMvPowerSeries.coeff_zero, SuperMvPowerSeries.coeff_zero, map_zero]
      map_add' := fun f g => by
        refine SuperMvPowerSeries.ext (funext fun j => ?_)
        simp only [φf_coeff, SuperMvPowerSeries.coeff_add, map_add]
      map_mul' := fun f g => by
        refine SuperMvPowerSeries.ext_of_oddSquarefree fun j hj => ?_
        rw [φf_coeff, superCoeff_mul f g hj, map_sum,
          superCoeff_mul (φf f) (φf g) hj]
        refine Finset.sum_congr rfl fun pq _ => ?_
        rw [φf_coeff, φf_coeff]
        rcases Int.units_eq_one_or ((-1 : ℤˣ) ^ koszulExponent p pq.1 pq.2) with hu | hu
        · rw [hu, one_smul, one_smul, map_mul]
        · rw [hu, Units.neg_smul, one_smul, Units.neg_smul, one_smul, map_neg, map_mul] }
  have φ_coeff (f : SuperMvPowerSeries p (AlgHom.id ℂ ℂ)) (j : K →₀ ℕ) :
      (φ f).coeff j = algebraMap ℂ A (f.coeff j) := φf_coeff f j
  have hsmul_X (i : K) (c : ℂ) :
      φ (c • SuperMvPowerSeries.X p (AlgHom.id ℂ ℂ) i) =
        algebraMap ℂ A c • SuperMvPowerSeries.X p (AlgHom.id A A) i := by
    refine SuperMvPowerSeries.ext (funext fun j => ?_)
    rw [φ_coeff, SuperMvPowerSeries.coeff_smul, SuperMvPowerSeries.coeff_smul,
      SuperMvPowerSeries.coeff_X, SuperMvPowerSeries.coeff_X]
    split_ifs <;> simp [smul_eq_mul]
  have hL (a : J) : φ (Lc a) = L a := by
    dsimp only [Lc, L]
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => hsmul_X i (coords i a)
  have hword (m : J →₀ ℕ) : φ (wordC m) = wordA m := by
    dsimp only [wordC, wordA]
    rw [map_list_prod, List.map_map]
    refine congrArg List.prod (List.map_congr_left fun a _ => ?_)
    simp only [Function.comp_apply, map_pow, hL]
  have hword_coeff (m : J →₀ ℕ) (j : K →₀ ℕ) :
      (wordA m).coeff j = algebraMap ℂ A ((wordC m).coeff j) := by
    rw [← hword m, φ_coeff]

  have hLc_mul_self (a : J) (ha : q a = 1) : Lc a * Lc a = 0 := by
    let c : K → ℂ := fun i => coords i a
    have hc : ∀ i, c i ≠ 0 → p i = 1 := fun i hi => by
      exact (hq i a hi).symm.trans ha
    let XC : K → SuperMvPowerSeries p (AlgHom.id ℂ ℂ) :=
      fun i => SuperMvPowerSeries.X p (AlgHom.id ℂ ℂ) i
    let f : K → K → SuperMvPowerSeries p (AlgHom.id ℂ ℂ) :=
      fun i j => (c i * c j) • (XC i * XC j)
    have hanti : ∀ i j, f i j = - f j i := by
      intro i j
      by_cases hci : c i = 0
      · dsimp only [f]
        simp [hci]
      · by_cases hcj : c j = 0
        · dsimp only [f]
          simp [hcj]
        · have hi : p i = 1 := hc i hci
          have hj : p j = 1 := hc j hcj
          by_cases hij : i = j
          · subst hij
            have hXi : XC i * XC i = 0 := by
              simpa [XC] using
                (TauCeti.SuperMvPowerSeries.X_mul_self (par := p)
                  (σ := AlgHom.id ℂ ℂ) hi)
            dsimp only [f]
            simp [hXi]
          · have hXX : XC i * XC j = -(XC j * XC i) := by
              dsimp only [XC]
              rw [TauCeti.SuperMvPowerSeries.X_mul_X]
              simp only [hi, hj, mul_one, uzpow_one]
              rw [show (-1 : ℤˣ) = -(1 : ℤˣ) from rfl, Units.neg_smul, one_smul]
            dsimp only [f]
            rw [hXX, smul_neg, mul_comm (c j) (c i)]
    have hexp : Lc a * Lc a = ∑ i, ∑ j, f i j := by
      dsimp only [Lc, f, c, XC]
      rw [Finset.sum_mul]
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [smul_mul_assoc, mul_smul_comm, smul_smul]
    have hsum : (∑ i, ∑ j, f i j) = - (∑ i, ∑ j, f i j) := by
      have h1 : (∑ i, ∑ j, f i j) = ∑ i, ∑ j, - f j i := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hanti i j
      calc
        (∑ i, ∑ j, f i j) = ∑ i, ∑ j, - f j i := h1
        _ = - ∑ i, ∑ j, f j i := by simp only [Finset.sum_neg_distrib]
        _ = - ∑ i, ∑ j, f i j := by rw [Finset.sum_comm]
    have hS : (∑ i, ∑ j, f i j) = 0 := by
      have h2 : (∑ i, ∑ j, f i j) + (∑ i, ∑ j, f i j) = 0 := by
        nth_rewrite 1 [hsum]
        exact neg_add_cancel _
      refine SuperMvPowerSeries.ext (funext fun j => ?_)
      rw [SuperMvPowerSeries.coeff_zero]
      have hc0 := congrArg (fun x : SuperMvPowerSeries p (AlgHom.id ℂ ℂ) => x.coeff j) h2
      rw [SuperMvPowerSeries.coeff_add, SuperMvPowerSeries.coeff_zero, ← two_mul] at hc0
      exact (mul_eq_zero.mp hc0).resolve_left (two_ne_zero : (2 : ℂ) ≠ 0)
    rw [hexp, hS]

  have hword_zero_of_not_odd (m : J →₀ ℕ) (hm : ¬ OddSquarefree q m) : wordC m = 0 := by
    have hm' : ∃ a, q a = 1 ∧ 2 ≤ m a := by
      by_contra h
      have hsq : OddSquarefree q m := by
        rw [TauCeti.oddSquarefree_iff]
        intro a hqa
        by_contra hle
        exact h ⟨a, hqa, by omega⟩
      exact hm hsq
    obtain ⟨a, hqa, hma⟩ := hm'
    have hsq : Lc a * Lc a = 0 := hLc_mul_self a hqa
    have hpow : Lc a ^ m a = 0 := by
      obtain ⟨k, hk⟩ : ∃ k, m a = 2 + k := ⟨m a - 2, by omega⟩
      rw [hk, pow_add, pow_two, hsq, zero_mul]
    have hmem : (0 : SuperMvPowerSeries p (AlgHom.id ℂ ℂ)) ∈
        ((m.support.sort).map fun b => Lc b ^ m b) := by
      have ha : a ∈ m.support := Finsupp.mem_support_iff.mpr (by omega)
      have ha_sort : a ∈ m.support.sort := by simpa using ha
      exact List.mem_map.mpr ⟨a, ha_sort, hpow⟩
    exact List.prod_eq_zero hmem

  have hx : ∀ a (j : K →₀ ℕ), (Lc a).coeff j ≠ 0 →
      j.sum (fun α e => (e : ℤ) * (1 : ℤ)) = (1 : ℤ) := by
    intro a j hj
    dsimp only [Lc] at hj
    rw [superCoeff_sum] at hj
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hj
    rw [SuperMvPowerSeries.coeff_smul] at hi
    have h2 : j = Finsupp.single i 1 := by
      by_contra hne
      exact right_ne_zero_of_smul hi (SuperMvPowerSeries.coeff_X_ne hne)
    rw [h2, Finsupp.sum_single_index (by rw [Nat.cast_zero, zero_mul]), Nat.cast_one, one_mul]

  have hdegree (m : J →₀ ℕ) (hm : (wordC m).coeff n ≠ 0) :
      Finsupp.degree m = Finsupp.degree n := by
    have h1 := superLinearForms_prod_weight (par := p)
      (wJ := fun _ : J => (1 : ℤ)) (wK := fun _ : K => (1 : ℤ))
      (x := Lc) hx m m.support.sort n hm
    have hLdeg : ((m.support.sort).map fun j : J => (m j : ℤ) * 1).sum =
        ((Finsupp.degree m : ℕ) : ℤ) := by
      simp only [mul_one]
      rw [← List.sum_toFinset (fun j : J => (m j : ℤ)) (Finset.sort_nodup _ _),
        Finset.sort_toFinset, Finsupp.degree_apply]
      push_cast
      rfl
    have hNdeg : n.sum (fun α e => (e : ℤ) * 1) = ((Finsupp.degree n : ℕ) : ℤ) := by
      rw [Finsupp.degree_apply]
      simp only [mul_one]
      dsimp only [Finsupp.sum]
      push_cast
      rfl
    have hcast : ((Finsupp.degree n : ℕ) : ℤ) = ((Finsupp.degree m : ℕ) : ℤ) := by
      rw [← hNdeg, h1, hLdeg]
    exact_mod_cast hcast.symm

  refine ⟨s, ?_, ?_, ?_⟩
  · intro m hmA
    have hmC : (wordC m).coeff n ≠ 0 := by
      intro h0
      apply hmA
      rw [hword_coeff m n, h0, map_zero]
    have hsupp : m.support ⊆ support := by
      intro a ha
      by_contra haSupport
      have hcoeff0 : ∀ i, coords i a = 0 := by
        intro i
        by_contra hi
        exact haSupport (Finset.mem_biUnion.mpr
          ⟨i, Finset.mem_univ i, Finsupp.mem_support_iff.mpr hi⟩)
      have hLa : Lc a = 0 := by
        simp [Lc, hcoeff0]
      have hma : m a ≠ 0 := Finsupp.mem_support_iff.mp ha
      have hpow : Lc a ^ m a = 0 := by rw [hLa, zero_pow hma]
      have hmem : (0 : SuperMvPowerSeries p (AlgHom.id ℂ ℂ)) ∈
          ((m.support.sort).map fun b => Lc b ^ m b) := by
        have ha_sort : a ∈ m.support.sort := by simpa using ha
        exact List.mem_map.mpr ⟨a, ha_sort, hpow⟩
      have hword0 : wordC m = 0 := List.prod_eq_zero hmem
      exact hmC (by rw [hword0]; simp)
    have hdeg : Finsupp.degree m = Finsupp.degree n := hdegree m hmC
    have hbase : m ∈ base := by
      rw [Finset.mem_filter]
      refine ⟨?_, hdeg⟩
      rw [Finset.mem_finsupp_iff]
      refine ⟨hsupp, fun a _ => ?_⟩
      rw [Finset.mem_range]
      have hle : m a ≤ Finsupp.degree n := by
        rw [← hdeg]
        exact Finsupp.le_degree a m
      exact Nat.lt_succ_of_le hle
    have hsq : OddSquarefree q m := by
      by_contra hnot
      exact hmC (by rw [hword_zero_of_not_odd m hnot]; simp)
    exact Finset.mem_filter.mpr ⟨hbase, hsq⟩
  · intro m hm
    exact (Finset.mem_filter.mp hm).2
  · intro g
    rw [finiteSliceRestrictionCoefficient_def]
    change (∑ m ∈ base, ((wordC m).coeff n) • g m) =
      ∑ m ∈ s, (wordA m).coeff n * g m
    calc
      (∑ m ∈ base, ((wordC m).coeff n) • g m)
          = ∑ m ∈ base, (wordA m).coeff n * g m := by
            refine Finset.sum_congr rfl fun m _ => ?_
            rw [hword_coeff m n, Algebra.smul_def]
      _ = ∑ m ∈ s, (wordA m).coeff n * g m := by
            refine (Finset.sum_subset
              (Finset.filter_subset (fun m => OddSquarefree q m) base) ?_).symm
            intro m hmBase hmNotS
            have hnot : ¬ OddSquarefree q m := by
              intro hsq
              exact hmNotS (Finset.mem_filter.mpr ⟨hmBase, hsq⟩)
            have h0 : (wordC m).coeff n = 0 := by
              rw [hword_zero_of_not_odd m hnot]; simp
            rw [hword_coeff m n, h0, map_zero, zero_mul]

end HodgeAtoms
