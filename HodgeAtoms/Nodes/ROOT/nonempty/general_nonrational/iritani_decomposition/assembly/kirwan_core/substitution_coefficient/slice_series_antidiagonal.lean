module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.iritani.graded_novikov_bulk.action.coefficient.basic.api
public import TauCeti.RingTheory.SuperMvPowerSeries.Basic
import Mathlib.Data.Finsupp.Antidiagonal
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Finset.Powerset

/-!
The antidiagonal of a slice decomposition is the product of the even antidiagonal and a subset of
the odd part of the slice variables: the correspondence between writing `n` as a sum and choosing
a splitting of its even part together with a subset of its odd part.
-/

public noncomputable section

set_option quotPrecheck false

open TauCeti

namespace HodgeAtoms

local notation "EvenIdx[" d "]" => {a : {n : ℕ // 0 < n} // Even (d a)}
local notation "OddIdx[" d "]" => {a : {n : ℕ // 0 < n} // Odd (d a)}
local notation "Idx[" d "]" => ((EvenIdx[d] →₀ ℕ) × Finset OddIdx[d])
local notation "Mon[" d "," τ "," n "]" =>
  ((Finsupp.subtypeDomain (fun j => Even (d j)) (Finsupp.mapDomain τ n),
    Finset.subtype (fun j => Odd (d j)) (Finsupp.mapDomain τ n).support) : Idx[d])

/-- The monomials of the slice variables with exponent summing to an odd-squarefree monomial
are in bijection with the splittings of its even part and the subsets of its odd part. -/
theorem sliceMon_antidiagonal_image
    {K : Type} [LinearOrder K] {d : {a : ℕ // 0 < a} → ℕ}
    {τ : K ↪ {a : ℕ // 0 < a}} (_hτ : StrictMono τ)
    {p : K → ZMod 2} (_hp : ∀ i, p i = (d (τ i) : ZMod 2))
    {n : K →₀ ℕ} (_hn : OddSquarefree p n) :
    (Finset.antidiagonal n).image
        (fun r => (((Mon[d,τ,r.1]).1, (Mon[d,τ,r.2]).1), (Mon[d,τ,r.1]).2)) =
      Finset.antidiagonal (Mon[d,τ,n]).1 ×ˢ (Mon[d,τ,n]).2.powerset := by
  classical
  have hsupp_m : (Finsupp.mapDomain τ n).support = n.support.image τ :=
    Finsupp.support_mapDomain_of_nonneg (fun _ => Nat.zero_le _) τ
  have hsupp_g : ∀ (s : Finset OddIdx[d]),
      (Finsupp.indicator s fun _ _ => (1 : ℕ)).support = s := by
    intro s
    ext i
    rw [Finsupp.mem_support_iff]
    by_cases hi : i ∈ s
    · rw [Finsupp.indicator_of_mem hi]; simp [hi]
    · rw [Finsupp.indicator_of_notMem hi]; simp [hi]
  have heven_odd : ∀ j : {a : ℕ // 0 < a}, Even (d j) ∨ Odd (d j) := fun j =>
    Nat.even_or_odd (d j)
  have hvanish_odd : ∀ (P : EvenIdx[d] →₀ ℕ) (j : {a : ℕ // 0 < a}), Odd (d j) →
      (Finsupp.mapDomain Subtype.val P) j = 0 := by
    intro P j hj
    apply Finsupp.mapDomain_of_notMem_image_support
    rintro ⟨i, _, rfl⟩
    exact Nat.not_odd_iff_even.mpr i.2 hj
  have hvanish_even : ∀ (s : Finset OddIdx[d]) (j : {a : ℕ // 0 < a}), Even (d j) →
      (Finsupp.mapDomain Subtype.val (Finsupp.indicator s fun _ _ => (1 : ℕ))) j = 0 := by
    intro s j hj
    apply Finsupp.mapDomain_of_notMem_image_support
    rintro ⟨i, _, rfl⟩
    exact Nat.not_even_iff_odd.mpr i.2 hj
  have hval_even : ∀ (P' : EvenIdx[d] →₀ ℕ) (j : {a : ℕ // 0 < a}) (hj : Even (d j)),
      (Finsupp.mapDomain Subtype.val P') j = P' ⟨j, hj⟩ := fun P' j hj =>
    Finsupp.mapDomain_apply_of_injective (fun _ _ h => Subtype.ext h) P' ⟨j, hj⟩
  have hval_odd : ∀ (s' : Finset OddIdx[d]) (j : {a : ℕ // 0 < a}) (hj : Odd (d j)),
      (Finsupp.mapDomain Subtype.val (Finsupp.indicator s' fun _ _ => (1 : ℕ))) j =
        Finsupp.indicator s' (fun _ _ => (1 : ℕ)) ⟨j, hj⟩ := fun s' j hj =>
    Finsupp.mapDomain_apply_of_injective (fun _ _ h => Subtype.ext h) _ ⟨j, hj⟩
  have hrange : ∀ {i : {a : ℕ // 0 < a}} (hi : i ∈ (Finsupp.mapDomain τ n).support),
      i ∈ Set.range τ := by
    intro i hi
    rcases Finset.mem_image.mp (hsupp_m ▸ hi) with ⟨k, _, hk⟩
    exact ⟨k, hk⟩
  ext ⟨⟨P, Q⟩, s⟩
  rw [Finset.mem_image, Finset.mem_product, Finset.mem_antidiagonal, Finset.mem_powerset]
  constructor
  · rintro ⟨r, hr, hrr⟩
    have hrn : r.1 + r.2 = n := Finset.mem_antidiagonal.mp hr
    have h12 : (Mon[d,τ,r.1]).1 + (Mon[d,τ,r.2]).1 = (Mon[d,τ,n]).1 := by
      rw [← Finsupp.subtypeDomain_add, ← Finsupp.mapDomain_add, hrn]
    have hsub : (Mon[d,τ,r.1]).2 ⊆ (Mon[d,τ,n]).2 := by
      have hle : Finsupp.mapDomain τ r.1 ≤ Finsupp.mapDomain τ n := by
        rw [← hrn, Finsupp.mapDomain_add]
        exact le_self_add
      exact Finset.subtype_mono (Finsupp.support_mono hle)
    have hpair1 : (Mon[d,τ,r.1]).1 = P := congrArg Prod.fst (Prod.ext_iff.mp hrr).1
    have hpair2 : (Mon[d,τ,r.2]).1 = Q := congrArg Prod.snd (Prod.ext_iff.mp hrr).1
    have hodd : (Mon[d,τ,r.1]).2 = s := (Prod.ext_iff.mp hrr).2
    rw [hpair1, hpair2] at h12
    exact ⟨h12, by rw [← hodd]; exact hsub⟩
  · rintro ⟨hPQ, hsub⟩
    have hP_le : P ≤ (Mon[d,τ,n]).1 := hPQ ▸ le_self_add
    have hQ_le : Q ≤ (Mon[d,τ,n]).1 := hPQ ▸ le_add_self
    have hsup : ∀ {P' : EvenIdx[d] →₀ ℕ}, P' ≤ (Mon[d,τ,n]).1 → ∀ i ∈ P'.support,
        i.1 ∈ (Finsupp.mapDomain τ n).support := by
      intro P' hP' i hi
      have h := Finsupp.support_mono hP' hi
      rw [Finsupp.support_subtypeDomain] at h
      exact Finset.mem_subtype.mp h
    have hP1 := hsup hP_le
    have hQ1 := hsup hQ_le
    have hs1 : ∀ i ∈ s, i.1 ∈ (Finsupp.mapDomain τ n).support := fun i hi =>
      Finset.mem_subtype.mp (hsub hi)
    have hTsup : ∀ (P' : EvenIdx[d] →₀ ℕ) (s' : Finset OddIdx[d]),
        (∀ i ∈ P'.support, i.1 ∈ (Finsupp.mapDomain τ n).support) →
        (∀ i ∈ s', i.1 ∈ (Finsupp.mapDomain τ n).support) →
        ∀ x ∈ (Finsupp.mapDomain Subtype.val P' +
            Finsupp.mapDomain Subtype.val (Finsupp.indicator s' fun _ _ => (1 : ℕ))).support,
          x ∈ Set.range τ := by
      intro P' s' hPs hgs x hx
      rcases Finset.mem_union.mp (Finsupp.support_add hx) with h | h
      · rw [Finsupp.support_mapDomain_of_nonneg (fun _ => Nat.zero_le _)] at h
        rcases Finset.mem_image.mp h with ⟨i, hi, rfl⟩
        exact hrange (hPs i hi)
      · rw [Finsupp.support_mapDomain_of_nonneg (fun _ => Nat.zero_le _), hsupp_g s'] at h
        rcases Finset.mem_image.mp h with ⟨i, hi, rfl⟩
        exact hrange (hgs i hi)
    have hTeven : ∀ (P' : EvenIdx[d] →₀ ℕ) (s' : Finset OddIdx[d]),
        Finsupp.subtypeDomain (fun j => Even (d j))
          (Finsupp.mapDomain Subtype.val P' +
            Finsupp.mapDomain Subtype.val (Finsupp.indicator s' fun _ _ => (1 : ℕ))) = P' := by
      intro P' s'
      ext ⟨j, hj⟩
      simp only [Finsupp.subtypeDomain_apply, Finsupp.add_apply]
      rw [hval_even P' j hj, hvanish_even s' j hj, add_zero]
    have hTodd : ∀ (P' : EvenIdx[d] →₀ ℕ) (s' : Finset OddIdx[d]),
        Finset.subtype (fun j => Odd (d j))
          (Finsupp.mapDomain Subtype.val P' +
            Finsupp.mapDomain Subtype.val (Finsupp.indicator s' fun _ _ => (1 : ℕ))).support =
          s' := by
      intro P' s'
      ext ⟨j, hj⟩
      simp only [Finset.mem_subtype, Finsupp.mem_support_iff, Finsupp.add_apply,
        hvanish_odd P' j hj, zero_add, hval_odd s' j hj, Finsupp.indicator_apply]
      by_cases hi : ⟨j, hj⟩ ∈ s'
      · rw [dite_eq_left hi]; simp [hi]
      · rw [dite_eq_right hi]; simp [hi]
    set u := Finsupp.comapDomain τ (Finsupp.mapDomain Subtype.val P +
        Finsupp.mapDomain Subtype.val (Finsupp.indicator s fun _ _ => (1 : ℕ)))
      τ.injective.injOn with hu_def
    have hTbody_range : ∀ x ∈ (Finsupp.mapDomain Subtype.val P +
        Finsupp.mapDomain Subtype.val (Finsupp.indicator s fun _ _ => (1 : ℕ))).support,
        x ∈ Set.range τ := hTsup P s hP1 hs1
    have hhl : (↑(Finsupp.mapDomain Subtype.val P +
        Finsupp.mapDomain Subtype.val (Finsupp.indicator s fun _ _ => (1 : ℕ))).support) ⊆
        Set.range τ := fun x hx => hTbody_range x hx
    have hu_map : Finsupp.mapDomain τ u =
        Finsupp.mapDomain Subtype.val P +
          Finsupp.mapDomain Subtype.val (Finsupp.indicator s fun _ _ => (1 : ℕ)) := by
      rw [hu_def]
      exact Finsupp.mapDomain_comapDomain τ τ.injective _ hhl
    have hu_apply : ∀ k, u k = (Finsupp.mapDomain Subtype.val P +
        Finsupp.mapDomain Subtype.val (Finsupp.indicator s fun _ _ => (1 : ℕ))) (τ k) := by
      intro k
      rw [hu_def, Finsupp.comapDomain_apply]
    have hwk : ∀ k, (Finsupp.mapDomain τ n) (τ k) = n k :=
      fun k => Finsupp.mapDomain_apply_of_injective τ.injective n k
    have hvu : u ≤ n := by
      rw [Finsupp.le_def]
      intro k
      rw [← hwk k, hu_apply k]
      rcases heven_odd (τ k) with hje | hjo
      · rw [Finsupp.add_apply, hvanish_even s (τ k) hje, add_zero]
        by_cases hex : ∃ i : EvenIdx[d], i.1 = τ k
        · obtain ⟨i, hi⟩ := hex
          rw [← hi, hval_even P i.1 i.2]
          have h := hP_le i
          rw [show (Mon[d,τ,n]).1 i = (Finsupp.mapDomain τ n) i.1 from rfl] at h
          exact h
        · rw [Finsupp.mapDomain_of_notMem_image_support (by
              rintro ⟨i, _, h'⟩
              exact hex ⟨i, h'⟩)]
          exact Nat.zero_le _
      · rw [Finsupp.add_apply, hvanish_odd P (τ k) hjo, zero_add]
        by_cases hex : ∃ i : OddIdx[d], i.1 = τ k
        · obtain ⟨i, hi⟩ := hex
          rw [← hi, hval_odd s i.1 i.2]
          by_cases his : i ∈ s
          · rw [Finsupp.indicator_of_mem his]
            have hmem : i.1 ∈ (Finsupp.mapDomain τ n).support := hs1 i his
            exact Nat.pos_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hmem)
          · rw [Finsupp.indicator_of_notMem his]
            exact Nat.zero_le _
        · rw [Finsupp.mapDomain_of_notMem_image_support (by
              rintro ⟨i, _, h'⟩
              exact hex ⟨i, h'⟩)]
          exact Nat.zero_le _
    have heven_u : (Mon[d,τ,u]).1 = P := by
      rw [hu_map, hTeven]
    have hodd_u : (Mon[d,τ,u]).2 = s := by
      rw [hu_map, hTodd]
    have hoddv : (Mon[d,τ,n - u]).1 = Q := by
      ext i
      by_cases hi : ∃ k : K, i.1 = τ k
      · obtain ⟨k, hk⟩ := hi
        have h1 : (Mon[d,τ,n - u]).1 i = n k - u k := by
          rw [show (Mon[d,τ,n - u]).1 i = (Finsupp.mapDomain τ (n - u)) i.1 from rfl, hk]
          rw [Finsupp.mapDomain_apply_of_injective τ.injective (n - u) k]
          rfl
        have h4 : (Mon[d,τ,n]).1 i = n k := by
          rw [show (Mon[d,τ,n]).1 i = (Finsupp.mapDomain τ n) i.1 from rfl, hk]
          exact Finsupp.mapDomain_apply_of_injective τ.injective n k
        have h5 : P i + Q i = (Mon[d,τ,n]).1 i := by
          rw [← Finsupp.add_apply]
          exact congrArg (fun f : EvenIdx[d] →₀ ℕ => f i) hPQ
        have h3 : n k = P i + Q i := by
          rw [← h4]
          exact h5.symm
        have h2 : u k = P i := by
          rw [hu_apply k, ← hk, Finsupp.add_apply, hvanish_even s i.1 i.2, add_zero]
          exact hval_even P i.1 i.2
        rw [h1, h3, h2]
        omega
      · have h1 : (Mon[d,τ,n - u]).1 i = 0 := by
          rw [show (Mon[d,τ,n - u]).1 i = (Finsupp.mapDomain τ (n - u)) i.1 from rfl]
          exact Finsupp.mapDomain_of_notMem_range (n - u) i.1
            (fun hmem => hi (by obtain ⟨k, hk⟩ := hmem; exact ⟨k, hk.symm⟩))
        rw [h1]
        by_contra hne
        rw [eq_comm] at hne
        have h5 : i.1 ∈ (Finsupp.mapDomain τ n).support :=
          hQ1 i (Finsupp.mem_support_iff.mpr hne)
        rcases Finset.mem_image.mp (hsupp_m ▸ h5) with ⟨k, _, hk⟩
        exact hi ⟨k, hk.symm⟩
    refine ⟨(u, n - u), Finset.mem_antidiagonal.mpr ?_, ?_⟩
    · exact add_tsub_cancel_of_le hvu
    · rw [heven_u, hoddv, hodd_u]
end HodgeAtoms
