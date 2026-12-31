module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.monomial
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.sign
public import HodgeAtoms.Nodes.«def».iritani.graded_novikov_bulk.action.coefficient.basic
public import Mathlib.Data.Finsupp.Antidiagonal
public import Mathlib.Data.Multiset.Sort
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.sign.koszul_count
import HodgeAtoms.Nodes.change.fundamental_solution_tangent_coefficient.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign.monotone.api
import HodgeAtoms.Nodes.«def».iritani.graded_novikov_bulk.action.coefficient.basic.api

public section

namespace HodgeAtoms

variable {J I : Type*} [DecidableEq J] [DecidableEq I] [LinearOrder J] [LinearOrder I]
  (e : J ≃ I) (dI : I → ℕ)

/-- Splitting a sub-monomial pair `(u, v)` with `u + v = m` for an odd-squarefree
`m` is the same as splitting the even part of `m` in the antidiagonal and
choosing a subset of its odd coordinates: the even part of `u` is the second
component, the odd coordinates of `u` are the complement of the chosen subset,
and the odd coordinates of `v` are the chosen subset. -/
theorem sum_antidiagonal_monomialEquiv {β : Type*} [AddCommMonoid β]
    (F : (J →₀ ℕ) → (J →₀ ℕ) → β) (m : J →₀ ℕ) (hm : monomialOddSquarefree e dI m) :
    ∑ uv ∈ Finset.antidiagonal m, F uv.1 uv.2 =
    ∑ p ∈ Finset.antidiagonal (monomialEquiv e dI ⟨m, hm⟩).1,
      ∑ s ∈ (monomialEquiv e dI ⟨m, hm⟩).2.powerset,
        F ((monomialEquiv e dI).symm (p.2, (monomialEquiv e dI ⟨m, hm⟩).2 \ s)).val
          ((monomialEquiv e dI).symm (p.1, s)).val := by
  classical
  set mb := monomialEquiv e dI ⟨m, hm⟩ with hmb
  have hmbI : monomialIndexExponent dI mb = Finsupp.equivMapDomain e m := by
    rw [hmb]
    exact monomialIndexExponent_monomialEquiv e dI ⟨m, hm⟩
  have hoddmem : ∀ (w : J →₀ ℕ) (a : I) (ha : Odd (dI a)),
      (⟨a, ha⟩ : {x : I // Odd (dI x)}) ∈ (monomialEquivForward e dI w).2 ↔
        (Finsupp.equivMapDomain e w) a ≠ 0 := by
    intro w a ha
    simp only [monomialEquivForward_eq, Finset.mem_subtype, Finset.mem_filter,
      Finsupp.mem_support_iff]
    exact ⟨fun h => h.1, fun h => ⟨h, ha⟩⟩
  have hmbodd : ∀ (a : I) (ha : Odd (dI a)),
      (⟨a, ha⟩ : {x : I // Odd (dI x)}) ∈ mb.2 ↔
        (Finsupp.equivMapDomain e m) a ≠ 0 := by
    intro a ha
    rw [hmb, monomialEquiv_apply]
    exact hoddmem m a ha
  have hU : ∀ (pE : {a : I // Even (dI a)} →₀ ℕ) (sFin : Finset {a : I // Odd (dI a)}),
      Finsupp.equivMapDomain e ((monomialEquiv e dI).symm (pE, sFin)).val =
        monomialIndexExponent dI (pE, sFin) := by
    intro pE sFin
    rw [monomialEquiv_symm_val, equivMapDomain_equivMapDomain_symm]
  have hpt : ∀ (uv : (J →₀ ℕ) × (J →₀ ℕ)), uv ∈ Finset.antidiagonal m → ∀ a : I,
      (Finsupp.equivMapDomain e uv.1) a + (Finsupp.equivMapDomain e uv.2) a =
        (Finsupp.equivMapDomain e m) a := by
    intro uv huv a
    have hsum := Finset.mem_antidiagonal.mp huv
    rw [equivMapDomain_apply, equivMapDomain_apply, equivMapDomain_apply,
      ← Finsupp.add_apply, hsum]
  have hUV : ∀ (uv : (J →₀ ℕ) × (J →₀ ℕ)), uv ∈ Finset.antidiagonal m →
      ((monomialEquiv e dI).symm
        ((Finsupp.equivMapDomain e uv.1).subtypeDomain (fun a => Even (dI a)),
          mb.2 \ (monomialEquivForward e dI uv.2).2)).val = uv.1 ∧
      ((monomialEquiv e dI).symm
        ((Finsupp.equivMapDomain e uv.2).subtypeDomain (fun a => Even (dI a)),
          (monomialEquivForward e dI uv.2).2)).val = uv.2 := by
    intro uv huv
    constructor
    · ext j
      rw [← equivMapDomain_apply_eq e _ j, ← equivMapDomain_apply_eq e uv.1 j, hU]
      by_cases ha : Even (dI (e j))
      · rw [monomialIndexExponent_apply_even _ _ ha, Finsupp.subtypeDomain_apply]
      · have hodd : Odd (dI (e j)) := Nat.not_even_iff_odd.mp ha
        rw [monomialIndexExponent_apply_odd _ _ hodd]
        have hsum := hpt uv huv (e j)
        have hle : (Finsupp.equivMapDomain e m) (e j) ≤ 1 := by
          rw [equivMapDomain_apply_eq]
          exact (monomialOddSquarefree_iff e dI m).mp hm j hodd
        by_cases hx2 : (Finsupp.equivMapDomain e uv.2) (e j) = 0
        · have hnotmem : (⟨e j, hodd⟩ : {x : I // Odd (dI x)}) ∉
              (monomialEquivForward e dI uv.2).2 :=
            fun hmem => (hoddmem uv.2 (e j) hodd).mp hmem hx2
          by_cases hmem : (⟨e j, hodd⟩ : {x : I // Odd (dI x)}) ∈ mb.2
          · have hsdiff : (⟨e j, hodd⟩ : {x : I // Odd (dI x)}) ∈
                mb.2 \ (monomialEquivForward e dI uv.2).2 :=
              Finset.mem_sdiff.mpr ⟨hmem, hnotmem⟩
            rw [if_pos hsdiff]
            have hxm : (Finsupp.equivMapDomain e m) (e j) ≠ 0 :=
              (hmbodd (e j) hodd).mp hmem
            omega
          · have hsdiff : (⟨e j, hodd⟩ : {x : I // Odd (dI x)}) ∉
                mb.2 \ (monomialEquivForward e dI uv.2).2 :=
              fun h => hmem (Finset.mem_sdiff.mp h).1
            rw [if_neg hsdiff]
            have hxm : (Finsupp.equivMapDomain e m) (e j) = 0 := by
              by_contra hc
              exact hmem ((hmbodd (e j) hodd).mpr hc)
            omega
        · have hmem2 : (⟨e j, hodd⟩ : {x : I // Odd (dI x)}) ∈
              (monomialEquivForward e dI uv.2).2 :=
            (hoddmem uv.2 (e j) hodd).mpr hx2
          have hsdiff : (⟨e j, hodd⟩ : {x : I // Odd (dI x)}) ∉
              mb.2 \ (monomialEquivForward e dI uv.2).2 :=
            fun h => (Finset.mem_sdiff.mp h).2 hmem2
          rw [if_neg hsdiff]
          omega
    · ext j
      rw [← equivMapDomain_apply_eq e _ j, ← equivMapDomain_apply_eq e uv.2 j, hU]
      by_cases ha : Even (dI (e j))
      · rw [monomialIndexExponent_apply_even _ _ ha, Finsupp.subtypeDomain_apply]
      · have hodd : Odd (dI (e j)) := Nat.not_even_iff_odd.mp ha
        rw [monomialIndexExponent_apply_odd _ _ hodd]
        have hsum := hpt uv huv (e j)
        have hle : (Finsupp.equivMapDomain e m) (e j) ≤ 1 := by
          rw [equivMapDomain_apply_eq]
          exact (monomialOddSquarefree_iff e dI m).mp hm j hodd
        by_cases hx2 : (Finsupp.equivMapDomain e uv.2) (e j) = 0
        · have hnotmem : (⟨e j, hodd⟩ : {x : I // Odd (dI x)}) ∉
              (monomialEquivForward e dI uv.2).2 :=
            fun hmem => (hoddmem uv.2 (e j) hodd).mp hmem hx2
          rw [if_neg hnotmem]
          exact hx2.symm
        · have hmem2 : (⟨e j, hodd⟩ : {x : I // Odd (dI x)}) ∈
              (monomialEquivForward e dI uv.2).2 :=
            (hoddmem uv.2 (e j) hodd).mpr hx2
          rw [if_pos hmem2]
          omega
  rw [← Finset.sum_product']
  refine Finset.sum_bij'
    (fun uv _ => (((Finsupp.equivMapDomain e uv.2).subtypeDomain (fun a => Even (dI a)),
      (Finsupp.equivMapDomain e uv.1).subtypeDomain (fun a => Even (dI a))),
      (monomialEquivForward e dI uv.2).2))
    (fun ps _ => (((monomialEquiv e dI).symm (ps.1.2, mb.2 \ ps.2)).val,
      ((monomialEquiv e dI).symm (ps.1.1, ps.2)).val)) ?_ ?_ ?_ ?_ ?_
  · intro uv huv
    refine Finset.mem_product.mpr ⟨?_, Finset.mem_powerset.mpr ?_⟩
    · rw [Finset.mem_antidiagonal]
      ext ⟨a, ha⟩
      rw [Finsupp.add_apply, Finsupp.subtypeDomain_apply, Finsupp.subtypeDomain_apply,
        add_comm, hpt uv huv a, ← hmbI, monomialIndexExponent_apply_even _ _ ha]
    · intro a ha_mem
      obtain ⟨x, hx⟩ := a
      rw [hoddmem uv.2 x hx] at ha_mem
      rw [hmbodd x hx]
      have hsum := hpt uv huv x
      omega
  · intro ps hps
    obtain ⟨hp, hs⟩ := Finset.mem_product.mp hps
    rw [Finset.mem_powerset] at hs
    rw [Finset.mem_antidiagonal] at hp
    rw [Finset.mem_antidiagonal]
    set uOf := ((monomialEquiv e dI).symm (ps.1.2, mb.2 \ ps.2)).val with huOf
    set vOf := ((monomialEquiv e dI).symm (ps.1.1, ps.2)).val with hvOf
    ext j
    rw [← equivMapDomain_apply_eq e (uOf + vOf) j, ← equivMapDomain_apply_eq e m j]
    rw [equivMapDomain_apply, Finsupp.add_apply, ← equivMapDomain_apply e uOf (e j),
      ← equivMapDomain_apply e vOf (e j), huOf, hvOf, hU, hU, ← hmbI]
    rcases Nat.even_or_odd (dI (e j)) with ha | ha
    · rw [monomialIndexExponent_apply_even _ _ ha, monomialIndexExponent_apply_even _ _ ha,
        monomialIndexExponent_apply_even _ _ ha]
      have hpt2 := congrArg (fun f => f ⟨e j, ha⟩) hp
      simp only [Finsupp.add_apply] at hpt2
      dsimp only
      omega
    · rw [monomialIndexExponent_apply_odd _ _ ha, monomialIndexExponent_apply_odd _ _ ha,
        monomialIndexExponent_apply_odd _ _ ha]
      by_cases h1 : (⟨e j, ha⟩ : {x : I // Odd (dI x)}) ∈ ps.2
      · have h2 : (⟨e j, ha⟩ : {x : I // Odd (dI x)}) ∈ mb.2 := hs h1
        simp [Finset.mem_sdiff, h1, h2]
      · by_cases h2 : (⟨e j, ha⟩ : {x : I // Odd (dI x)}) ∈ mb.2 <;>
          simp [Finset.mem_sdiff, h1, h2]
  · intro uv huv
    exact Prod.ext (hUV uv huv).1 (hUV uv huv).2
  · intro ps hps
    obtain ⟨hp, hs⟩ := Finset.mem_product.mp hps
    apply Prod.ext
    · apply Prod.ext
      · ext ⟨a, ha⟩
        rw [Finsupp.subtypeDomain_apply, hU, monomialIndexExponent_apply_even _ _ ha]
      · ext ⟨a, ha⟩
        rw [Finsupp.subtypeDomain_apply, hU, monomialIndexExponent_apply_even _ _ ha]
    · ext ⟨a, ha⟩
      rw [hoddmem, hU, monomialIndexExponent_apply_odd _ _ ha]
      by_cases hmem : (⟨a, ha⟩ : {x : I // Odd (dI x)}) ∈ ps.2 <;> simp [hmem]
  · intro uv huv
    rw [(hUV uv huv).1, (hUV uv huv).2]


/-- The epsilon sign of a sum of two sub-monomials of an odd-squarefree monomial
times the Koszul sign of the concatenation of their sorted words in `J` is the
product of the two epsilon signs times the odd monomial sign of their odd
supports in `I`. -/
theorem monomialEpsilonSign_mul_bulkKoszulSign_eq_oddMonomialSign
    {e₀ : J ≃ {a : ℕ // 0 < a}} {d₀ : {a : ℕ // 0 < a} → ℕ} (u v : J →₀ ℕ)
    (hm : monomialOddSquarefree e₀ d₀ (u + v)) :
    monomialEpsilonSign e₀ (fun a => decide (d₀ a % 2 = 1)) (u + v) *
      bulkKoszulSign (fun j => if decide (d₀ (e₀ j) % 2 = 1) then 1 else 0)
        (u.toMultiset.sort ++ v.toMultiset.sort).get =
    monomialEpsilonSign e₀ (fun a => decide (d₀ a % 2 = 1)) u *
      monomialEpsilonSign e₀ (fun a => decide (d₀ a % 2 = 1)) v *
      oddMonomialSign d₀ (monomialEquivForward e₀ d₀ u).2
        (monomialEquivForward e₀ d₀ v).2 := by
  classical
  have hm' : ∀ j, decide (d₀ (e₀ j) % 2 = 1) = true → (u + v) j ≤ 1 := by
    intro j hj
    exact (monomialOddSquarefree_iff e₀ d₀ (u + v)).mp hm j (Nat.odd_iff.mpr (of_decide_eq_true hj))
  rw [monomialEpsilonSign_mul_bulkKoszulSign_append e₀ (fun a => decide (d₀ a % 2 = 1)) u v hm']
  congr 1
  have hmap : ∀ w : J →₀ ℕ, w.mapDomain e₀ = Finsupp.equivMapDomain e₀ w :=
    fun w => (Finsupp.equivMapDomain_eq_mapDomain e₀ w).symm
  rw [hmap u, hmap v, bulkKoszulSign_append_sorted _ (Multiset.pairwise_sort _ _),
    bulkKoszulSign_of_monotone _
      ((Finsupp.equivMapDomain e₀ v).toMultiset.sort (fun a b => a ≤ b)).get
      (List.pairwise_iff_get.mp
        (Multiset.pairwise_sort (Finsupp.equivMapDomain e₀ v).toMultiset (fun a b => a ≤ b))),
    mul_one]
  have hmap' : ∀ w : J →₀ ℕ, w ≤ u + v → ∀ a, Odd (d₀ a) →
      (Finsupp.equivMapDomain e₀ w) a ≤ 1 := by
    intro w hw a ha
    rw [equivMapDomain_apply]
    refine (hw _).trans ((monomialOddSquarefree_iff e₀ d₀ (u + v)).mp hm _ ?_)
    rwa [Equiv.apply_symm_apply]
  have hw : ∀ a, Odd ((fun a => if decide (d₀ a % 2 = 1) then (1 : ℤ) else 0) a) ↔
      Odd (d₀ a) := by
    intro a
    by_cases h : d₀ a % 2 = 1 <;> simp [h, Nat.odd_iff]
  rw [oddMonomialSign_def, monomialEquivForward_eq, monomialEquivForward_eq,
    monomialCrossCount_sort_eq_koszulExponent (fun a => Odd (d₀ a)) _ hw _ _
      (hmap' u (self_le_add_right u v)) (hmap' v (self_le_add_left v u))]

end HodgeAtoms
