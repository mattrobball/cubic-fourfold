module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.descendant_bulk_coefficient
public import Mathlib.Data.List.Permutation
public import Mathlib.Data.Finsupp.Multiset
public import Mathlib.Data.Multiset.Sort
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Data.Fintype.Perm
import TauCeti.Data.Fintype.Fiber
import TauCeti.Data.Multiset.Sort

public section

namespace HodgeAtoms

/-- Under graded symmetry of the evaluation on ordered words, the normalized bulk
coefficient at an odd-squarefree monomial is the signed evaluation of the sorted word,
divided by the factorials of the multiplicities. -/
theorem descendantBulkCoefficient_eq_sorted {I R : Type*} [LinearOrder I]
    [AddCommGroup R] [Module ℚ R] (odd : I → Bool) (C : List I → R)
    (hsym : ∀ (l₁ : List I) (x y : I) (l₂ : List I),
      C (l₁ ++ x :: y :: l₂) =
        ((-1 : ℚ) ^ (if odd x = true ∧ odd y = true then 1 else 0)) •
          C (l₁ ++ y :: x :: l₂))
    (m : I →₀ ℕ) (hm : ∀ i ∈ m.support, odd i = true → m i ≤ 1) :
    descendantBulkCoefficient odd m C =
      ((m.prod fun _ n => (n.factorial : ℚ)))⁻¹ •
        (((-1 : ℚ) ^ (m.toMultiset.countP (fun i => odd i = true) * (m.toMultiset.countP (fun i => odd i = true) - 1) / 2)) •
          C (m.toMultiset.sort (· ≤ ·))) := by
  classical
  -- Moving the front letter rightwards into a sorted list costs one sign per odd
  -- smaller letter it passes.
  have hmove : ∀ (s : List I), s.Pairwise (· ≤ ·) → ∀ (x : I) (p : List I),
      C (p ++ x :: s) =
        ((-1 : ℚ) ^ (if odd x = true then
          s.countP (fun y => odd y && decide (y < x)) else 0)) •
          C (p ++ s.orderedInsert (· ≤ ·) x) := by
    intro s
    induction s with
    | nil =>
      intro _ x p
      simp
    | cons y t ih =>
      intro hs x p
      rw [List.pairwise_cons] at hs
      obtain ⟨hy, ht⟩ := hs
      by_cases hxy : x ≤ y
      · have hins : (y :: t).orderedInsert (· ≤ ·) x = x :: y :: t := by
          simp [List.orderedInsert_cons, hxy]
        rw [hins]
        have hcount0 : (y :: t).countP (fun z => odd z && decide (z < x)) = 0 := by
          rw [List.countP_eq_zero]
          intro z hz
          have hzx : ¬ z < x := by
            rcases List.mem_cons.mp hz with rfl | hz
            · exact not_lt.mpr hxy
            · exact not_lt.mpr (hxy.trans (hy z hz))
          simp [hzx]
        simp [hcount0]
      · have hlt : y < x := not_le.mp hxy
        have hins : (y :: t).orderedInsert (· ≤ ·) x = y :: t.orderedInsert (· ≤ ·) x := by
          simp [List.orderedInsert_cons, hxy]
        rw [hsym p x y t, hins]
        have hstep : C (p ++ y :: x :: t) =
            C ((p ++ [y]) ++ x :: t) := by
          rw [List.append_assoc]
          simp
        rw [hstep, ih ht x (p ++ [y])]
        have hstep2 : C ((p ++ [y]) ++ t.orderedInsert (· ≤ ·) x) =
            C (p ++ y :: t.orderedInsert (· ≤ ·) x) := by
          rw [List.append_assoc]
          simp
        rw [hstep2, smul_smul, ← pow_add]
        congr 2
        by_cases hx : odd x = true <;> by_cases hy2 : odd y = true <;>
          simp [hx, hy2, hlt, List.countP_cons] <;> omega
  -- Sorting a word by adjacent swaps: the sign is (-1) to the inversion count of the
  -- defining expression of the bulk coefficient.
  have hsort : ∀ (w p : List I),
      C (p ++ w) =
        ((-1 : ℚ) ^ ((w.tails.map fun tail =>
          match tail with
          | [] => 0
          | i :: rest => if odd i then rest.countP (fun j => odd j && decide (j < i))
              else 0).sum)) •
          C (p ++ (↑w : Multiset I).sort (· ≤ ·)) := by
    intro w
    induction w with
    | nil =>
      intro p
      simp
    | cons x t ih =>
      intro p
      have hinv : (((x :: t).tails.map fun tail =>
            match tail with
            | [] => 0
            | i :: rest => if odd i then rest.countP (fun j => odd j && decide (j < i))
                else 0).sum) =
          (if odd x then t.countP (fun j => odd j && decide (j < x)) else 0) +
            ((t.tails.map fun tail =>
              match tail with
              | [] => 0
              | i :: rest => if odd i then rest.countP (fun j => odd j && decide (j < i))
                  else 0).sum) := by
        simp [List.tails_cons]
      have hpre : p ++ x :: t = (p ++ [x]) ++ t := by
        rw [List.append_assoc]
        simp
      rw [hpre, ih (p ++ [x])]
      have hpre2 : C ((p ++ [x]) ++ (↑t : Multiset I).sort (· ≤ ·)) =
          C (p ++ x :: (↑t : Multiset I).sort (· ≤ ·)) := by
        rw [List.append_assoc]
        simp
      have hperm : List.Perm ((↑t : Multiset I).sort (· ≤ ·)) t := by
        rw [← Multiset.coe_eq_coe]
        exact Multiset.sort_eq _ _
      have hexp : ((t.tails.map fun tail =>
              match tail with
              | [] => 0
              | i :: rest => if odd i then rest.countP (fun j => odd j && decide (j < i))
                  else 0).sum) +
            (if odd x = true then
              ((↑t : Multiset I).sort (· ≤ ·)).countP
                (fun j => odd j && decide (j < x)) else 0) =
          (((x :: t).tails.map fun tail =>
              match tail with
              | [] => 0
              | i :: rest => if odd i then rest.countP (fun j => odd j && decide (j < i))
                  else 0).sum) := by
        rw [hinv]
        by_cases hx : odd x = true
        · simp only [hx, if_true]
          rw [hperm.countP_eq (fun j => odd j && decide (j < x))]
          exact Nat.add_comm _ _
        · simp [hx]
      have hsortcons : ((↑(x :: t) : Multiset I).sort (· ≤ ·)) =
          ((↑t : Multiset I).sort (· ≤ ·)).orderedInsert (· ≤ ·) x := by
        have hcoe : ((↑(x :: t) : Multiset I)) = x ::ₘ (↑t : Multiset I) := by
          simp
        rw [hcoe]
        exact Multiset.sort_cons_eq_orderedInsert (· ≤ ·) x _
      rw [hpre2, hmove _ (Multiset.pairwise_sort _ _) x p, smul_smul, ← pow_add, hexp,
        hsortcons]
  -- Cardinality of the distinct permutations of the letter list, times the factorial
  -- product, is the factorial of the length: every distinct word has the same number
  -- of position permutations above it.
  have hcard : (m.toMultiset.toList.permutations.toFinset).card *
        (m.prod fun _ n => n.factorial) =
      (m.toMultiset.toList.length).factorial := by
    classical
    have huniv : ∀ l : List I, (Finset.univ.val.map l.get) = (l : Multiset I) := by
      intro l
      simp
    have hfiber : ∀ w ∈ m.toMultiset.toList.permutations.toFinset,
        (Finset.univ.filter (fun σ : Equiv.Perm (Fin m.toMultiset.toList.length) =>
          List.ofFn (m.toMultiset.toList.get ∘ σ) = w)).card =
          ∏ y ∈ m.toMultiset.toFinset, (m.toMultiset.count y).factorial := by
      intro w hw
      rw [List.mem_toFinset, List.mem_permutations] at hw
      have hwlen : w.length = m.toMultiset.toList.length := hw.length_eq
      have hge : ∀ σ : Equiv.Perm (Fin m.toMultiset.toList.length),
          (List.ofFn (m.toMultiset.toList.get ∘ σ) = w ↔
            ∀ i : Fin m.toMultiset.toList.length,
              m.toMultiset.toList.get (σ i) = w.get ⟨i.val, by
                rw [hwlen]; exact i.isLt⟩) := by
        intro σ
        constructor
        · intro h i
          have hsome : (List.ofFn (m.toMultiset.toList.get ∘ σ))[i.val]? =
              w[i.val]? := by rw [h]
          rw [List.getElem?_ofFn, dif_pos i.isLt] at hsome
          have hw2 : w[i.val]? =
              some (w.get ⟨i.val, by rw [hwlen]; exact i.isLt⟩) :=
            List.getElem?_eq_getElem _
          rw [hw2] at hsome
          exact Option.some.inj hsome
        · intro h
          have hfun : (fun i : Fin m.toMultiset.toList.length =>
                m.toMultiset.toList.get (σ i)) =
              (fun i : Fin m.toMultiset.toList.length =>
                w.get ⟨i.val, by rw [hwlen]; exact i.isLt⟩) := funext h
          have heq : List.ofFn (m.toMultiset.toList.get ∘ σ) =
              List.ofFn (fun i : Fin m.toMultiset.toList.length =>
                w.get ⟨i.val, by rw [hwlen]; exact i.isLt⟩) :=
            congrArg List.ofFn hfun
          rw [heq]
          apply List.ext_getElem
          · simp [List.length_ofFn, hwlen]
          · intro n h1 h2
            simp [List.getElem_ofFn]
      have h1 : (Finset.univ.filter (fun σ : Equiv.Perm (Fin m.toMultiset.toList.length) =>
            List.ofFn (m.toMultiset.toList.get ∘ σ) = w)).card =
          Nat.card {σ : Equiv.Perm (Fin m.toMultiset.toList.length) //
            ∀ i, m.toMultiset.toList.get (σ i) =
              w.get ⟨i.val, by rw [hwlen]; exact i.isLt⟩} := by
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype,
          Finset.filter_congr (fun σ _ => hge σ)]
      rw [h1]
      have h2 : Nat.card {σ : Equiv.Perm (Fin m.toMultiset.toList.length) //
            ∀ i, m.toMultiset.toList.get (σ i) =
              w.get ⟨i.val, by rw [hwlen]; exact i.isLt⟩} =
          Nat.card {τ : Equiv.Perm (Fin m.toMultiset.toList.length) //
            ∀ i, w.get ⟨(τ i).val, by
                rw [hwlen]; exact (τ i).isLt⟩ =
              m.toMultiset.toList.get i} := by
        apply Nat.card_congr
        refine ⟨fun σ => ⟨σ.1.symm, ?_⟩, fun τ => ⟨τ.1.symm, ?_⟩, fun σ => ?_,
          fun τ => ?_⟩
        · intro i
          have h := σ.2 (σ.1.symm i)
          rw [Equiv.apply_symm_apply] at h
          exact h.symm
        · intro i
          have h := τ.2 (τ.1.symm i)
          rw [Equiv.apply_symm_apply] at h
          exact h.symm
        · simp
        · simp
      rw [h2]
      have hmapw : Finset.univ.val.map (fun i : Fin m.toMultiset.toList.length =>
            w.get ⟨i.val, by rw [hwlen]; exact i.isLt⟩) = m.toMultiset := by
        have h1' : Finset.univ.val.map (fun i : Fin m.toMultiset.toList.length =>
              w.get ⟨i.val, by rw [hwlen]; exact i.isLt⟩) = (w : Multiset I) := by
          have hfun_eq : (fun i : Fin m.toMultiset.toList.length =>
                w.get ⟨i.val, by rw [hwlen]; exact i.isLt⟩) =
              w.get ∘ (finCongr hwlen).symm := by
            funext i
            congr 1
          rw [hfun_eq, ← Multiset.map_map]
          have hunivcast : Finset.univ.val.map (finCongr hwlen).symm =
              (Finset.univ : Finset (Fin w.length)).val := by
            have hval : (Finset.univ.map (finCongr hwlen).symm.toEmbedding).val =
                Finset.univ.val.map (finCongr hwlen).symm := Finset.map_val _ _
            rw [← hval, Finset.univ_map_equiv_to_embedding]
          rw [hunivcast]
          exact huniv w
        rw [h1']
        rw [← Multiset.coe_toList (s := m.toMultiset)]
        exact Multiset.coe_eq_coe.mpr hw
      have hmapl : Finset.univ.val.map m.toMultiset.toList.get = m.toMultiset := by
        rw [huniv, Multiset.coe_toList]
      exact Nat.card_subtype_equiv_of_map_univ_eq hmapl hmapw
    have hsum := Finset.card_eq_sum_card_fiberwise (s := Finset.univ)
      (t := m.toMultiset.toList.permutations.toFinset)
      (f := fun σ : Equiv.Perm (Fin m.toMultiset.toList.length) =>
        List.ofFn (m.toMultiset.toList.get ∘ σ))
      (by
        intro σ _
        dsimp only
        have hperm : List.Perm (List.ofFn (m.toMultiset.toList.get ∘ σ))
            (List.ofFn m.toMultiset.toList.get) :=
          Equiv.Perm.ofFn_comp_perm σ _
        rw [List.ofFn_get] at hperm
        exact Finset.mem_coe.mpr (List.mem_toFinset.mpr
          (List.mem_permutations.mpr hperm)))
    rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin] at hsum
    rw [Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul] at hsum
    have hprod : (∏ y ∈ m.toMultiset.toFinset, (m.toMultiset.count y).factorial) =
        (m.prod fun _ n => n.factorial) := by
      have htoFinset : m.toMultiset.toFinset = m.support := by
        ext y
        simp [Multiset.mem_toFinset, Finsupp.mem_toMultiset]
      rw [htoFinset]
      show (∏ y ∈ m.support, (m.toMultiset.count y).factorial) =
        ∏ y ∈ m.support, (m y).factorial
      congr 1
      ext y
      rw [Finsupp.count_toMultiset]
    rw [hprod] at hsum
    exact hsum.symm
  -- Assemble: unfold the coefficient, every word term equals the sorted term.
  unfold descendantBulkCoefficient
  dsimp only
  by_cases hodd : ∃ i ∈ m.support, odd i = true ∧ 1 < m i
  · exfalso
    obtain ⟨i, hi, hio, hf⟩ := hodd
    exact (not_le.mpr hf) (hm i hi hio)
  · simp only [hodd, ite_false]
    have hcountP : m.toMultiset.toList.countP odd = m.toMultiset.countP (fun i => odd i = true) := by
      conv_rhs => rw [← Multiset.coe_toList (s := m.toMultiset)]
      rw [Multiset.coe_countP]
      apply List.countP_congr
      intro a _
      simp
    have hterm : ∀ w ∈ m.toMultiset.toList.permutations.toFinset,
        ((-1 : ℚ) ^ (m.toMultiset.toList.countP odd *
            (m.toMultiset.toList.countP odd - 1) / 2 +
          ((w.tails.map fun tail =>
            match tail with
            | [] => 0
            | i :: rest => if odd i then rest.countP (fun j => odd j && decide (j < i))
                else 0).sum))) • C w =
          ((-1 : ℚ) ^ (m.toMultiset.countP (fun i => odd i = true) * (m.toMultiset.countP (fun i => odd i = true) - 1) / 2)) •
            C (m.toMultiset.sort (· ≤ ·)) := by
      intro w hw
      rw [List.mem_toFinset, List.mem_permutations] at hw
      have hsw := hsort w []
      simp only [List.nil_append] at hsw
      have hsort_eq : (↑w : Multiset I).sort (· ≤ ·) = m.toMultiset.sort (· ≤ ·) := by
        apply List.Perm.eq_of_pairwise' (Multiset.pairwise_sort _ _)
          (Multiset.pairwise_sort _ _)
        have h1 : List.Perm ((↑w : Multiset I).sort (· ≤ ·)) w := by
          rw [← Multiset.coe_eq_coe]
          exact Multiset.sort_eq _ _
        have h2 : List.Perm (m.toMultiset.sort (· ≤ ·)) m.toMultiset.toList := by
          rw [← Multiset.coe_eq_coe, Multiset.sort_eq, Multiset.coe_toList]
        exact h1.trans (hw.trans h2.symm)
      rw [hcountP, hsw, hsort_eq, smul_smul, ← pow_add]
      have hpow : ((-1 : ℚ) ^ (m.toMultiset.countP (fun i => odd i = true) * (m.toMultiset.countP (fun i => odd i = true) - 1) / 2 +
            ((w.tails.map fun tail =>
              match tail with
              | [] => 0
              | i :: rest => if odd i then rest.countP (fun j => odd j && decide (j < i))
                  else 0).sum) +
          ((w.tails.map fun tail =>
              match tail with
              | [] => 0
              | i :: rest => if odd i then rest.countP (fun j => odd j && decide (j < i))
                  else 0).sum))) =
          (-1 : ℚ) ^ (m.toMultiset.countP (fun i => odd i = true) * (m.toMultiset.countP (fun i => odd i = true) - 1) / 2) := by
        rw [show m.toMultiset.countP (fun i => odd i = true) * (m.toMultiset.countP (fun i => odd i = true) - 1) / 2 +
              ((w.tails.map fun tail =>
                match tail with
                | [] => 0
                | i :: rest => if odd i then rest.countP (fun j => odd j && decide (j < i))
                    else 0).sum) +
            ((w.tails.map fun tail =>
                match tail with
                | [] => 0
                | i :: rest => if odd i then rest.countP (fun j => odd j && decide (j < i))
                    else 0).sum) =
            (m.toMultiset.countP (fun i => odd i = true) * (m.toMultiset.countP (fun i => odd i = true) - 1) / 2) +
              2 * ((w.tails.map fun tail =>
                match tail with
                | [] => 0
                | i :: rest => if odd i then rest.countP (fun j => odd j && decide (j < i))
                    else 0).sum) by ring, pow_add, pow_mul]
        simp
      rw [hpow]
    trans (((m.toMultiset.toList.length).factorial : ℚ))⁻¹ •
      (∑ _w ∈ m.toMultiset.toList.permutations.toFinset,
        ((-1 : ℚ) ^ (m.toMultiset.countP (fun i => odd i = true) *
            (m.toMultiset.countP (fun i => odd i = true) - 1) / 2)) •
          C (m.toMultiset.sort (· ≤ ·)))
    · congr 1
      exact Finset.sum_congr rfl hterm
    ·
      have hcardQ : ((m.toMultiset.toList.permutations.toFinset).card : ℚ) *
            (m.prod fun _ n => (n.factorial : ℚ)) =
          ((m.toMultiset.toList.length).factorial : ℚ) := by
        exact_mod_cast hcard
      have hne1 : (m.prod fun _ n => (n.factorial : ℚ)) ≠ 0 := by
        simp only [Finsupp.prod, Finset.prod_ne_zero_iff]
        intro a _
        exact_mod_cast Nat.factorial_ne_zero _
      have hne2 : ((m.toMultiset.toList.length).factorial : ℚ) ≠ 0 := by
        exact_mod_cast Nat.factorial_ne_zero _
      have hne3 : ((m.toMultiset.toList.permutations.toFinset).card : ℚ) ≠ 0 := by
        have hmem : m.toMultiset.toList ∈ m.toMultiset.toList.permutations.toFinset := by
          rw [List.mem_toFinset, List.mem_permutations]
        exact_mod_cast (Finset.card_pos.mpr ⟨_, hmem⟩).ne'
      have hscalar : ((m.toMultiset.toList.length).factorial : ℚ)⁻¹ *
            ((m.toMultiset.toList.permutations.toFinset).card : ℚ) =
          ((m.prod fun _ n => (n.factorial : ℚ)))⁻¹ := by
        rw [← hcardQ, mul_inv_rev, mul_assoc, inv_mul_cancel₀ hne3, mul_one]
      rw [Finset.sum_const, ← Nat.cast_smul_eq_nsmul (R := ℚ), smul_smul, smul_smul,
        smul_smul, hscalar]

end HodgeAtoms
