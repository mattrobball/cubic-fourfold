module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.koszul_word
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign.api
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Sort

public section

open scoped BigOperators

namespace HodgeAtoms.QRR

/-- The Koszul sign of the permutation that reads a finite subset `I` of `{0, …, m - 1}` first
(in increasing order) and its complement second (in increasing order) is `(-1)` raised to the
number of odd inversion pairs between `I` and `Iᶜ`. -/
theorem bulkKoszulSign_subsetSplit {m : ℕ} (e : Fin m → ℤ) (I : Finset (Fin m)) :
    bulkKoszulSign e (fun p : Fin m =>
      if hp : (p : ℕ) < I.card then
        I.orderEmbOfFin rfl ⟨p, hp⟩
      else
        Iᶜ.orderEmbOfFin rfl ⟨(p : ℕ) - I.card, by
          have hc : Iᶜ.card = m - I.card := by
            rw [Finset.card_compl, Fintype.card_fin]
          omega⟩) =
    (-1 : ℤ) ^ inversionCount e I Iᶜ := by
  classical
  let τ : Fin m → Fin m := fun p =>
    if hp : (p : ℕ) < I.card then
      I.orderEmbOfFin rfl ⟨p, hp⟩
    else
      Iᶜ.orderEmbOfFin rfl ⟨(p : ℕ) - I.card, by
        have hc : Iᶜ.card = m - I.card := by
          rw [Finset.card_compl, Fintype.card_fin]
        omega⟩
  change bulkKoszulSign e τ = (-1 : ℤ) ^ inversionCount e I Iᶜ
  have hcard : I.card + Iᶜ.card = m := by
    rw [Finset.card_add_card_compl, Fintype.card_fin]
  let blocks : Fin I.card ⊕ Fin Iᶜ.card ≃ Fin m :=
    finSumFinEquiv.trans (finCongr hcard)
  have hblocks_inl : ∀ i : Fin I.card, (blocks (Sum.inl i) : ℕ) = i.val := by
    intro i
    simp [blocks, finSumFinEquiv_apply_left]
  have hblocks_inr : ∀ j : Fin Iᶜ.card, (blocks (Sum.inr j) : ℕ) = I.card + j.val := by
    intro j
    simp [blocks, finSumFinEquiv_apply_right]
  have htau_l : ∀ i : Fin I.card,
      τ (blocks (Sum.inl i)) = I.orderEmbOfFin rfl i := by
    intro i
    have hlt : (blocks (Sum.inl i) : ℕ) < I.card := by
      rw [hblocks_inl]
      exact i.isLt
    simp only [τ, dite_eq_left hlt]
    apply congrArg (I.orderEmbOfFin rfl)
    exact Fin.ext (by show (blocks (Sum.inl i) : ℕ) = i.val; exact hblocks_inl i)
  have htau_r : ∀ j : Fin Iᶜ.card,
      τ (blocks (Sum.inr j)) = Iᶜ.orderEmbOfFin rfl j := by
    intro j
    have hnot : ¬ (blocks (Sum.inr j) : ℕ) < I.card := by
      rw [hblocks_inr]
      omega
    simp only [τ, dite_eq_right hnot]
    apply congrArg (Iᶜ.orderEmbOfFin rfl)
    exact Fin.ext (by
      show (blocks (Sum.inr j) : ℕ) - I.card = j.val
      rw [hblocks_inr]
      omega)
  have hlt_inl : ∀ i i' : Fin I.card,
      blocks (Sum.inl i) < blocks (Sum.inl i') ↔ i < i' := by
    intro i i'
    constructor
    · intro h
      have h' : (blocks (Sum.inl i) : ℕ) < (blocks (Sum.inl i') : ℕ) := h
      rw [hblocks_inl, hblocks_inl] at h'
      exact h'
    · intro h
      have h' : i.val < i'.val := h
      show (blocks (Sum.inl i) : ℕ) < (blocks (Sum.inl i') : ℕ)
      rw [hblocks_inl, hblocks_inl]
      exact h'
  have hlt_inr : ∀ j j' : Fin Iᶜ.card,
      blocks (Sum.inr j) < blocks (Sum.inr j') ↔ j < j' := by
    intro j j'
    constructor
    · intro h
      have h' : (blocks (Sum.inr j) : ℕ) < (blocks (Sum.inr j') : ℕ) := h
      rw [hblocks_inr, hblocks_inr] at h'
      have : j.val < j'.val := by omega
      exact this
    · intro h
      have h' : j.val < j'.val := h
      show (blocks (Sum.inr j) : ℕ) < (blocks (Sum.inr j') : ℕ)
      rw [hblocks_inr, hblocks_inr]
      omega
  have hlt_inl_inr : ∀ (i : Fin I.card) (j : Fin Iᶜ.card),
      blocks (Sum.inl i) < blocks (Sum.inr j) := by
    intro i j
    show (blocks (Sum.inl i) : ℕ) < (blocks (Sum.inr j) : ℕ)
    rw [hblocks_inl, hblocks_inr]
    omega
  have hnot_inr_inl : ∀ (j : Fin Iᶜ.card) (i : Fin I.card),
      ¬ blocks (Sum.inr j) < blocks (Sum.inl i) := by
    intro j i h
    have h' : (blocks (Sum.inr j) : ℕ) < (blocks (Sum.inl i) : ℕ) := h
    rw [hblocks_inr, hblocks_inl] at h'
    omega
  have hInv : inversionCount e I Iᶜ =
      ∑ i : Fin I.card, ∑ j : Fin Iᶜ.card,
        if Iᶜ.orderEmbOfFin rfl j < I.orderEmbOfFin rfl i ∧
            Odd (e (I.orderEmbOfFin rfl i)) ∧
            Odd (e (Iᶜ.orderEmbOfFin rfl j)) then 1 else 0 := by
    have hsum : ∀ (J : Finset (Fin m)) (f : Fin m → ℕ),
        ∑ x ∈ J, f x = ∑ x : Fin J.card, f (J.orderEmbOfFin rfl x) := by
      intro J f
      have h := Finset.sum_map (s := (Finset.univ : Finset (Fin J.card)))
        (e := (J.orderEmbOfFin rfl).toEmbedding) (f := f)
      rw [Finset.map_orderEmbOfFin_univ J rfl] at h
      simpa using h
    rw [inversionCount_def, hsum I]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hsum Iᶜ]
  have hsum_blocks : ∀ F : Fin m → Fin m → ℕ,
      ∑ a : Fin m, ∑ b : Fin m, F a b =
        ∑ x : Fin I.card ⊕ Fin Iᶜ.card,
          ∑ y : Fin I.card ⊕ Fin Iᶜ.card, F (blocks x) (blocks y) := by
    intro F
    rw [← Equiv.sum_comp blocks (fun a : Fin m => ∑ b : Fin m, F a b)]
    refine Finset.sum_congr rfl fun x _ => ?_
    exact (Equiv.sum_comp blocks (fun b : Fin m => F (blocks x) b)).symm
  rw [HodgeAtoms.bulkKoszulSign_pow_eq, hInv]
  congr 1
  rw [hsum_blocks]
  simp only [Fintype.sum_sum_type, Finset.sum_add_distrib, htau_l, htau_r]
  have h11 : (∑ i : Fin I.card, ∑ i' : Fin I.card,
      if blocks (Sum.inl i) < blocks (Sum.inl i') ∧
          Odd (e (I.orderEmbOfFin rfl i)) ∧
          Odd (e (I.orderEmbOfFin rfl i')) ∧
          I.orderEmbOfFin rfl i' < I.orderEmbOfFin rfl i then (1 : ℕ) else 0) = 0 := by
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun i' _ => ?_
    rw [ite_eq_right]
    rintro ⟨h1, _, _, h2⟩
    have hlt1 : i < i' := (hlt_inl i i').mp h1
    have hlt2 : i' < i := (I.orderEmbOfFin rfl).lt_iff_lt.mp h2
    exact (lt_asymm hlt1 hlt2)
  have h22 : (∑ j : Fin Iᶜ.card, ∑ j' : Fin Iᶜ.card,
      if blocks (Sum.inr j) < blocks (Sum.inr j') ∧
          Odd (e (Iᶜ.orderEmbOfFin rfl j)) ∧
          Odd (e (Iᶜ.orderEmbOfFin rfl j')) ∧
          Iᶜ.orderEmbOfFin rfl j' < Iᶜ.orderEmbOfFin rfl j then (1 : ℕ) else 0) = 0 := by
    refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun j' _ => ?_
    rw [ite_eq_right]
    rintro ⟨h1, _, _, h2⟩
    have hlt1 : j < j' := (hlt_inr j j').mp h1
    have hlt2 : j' < j := (Iᶜ.orderEmbOfFin rfl).lt_iff_lt.mp h2
    exact (lt_asymm hlt1 hlt2)
  have h21 : (∑ j : Fin Iᶜ.card, ∑ i : Fin I.card,
      if blocks (Sum.inr j) < blocks (Sum.inl i) ∧
          Odd (e (Iᶜ.orderEmbOfFin rfl j)) ∧
          Odd (e (I.orderEmbOfFin rfl i)) ∧
          I.orderEmbOfFin rfl i < Iᶜ.orderEmbOfFin rfl j then (1 : ℕ) else 0) = 0 := by
    refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun i _ => ?_
    rw [ite_eq_right]
    rintro ⟨h1, _, _, _⟩
    exact hnot_inr_inl j i h1
  have h12_term : ∀ (i : Fin I.card) (j : Fin Iᶜ.card),
      (if blocks (Sum.inl i) < blocks (Sum.inr j) ∧
          Odd (e (I.orderEmbOfFin rfl i)) ∧
          Odd (e (Iᶜ.orderEmbOfFin rfl j)) ∧
          Iᶜ.orderEmbOfFin rfl j < I.orderEmbOfFin rfl i then (1 : ℕ) else 0) =
        if Iᶜ.orderEmbOfFin rfl j < I.orderEmbOfFin rfl i ∧
            Odd (e (I.orderEmbOfFin rfl i)) ∧
            Odd (e (Iᶜ.orderEmbOfFin rfl j)) then 1 else 0 := by
    intro i j
    have hiff : (blocks (Sum.inl i) < blocks (Sum.inr j) ∧
          Odd (e (I.orderEmbOfFin rfl i)) ∧
          Odd (e (Iᶜ.orderEmbOfFin rfl j)) ∧
          Iᶜ.orderEmbOfFin rfl j < I.orderEmbOfFin rfl i) ↔
        (Iᶜ.orderEmbOfFin rfl j < I.orderEmbOfFin rfl i ∧
            Odd (e (I.orderEmbOfFin rfl i)) ∧
            Odd (e (Iᶜ.orderEmbOfFin rfl j))) := by
      constructor
      · rintro ⟨_, h1, h2, h3⟩; exact ⟨h3, h1, h2⟩
      · rintro ⟨h3, h1, h2⟩; exact ⟨hlt_inl_inr i j, h1, h2, h3⟩
    by_cases hc : (Iᶜ.orderEmbOfFin rfl j < I.orderEmbOfFin rfl i ∧
        Odd (e (I.orderEmbOfFin rfl i)) ∧
        Odd (e (Iᶜ.orderEmbOfFin rfl j)))
    · rw [ite_eq_left (hiff.mpr hc), ite_eq_left hc]
    · rw [ite_eq_right (fun hp => hc (hiff.mp hp)), ite_eq_right hc]
  simp only [h11, h12_term, h21, h22, zero_add, add_zero]

/-- The permutation of positions that reads a subset `I` of `{0, …, m - 1}` first, in increasing
order, and its complement second, in increasing order. -/
noncomputable def subsetSplitPerm {m : ℕ} (I : Finset (Fin m)) : Equiv.Perm (Fin m) :=
  let hcard : I.card + Iᶜ.card = m := by
    rw [Finset.card_add_card_compl, Fintype.card_fin]
  let e₁ : Fin m ≃ Fin I.card ⊕ Fin Iᶜ.card :=
    (finCongr hcard).symm.trans finSumFinEquiv.symm
  let e₂ : Fin I.card ⊕ Fin Iᶜ.card ≃ ↥I ⊕ ↥Iᶜ :=
    Equiv.sumCongr (I.orderIsoOfFin rfl).toEquiv (Iᶜ.orderIsoOfFin rfl).toEquiv
  let e₃ : ↥I ⊕ ↥Iᶜ ≃ Fin m :=
    (Equiv.sumCongr (Equiv.refl ↥I)
      (Equiv.subtypeEquivRight (fun x : Fin m => by simp))).trans
        (Equiv.sumCompl (fun x : Fin m => x ∈ I))
  e₁.trans (e₂.trans e₃)

/-- The Koszul sign of the subset-splitting permutation is `(-1)` to the number of odd inversion
pairs between the subset and its complement. -/
theorem bulkKoszulSign_subsetSplit_perm {m : ℕ} (e : Fin m → ℤ) (I : Finset (Fin m)) :
    bulkKoszulSign e (subsetSplitPerm I) = (-1 : ℤ) ^ inversionCount e I Iᶜ := by
  classical
  have hcard : I.card + Iᶜ.card = m := by
    rw [Finset.card_add_card_compl, Fintype.card_fin]
  let blocks : Fin I.card ⊕ Fin Iᶜ.card ≃ Fin m :=
    finSumFinEquiv.trans (finCongr hcard)
  have hblocks_inl : ∀ i : Fin I.card, (blocks (Sum.inl i) : ℕ) = i.val := by
    intro i
    simp [blocks, finSumFinEquiv_apply_left]
  have hblocks_inr : ∀ j : Fin Iᶜ.card, (blocks (Sum.inr j) : ℕ) = I.card + j.val := by
    intro j
    simp [blocks, finSumFinEquiv_apply_right]
  have hperm_l : ∀ i : Fin I.card,
      subsetSplitPerm I (blocks (Sum.inl i)) = I.orderEmbOfFin rfl i := by
    intro i
    simp [subsetSplitPerm, blocks, finSumFinEquiv_apply_left,
      Finset.coe_orderIsoOfFin_apply]
  have hperm_r : ∀ j : Fin Iᶜ.card,
      subsetSplitPerm I (blocks (Sum.inr j)) = Iᶜ.orderEmbOfFin rfl j := by
    intro j
    simp [subsetSplitPerm, blocks, finSumFinEquiv_apply_right,
      Finset.coe_orderIsoOfFin_apply]
  have hfun : (⇑(subsetSplitPerm I) : Fin m → Fin m) =
      (fun p : Fin m =>
        if hp : (p : ℕ) < I.card then
          I.orderEmbOfFin rfl ⟨p, hp⟩
        else
          Iᶜ.orderEmbOfFin rfl ⟨(p : ℕ) - I.card, by
            have hc : Iᶜ.card = m - I.card := by
              rw [Finset.card_compl, Fintype.card_fin]
            omega⟩) := by
    funext p
    obtain ⟨x, rfl⟩ := blocks.surjective p
    rcases x with i | j
    · have hlt : (blocks (Sum.inl i) : ℕ) < I.card := by
        rw [hblocks_inl]
        exact i.isLt
      rw [dite_eq_left hlt, hperm_l i]
      congr 1
    · have hnot : ¬ (blocks (Sum.inr j) : ℕ) < I.card := by
        rw [hblocks_inr]
        omega
      rw [dite_eq_right hnot, hperm_r j]
      congr 1
      exact Fin.ext (by
        show (j : ℕ) = (blocks (Sum.inr j) : ℕ) - I.card
        rw [hblocks_inr]
        omega)
  rw [hfun]
  exact bulkKoszulSign_subsetSplit e I

end HodgeAtoms.QRR
