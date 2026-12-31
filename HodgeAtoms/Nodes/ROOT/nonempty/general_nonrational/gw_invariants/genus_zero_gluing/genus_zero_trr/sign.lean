module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.Order.Group.Basic
import HodgeAtoms.Blueprint.Attr

public section

namespace HodgeAtoms

/-- The reindexing of positions when the tuple `(a, b, c, γ_1, …, γ_s)` is reordered as
`(a, γ_I, b, c, γ_J)`, where `I ⊆ {1, …, s}`, `J` is its complement and the elements of
`I` and `J` keep their original order: position `0` stays (`a`), the next `|I|` positions map to
the `γ_i` with `i ∈ I`, the following two positions map to `b` and `c` (positions `1` and `2`), and
the remaining positions map to the `γ_j` with `j ∈ J`. Used to compute the Koszul sign of the
reordering of homogeneous insertions in the genus-zero recursion relation. -/
def trrReorder {s : ℕ} (I : Finset (Fin s)) : Fin (s + 3) → Fin (s + 3) := fun p ↦
  if h0 : p.val = 0 then ⟨0, Nat.succ_pos _⟩
  else if hi : p.val ≤ I.card then
    ⟨3 + (I.orderEmbOfFin rfl ⟨p.val - 1, by omega⟩).val, by
      have hlt := (I.orderEmbOfFin rfl ⟨p.val - 1, by omega⟩).isLt
      have _hs : I.card ≤ s := by simpa using Finset.card_le_univ I
      omega⟩
  else if hb : p.val = I.card + 1 then ⟨1, by omega⟩
  else if hc : p.val = I.card + 2 then ⟨2, by omega⟩
  else
    ⟨3 + (Iᶜ.orderEmbOfFin rfl ⟨p.val - (I.card + 3), by
        have _hJ : Iᶜ.card = s - I.card := by rw [Finset.card_compl, Fintype.card_fin]
        omega⟩).val, by
      have hlt := (Iᶜ.orderEmbOfFin rfl ⟨p.val - (I.card + 3), by
        have _hJ : Iᶜ.card = s - I.card := by rw [Finset.card_compl, Fintype.card_fin]
        omega⟩).isLt
      have _hJ : Iᶜ.card = s - I.card := by rw [Finset.card_compl, Fintype.card_fin]
      omega⟩

/-- The weights of the reordered tuple `(a, b, c, γ_1, …, γ_s)`: `a` has weight `0`, `b` has weight
`db`, `c` has weight `dc` and `γ_i` has weight `d i`, all seen in `ℤ`. -/
def trrWeight {s : ℕ} (db dc : ℕ) (d : Fin s → ℕ) : Fin (s + 3) → ℤ := fun p ↦
  if h0 : p.val = 0 then 0
  else if h1 : p.val = 1 then (db : ℤ)
  else if h2 : p.val = 2 then (dc : ℤ)
  else (d ⟨p.val - 3, by omega⟩ : ℤ)

theorem trrReorder_zero {s : ℕ} (I : Finset (Fin s)) :
    trrReorder I ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
  unfold trrReorder
  exact dite_eq_left rfl

theorem trrReorder_Iblock {s : ℕ} (I : Finset (Fin s)) {p : Fin (s + 3)}
    (h1 : 1 ≤ p.val) (h2 : p.val ≤ I.card) :
    trrReorder I p = ⟨3 + (I.orderEmbOfFin rfl ⟨p.val - 1, by omega⟩).val, by
      have hlt := (I.orderEmbOfFin rfl ⟨p.val - 1, by omega⟩).isLt
      have _hs : I.card ≤ s := by simpa using Finset.card_le_univ I
      omega⟩ := by
  unfold trrReorder
  split_ifs <;> first | rfl | omega

theorem trrReorder_b {s : ℕ} (I : Finset (Fin s)) {p : Fin (s + 3)} (h : p.val = I.card + 1) :
    trrReorder I p = ⟨1, by omega⟩ := by
  unfold trrReorder
  split_ifs <;> first | rfl | omega

theorem trrReorder_c {s : ℕ} (I : Finset (Fin s)) {p : Fin (s + 3)} (h : p.val = I.card + 2) :
    trrReorder I p = ⟨2, by omega⟩ := by
  unfold trrReorder
  split_ifs <;> first | rfl | omega

theorem trrReorder_Jblock {s : ℕ} (I : Finset (Fin s)) {p : Fin (s + 3)} (h : I.card + 3 ≤ p.val) :
    trrReorder I p = ⟨3 + (Iᶜ.orderEmbOfFin rfl ⟨p.val - (I.card + 3), by
        have _hJ : Iᶜ.card = s - I.card := by rw [Finset.card_compl, Fintype.card_fin]
        omega⟩).val, by
      have hlt := (Iᶜ.orderEmbOfFin rfl ⟨p.val - (I.card + 3), by
        have _hJ : Iᶜ.card = s - I.card := by rw [Finset.card_compl, Fintype.card_fin]
        omega⟩).isLt
      have _hJ : Iᶜ.card = s - I.card := by rw [Finset.card_compl, Fintype.card_fin]
      omega⟩ := by
  unfold trrReorder
  split_ifs <;> first | rfl | omega

theorem trrWeight_zero {s : ℕ} (db dc : ℕ) (d : Fin s → ℕ) :
    trrWeight db dc d ⟨0, by omega⟩ = 0 := by
  simp [trrWeight]

theorem trrWeight_one {s : ℕ} (db dc : ℕ) (d : Fin s → ℕ) :
    trrWeight db dc d ⟨1, by omega⟩ = (db : ℤ) := by
  simp [trrWeight]

theorem trrWeight_ge {s : ℕ} (db dc : ℕ) (d : Fin s → ℕ) {p : Fin (s + 3)} (h : 3 ≤ p.val) :
    trrWeight db dc d p = (d ⟨p.val - 3, by omega⟩ : ℤ) := by
  unfold trrWeight
  split_ifs <;> first | rfl | omega

end HodgeAtoms

namespace HodgeAtoms

/-- Congruence of a finite sum term by term, modulo a fixed modulus. -/
theorem sum_modEq_of_mem {ι : Type*} [DecidableEq ι] (t : Finset ι) {a b : ι → ℕ} (n : ℕ)
    (h : ∀ i ∈ t, a i ≡ b i [MOD n]) :
    ∑ i ∈ t, a i ≡ ∑ i ∈ t, b i [MOD n] := by
  induction t using Finset.induction with
  | empty => exact Nat.ModEq.refl _
  | insert x u hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx]
    exact (h x (Finset.mem_insert_self _ _)).add
      (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

/-- A sum of natural numbers is congruent, mod 2, to the number of its odd terms. -/
theorem sum_nat_mod_two {ι : Type*} [DecidableEq ι] (t : Finset ι) (d : ι → ℕ) :
    ∑ i ∈ t, d i ≡ (t.filter fun i => Odd (d i)).card [MOD 2] := by
  induction t using Finset.induction with
  | empty => exact Nat.ModEq.refl _
  | insert x u hx ih =>
    rw [Finset.sum_insert hx]
    by_cases hd : Odd (d x)
    · have h1 : d x ≡ 1 [MOD 2] := by
        obtain ⟨k, hk⟩ := hd
        unfold Nat.ModEq; omega
      have hnot : x ∉ u.filter fun i => Odd (d i) := by
        intro hmem
        have hxu : x ∈ u := (Finset.mem_filter.mp hmem).1
        exact hx hxu
      rw [Finset.filter_insert, ite_eq_left hd, Finset.card_insert_of_notMem hnot]
      exact (h1.add ih).trans (by unfold Nat.ModEq; omega)
    · have h0 : d x ≡ 0 [MOD 2] := by
        unfold Nat.ModEq
        rcases Nat.even_or_odd (d x) with he | ho
        · obtain ⟨k, hk⟩ := he
          omega
        · exact absurd ho hd
      rw [Finset.filter_insert, ite_eq_right hd]
      exact (h0.add ih).trans (by unfold Nat.ModEq; omega)

/-- The sum of the two parity indicators of `db` and `dc` is congruent, mod 2, to `db + dc`. -/
theorem ite_odd_add_ite_odd_mod_two (db dc : ℕ) :
    (if Odd db then (1 : ℕ) else 0) + (if Odd dc then 1 else 0) ≡ db + dc [MOD 2] := by
  by_cases hb : Odd db
  · by_cases hcd : Odd dc
    · rw [ite_eq_left hb, ite_eq_left hcd]
      obtain ⟨k, hk⟩ := hb; obtain ⟨l, hl⟩ := hcd
      unfold Nat.ModEq; omega
    · rw [ite_eq_left hb, ite_eq_right hcd]
      obtain ⟨k, hk⟩ := hb; obtain ⟨l, hl⟩ := (Nat.even_or_odd dc).resolve_right hcd
      unfold Nat.ModEq; omega
  · by_cases hcd : Odd dc
    · rw [ite_eq_right hb, ite_eq_left hcd]
      obtain ⟨k, hk⟩ := (Nat.even_or_odd db).resolve_right hb; obtain ⟨l, hl⟩ := hcd
      unfold Nat.ModEq; omega
    · rw [ite_eq_right hb, ite_eq_right hcd]
      obtain ⟨k, hk⟩ := (Nat.even_or_odd db).resolve_right hb
      obtain ⟨l, hl⟩ := (Nat.even_or_odd dc).resolve_right hcd
      unfold Nat.ModEq; omega

/-- The exponent of the Koszul sign of the reordering `(a, b, c, γ_1, …, γ_s) ↦ (a, γ_I, b, c, γ_J)`
is congruent, mod 2, to the number of inversions of odd weight it creates. -/
theorem node_exp_modEq {s : ℕ} (db dc : ℕ) (d : Fin s → ℕ) (I : Finset (Fin s)) :
    ∑ i ∈ I, d i * (db + dc + ∑ j ∈ Iᶜ.filter (fun j => j < i), d j) ≡
      ∑ i ∈ I, (if Odd (d i) then (if Odd db then 1 else 0) + (if Odd dc then 1 else 0) +
        ((Iᶜ.filter fun j => j < i).filter fun j => Odd (d j)).card else 0) [MOD 2] := by
  classical
  refine sum_modEq_of_mem I 2 (fun i _hi => ?_)
  by_cases hdi : Odd (d i)
  · rw [ite_eq_left hdi]
    have hdi1 : d i ≡ 1 [MOD 2] := by
      obtain ⟨k, hk⟩ := hdi
      unfold Nat.ModEq; omega
    have hT := sum_nat_mod_two (Iᶜ.filter fun j => j < i) d
    have hadd : db + dc + ∑ j ∈ Iᶜ.filter (fun j => j < i), d j ≡
        db + dc + ((Iᶜ.filter fun j => j < i).filter fun j => Odd (d j)).card [MOD 2] :=
      (Nat.ModEq.refl _).add hT
    have hmul := hdi1.mul hadd
    refine hmul.trans ?_
    rw [one_mul]
    exact (ite_odd_add_ite_odd_mod_two db dc).symm.add (Nat.ModEq.refl _)
  · rw [ite_eq_right hdi]
    have h0 : d i ≡ 0 [MOD 2] := by
      unfold Nat.ModEq
      rcases Nat.even_or_odd (d i) with he | ho
      · obtain ⟨k, hk⟩ := he
        omega
      · exact absurd ho hdi
    exact (h0.mul (Nat.ModEq.refl _)).trans (by unfold Nat.ModEq; omega)

end HodgeAtoms

namespace HodgeAtoms

/-- The sign `(-1)^x` depends only on `x` mod 2. -/
theorem neg_one_zpow_eq_of_modEq {x y : ℕ} (h : x ≡ y [MOD 2]) : (-1 : ℤ) ^ x = (-1 : ℤ) ^ y := by
  apply neg_one_pow_congr
  by_cases hx : Even x
  · by_cases hy : Even y
    · exact ⟨fun _ => hy, fun _ => hx⟩
    · obtain ⟨a, ha⟩ := hx
      obtain ⟨b, hb⟩ := (Nat.even_or_odd y).resolve_left hy
      unfold Nat.ModEq at h; omega
  · by_cases hy : Even y
    · obtain ⟨a, ha⟩ := hy
      obtain ⟨b, hb⟩ := (Nat.even_or_odd x).resolve_left hx
      unfold Nat.ModEq at h; omega
    · exact ⟨fun hxE => absurd hxE hx, fun hyE => absurd hyE hy⟩

section Blocks

variable {s : ℕ} (cI : ℕ) (hc : cI ≤ s)

/-- Positions `1, …, cI` of the reordered tuple (the `I`-block). -/
def iBlock : Finset (Fin (s + 3)) :=
  Finset.univ.filter fun p => 1 ≤ p.val ∧ p.val ≤ cI

/-- Positions `cI + 3, …, s + 2` of the reordered tuple (the `J`-block). -/
def jBlock : Finset (Fin (s + 3)) :=
  Finset.univ.filter fun p => cI + 3 ≤ p.val

theorem union_eq_blocks {M : Type*} [AddCommMonoid M] {f : Fin (s + 3) → M} :
    ∑ p : Fin (s + 3), f p =
      f ⟨0, by omega⟩ + ∑ p ∈ iBlock cI, f p + f ⟨cI + 1, by omega⟩ +
        f ⟨cI + 2, by omega⟩ + ∑ p ∈ jBlock cI, f p := by
  classical
  have h0v : (⟨0, by omega⟩ : Fin (s + 3)).val = 0 := rfl
  have h1v : (⟨cI + 1, by omega⟩ : Fin (s + 3)).val = cI + 1 := rfl
  have h2v : (⟨cI + 2, by omega⟩ : Fin (s + 3)).val = cI + 2 := rfl
  have memI : ∀ p : Fin (s + 3), p ∈ iBlock cI ↔ 1 ≤ p.val ∧ p.val ≤ cI :=
    fun p => Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))
  have memJ : ∀ p : Fin (s + 3), p ∈ jBlock cI ↔ cI + 3 ≤ p.val :=
    fun p => Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))
  have huniv : (Finset.univ : Finset (Fin (s + 3))) =
      insert ⟨0, by omega⟩ (iBlock cI ∪
        insert ⟨cI + 1, by omega⟩ (insert ⟨cI + 2, by omega⟩ (jBlock cI))) := by
    ext p
    simp only [Finset.mem_insert, Finset.mem_union, memI, memJ]
    constructor
    · intro _
      by_cases h0 : p.val = 0
      · exact Or.inl (Fin.ext (show p.val = 0 by omega))
      · by_cases hI : p.val ≤ cI
        · exact Or.inr (Or.inl ⟨by omega, hI⟩)
        · by_cases h1 : p.val = cI + 1
          · exact Or.inr (Or.inr (Or.inl (Fin.ext (show p.val = cI + 1 by omega))))
          · by_cases h2 : p.val = cI + 2
            · exact Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext (show p.val = cI + 2 by omega)))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (by omega))))
    · intro _; exact Finset.mem_univ _
  rw [huniv]
  have nd0 : (⟨0, by omega⟩ : Fin (s + 3)) ∉
      iBlock cI ∪ insert ⟨cI + 1, by omega⟩
        (insert ⟨cI + 2, by omega⟩ (jBlock cI)) := by
    rintro h
    rw [Finset.mem_union] at h
    cases h with
    | inl hI =>
      rw [memI] at hI
      rw [h0v] at hI
      omega
    | inr h1 =>
      rw [Finset.mem_insert] at h1
      cases h1 with
      | inl e =>
        have hv := congrArg Fin.val e
        rw [h0v, h1v] at hv
        omega
      | inr h2 =>
        rw [Finset.mem_insert] at h2
        cases h2 with
        | inl e =>
          have hv := congrArg Fin.val e
          rw [h0v, h2v] at hv
          omega
        | inr hJ =>
          rw [memJ, h0v] at hJ
          omega
  rw [Finset.sum_insert nd0]
  have hdisjI : Disjoint (iBlock cI)
      (insert (⟨cI + 1, by omega⟩ : Fin (s + 3)) ((insert (⟨cI + 2, by omega⟩ : Fin (s + 3)) (jBlock cI)))) := by
    rw [Finset.disjoint_left]
    intro p hp hrest
    rw [memI] at hp
    rw [Finset.mem_insert, Finset.mem_insert, memJ] at hrest
    rcases hrest with e | e | hJ
    · have hv := congrArg Fin.val e
      rw [h1v] at hv
      omega
    · have hv := congrArg Fin.val e
      rw [h2v] at hv
      omega
    · omega
  rw [Finset.sum_union hdisjI]
  have nb1 : (⟨cI + 1, by omega⟩ : Fin (s + 3)) ∉
      insert (⟨cI + 2, by omega⟩ : Fin (s + 3)) (jBlock cI) := by
    rintro h
    rw [Finset.mem_insert, memJ] at h
    rcases h with e | hJ
    · have hv := congrArg Fin.val e
      rw [h1v, h2v] at hv
      omega
    · rw [h1v] at hJ
      omega
  rw [Finset.sum_insert nb1]
  have nb2 : (⟨cI + 2, by omega⟩ : Fin (s + 3)) ∉ jBlock cI := by
    rw [memJ, h2v]; omega
  rw [Finset.sum_insert nb2]
  abel

end Blocks

end HodgeAtoms

namespace HodgeAtoms

section Reindex

variable {s : ℕ} (cI : ℕ)

theorem iBlock_eq_image (hc : cI ≤ s) :
    iBlock cI =
      (Finset.univ : Finset (Fin cI)).image (fun k => (⟨k.val + 1, by omega⟩ : Fin (s + 3))) := by
  classical
  ext p
  constructor
  · rintro h
    unfold iBlock at h
    rw [Finset.mem_filter] at h
    obtain ⟨_, h1, h2⟩ := h
    rw [Finset.mem_image]
    refine ⟨⟨p.val - 1, by omega⟩, Finset.mem_univ _, ?_⟩
    ext
    show p.val - 1 + 1 = p.val
    omega
  · rintro h
    rw [Finset.mem_image] at h
    obtain ⟨k, _, hk⟩ := h
    rw [← hk]
    unfold iBlock
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, by show 1 ≤ k.val + 1; omega, by show k.val + 1 ≤ cI; omega⟩

theorem sum_iBlock (hc : cI ≤ s) {M : Type*} [AddCommMonoid M] (f : Fin (s + 3) → M) :
    ∑ p ∈ iBlock cI, f p = ∑ k : Fin cI, f (⟨k.val + 1, by omega⟩ : Fin (s + 3)) := by
  classical
  rw [iBlock_eq_image cI hc, Finset.sum_image]
  intro k _ l _ h
  exact Fin.ext (by
    have hv := congrArg Fin.val h
    have hv' : k.val + 1 = l.val + 1 := hv
    omega)

/-- The `J`-block of positions is the image of `Fin (s - cI)` under `l ↦ ⟨cI + 3 + l⟩`. -/
theorem jBlock_eq_image (hc : cI ≤ s) :
    jBlock cI =
      (Finset.univ : Finset (Fin (s - cI))).image
        (fun l => (⟨cI + 3 + l.val, by omega⟩ : Fin (s + 3))) := by
  classical
  ext p
  constructor
  · rintro h
    unfold jBlock at h
    rw [Finset.mem_filter] at h
    obtain ⟨_, h3⟩ := h
    rw [Finset.mem_image]
    refine ⟨⟨p.val - (cI + 3), by omega⟩, Finset.mem_univ _, ?_⟩
    ext
    show cI + 3 + (p.val - (cI + 3)) = p.val
    omega
  · rintro h
    rw [Finset.mem_image] at h
    obtain ⟨l, _, hk⟩ := h
    rw [← hk]
    unfold jBlock
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, by show cI + 3 ≤ cI + 3 + l.val; omega⟩

theorem sum_jBlock (hc : cI ≤ s) {M : Type*} [AddCommMonoid M] (f : Fin (s + 3) → M) :
    ∑ p ∈ jBlock cI, f p = ∑ l : Fin (s - cI), f (⟨cI + 3 + l.val, by omega⟩ : Fin (s + 3)) := by
  classical
  rw [jBlock_eq_image cI hc, Finset.sum_image]
  intro l _ l' _ h
  exact Fin.ext (by
    have hv := congrArg Fin.val h
    have hv' : cI + 3 + l.val = cI + 3 + l'.val := hv
    omega)

end Reindex

end HodgeAtoms

namespace HodgeAtoms

section KoszulSign

variable {s : ℕ} (db dc : ℕ) (d : Fin s → ℕ) (I : Finset (Fin s))

/-- The indicator of an odd-weight inversion pair for the reordered tuple
`(a, γ_I, b, c, γ_J)`, i.e. one summand of the exponent in `bulkKoszulSign`. -/
def inversionInd (a b : Fin (s + 3)) : ℕ :=
  if a < b ∧ Odd (trrWeight db dc d (trrReorder I a)) ∧
      Odd (trrWeight db dc d (trrReorder I b)) ∧
      trrReorder I b < trrReorder I a then 1 else 0

theorem bulkKoszulSign_reorder :
    bulkKoszulSign (trrWeight db dc d) (trrReorder I) =
      (-1) ^ (∑ a : Fin (s + 3), ∑ b : Fin (s + 3), inversionInd db dc d I a b) := by
  unfold bulkKoszulSign
  rfl

theorem inversionInd_zero_left :
    inversionInd db dc d I ⟨0, by omega⟩ b = 0 := by
  unfold inversionInd
  rw [trrReorder_zero, trrWeight_zero]
  have hnotodd : ¬ Odd (0 : ℤ) := by
    rintro ⟨k, hk⟩; omega
  simp [hnotodd]

theorem sum_inversionInd_fst_zero :
    ∑ b : Fin (s + 3), inversionInd db dc d I ⟨0, by omega⟩ b = 0 := by
  apply Finset.sum_eq_zero
  intro b _
  exact inversionInd_zero_left db dc d I

end KoszulSign

end HodgeAtoms

namespace HodgeAtoms

section KoszulZero

variable {s : ℕ} (db dc : ℕ) (d : Fin s → ℕ) (I : Finset (Fin s))

private theorem card_le_s {t : ℕ} (J : Finset (Fin t)) : J.card ≤ t := by
  have h := Finset.card_le_univ J
  rw [Fintype.card_fin] at h
  exact h

private theorem mem_compl_card {t : ℕ} (J : Finset (Fin t)) : Jᶜ.card = t - J.card := by
  rw [Finset.card_compl, Fintype.card_fin]

theorem jIndex_lt {t : ℕ} (J : Finset (Fin t)) {a b : Fin (t + 3)}
    (ha : J.card + 3 ≤ a.val) (hb : J.card + 3 ≤ b.val) (h : a.val < b.val) :
    (⟨a.val - (J.card + 3), by
      have hJ2 := mem_compl_card J
      omega⟩ : Fin Jᶜ.card) <
      ⟨b.val - (J.card + 3), by
        have hJ2 := mem_compl_card J
        omega⟩ := by
  rw [Fin.lt_def]
  show a.val - (J.card + 3) < b.val - (J.card + 3)
  omega

/-- The reordering is monotone on the `J`-block. -/
theorem trrReorder_mono_jBlock {a b : Fin (s + 3)} (ha : I.card + 3 ≤ a.val)
    (hb : I.card + 3 ≤ b.val) (h : a.val ≤ b.val) :
    trrReorder I a ≤ trrReorder I b := by
  rw [trrReorder_Jblock I ha, trrReorder_Jblock I hb, Fin.le_def]
  show 3 + (Iᶜ.orderEmbOfFin rfl ⟨a.val - (I.card + 3), by
        have hJ2 := mem_compl_card I
        omega⟩).val ≤
    3 + (Iᶜ.orderEmbOfFin rfl ⟨b.val - (I.card + 3), by
        have hJ2 := mem_compl_card I
        omega⟩).val
  rcases lt_or_eq_of_le h with hlt | heq
  · have hl := jIndex_lt I ha hb hlt
    have hm := (Iᶜ.orderEmbOfFin rfl).strictMono hl
    rw [Fin.lt_def] at hm
    omega
  · have hval : b.val = a.val := by omega
    have hne :
        (⟨b.val - (I.card + 3), by
          have hJ2 := mem_compl_card I
          omega⟩ : Fin Iᶜ.card) =
          ⟨a.val - (I.card + 3), by
            have hJ2 := mem_compl_card I
            omega⟩ :=
      Fin.ext (by show b.val - (I.card + 3) = a.val - (I.card + 3); omega)
    rw [hne]

theorem sum_inversionInd_bPos_zero :
    ∑ b : Fin (s + 3),
        inversionInd db dc d I
          (⟨I.card + 1, by have h := card_le_s (t := s) I; omega⟩ : Fin (s + 3)) b = 0 := by
  have h1v : (⟨I.card + 1, by have h := card_le_s (t := s) I; omega⟩ : Fin (s + 3)).val =
      I.card + 1 := rfl
  apply Finset.sum_eq_zero
  intro b _
  unfold inversionInd
  rw [ite_eq_right]
  rintro ⟨hab, _, _, hbl⟩
  rw [Fin.lt_def, h1v] at hab
  rw [trrReorder_b I h1v] at hbl
  by_cases hc2 : b.val = I.card + 2
  · rw [trrReorder_c I hc2] at hbl
    rw [Fin.lt_def] at hbl
    have h3 : (2 : ℕ) < 1 := hbl
    omega
  · by_cases hJ : I.card + 3 ≤ b.val
    · rw [trrReorder_Jblock I hJ] at hbl
      rw [Fin.lt_def] at hbl
      have h3 : 3 + (Iᶜ.orderEmbOfFin rfl ⟨b.val - (I.card + 3), by
          have hJ2 := mem_compl_card (t := s) I
          omega⟩).val < (1 : ℕ) := hbl
      omega
    · omega

theorem sum_inversionInd_cPos_zero :
    ∑ b : Fin (s + 3),
        inversionInd db dc d I
          (⟨I.card + 2, by have h := card_le_s (t := s) I; omega⟩ : Fin (s + 3)) b = 0 := by
  have h2v : (⟨I.card + 2, by have h := card_le_s (t := s) I; omega⟩ : Fin (s + 3)).val =
      I.card + 2 := rfl
  apply Finset.sum_eq_zero
  intro b _
  unfold inversionInd
  rw [ite_eq_right]
  rintro ⟨hab, _, _, hbl⟩
  rw [Fin.lt_def, h2v] at hab
  rw [trrReorder_c I h2v] at hbl
  have hJ : I.card + 3 ≤ b.val := by omega
  rw [trrReorder_Jblock I hJ] at hbl
  rw [Fin.lt_def] at hbl
  have h3 : 3 + (Iᶜ.orderEmbOfFin rfl ⟨b.val - (I.card + 3), by
      have hJ2 := mem_compl_card (t := s) I
      omega⟩).val < (2 : ℕ) := hbl
  omega

theorem sum_inversionInd_jBlock_zero {a : Fin (s + 3)} (ha : I.card + 3 ≤ a.val) :
    ∑ b : Fin (s + 3), inversionInd db dc d I a b = 0 := by
  apply Finset.sum_eq_zero
  intro b _
  unfold inversionInd
  rw [ite_eq_right]
  rintro ⟨hab, _, _, hbl⟩
  rw [Fin.lt_def] at hab
  have hbJ : I.card + 3 ≤ b.val := by omega
  exact absurd hbl (not_lt.mpr (trrReorder_mono_jBlock I ha hbJ (le_of_lt hab)))

end KoszulZero

end HodgeAtoms

namespace HodgeAtoms

section InnerEval

variable {s : ℕ} (db dc : ℕ) (d : Fin s → ℕ) (I : Finset (Fin s))

private theorem wt_Iblock_eq (k : Fin (I.card)) :
    trrWeight db dc d (trrReorder I
      (⟨k.val + 1, by have h := card_le_s (t := s) I; omega⟩ : Fin (s + 3))) =
      (d (I.orderEmbOfFin rfl k) : ℤ) := by
  have ha1 : 1 ≤
      (⟨k.val + 1, by have h := card_le_s (t := s) I; omega⟩ : Fin (s + 3)).val := by
    show 1 ≤ k.val + 1
    omega
  have ha2 : (⟨k.val + 1, by have h := card_le_s (t := s) I; omega⟩ : Fin (s + 3)).val ≤
      I.card := by
    show k.val + 1 ≤ I.card
    have := k.isLt
    omega
  rw [trrReorder_Iblock I ha1 ha2]
  show trrWeight db dc d ⟨3 + (I.orderEmbOfFin rfl k).val, by
        have h := card_le_s (t := s) I
        omega⟩ = (d (I.orderEmbOfFin rfl k) : ℤ)
  have hik : ⟨(⟨3 + (I.orderEmbOfFin rfl k).val, by
        have h := card_le_s (t := s) I
        omega⟩ : Fin (s + 3)).val - 3, by
      have h := card_le_s (t := s) I
      omega⟩ = I.orderEmbOfFin rfl k := by
    apply Fin.ext
    show (3 + (I.orderEmbOfFin rfl k).val) - 3 = (I.orderEmbOfFin rfl k).val
    omega
  rw [show trrWeight db dc d ⟨3 + (I.orderEmbOfFin rfl k).val, by
        have h := card_le_s (t := s) I
        omega⟩ =
      ((d ⟨(⟨3 + (I.orderEmbOfFin rfl k).val, by
            have h := card_le_s (t := s) I
            omega⟩ : Fin (s + 3)).val - 3, by
          have h := card_le_s (t := s) I
          omega⟩ : ℕ) : ℤ) from trrWeight_ge db dc d
    (p := (⟨3 + (I.orderEmbOfFin rfl k).val, by
      have h := card_le_s (t := s) I
      omega⟩ : Fin (s + 3)))
    (by
      show 3 ≤ 3 + (I.orderEmbOfFin rfl k).val
      omega)]
  rw [hik]

end InnerEval

end HodgeAtoms

namespace HodgeAtoms

section InnerEval2

variable {s : ℕ} (db dc : ℕ) (d : Fin s → ℕ) (I : Finset (Fin s))

/-- The index in `Fin Iᶜ.card` of the `l`-th element of the complement. -/
def jOfL (l : Fin (s - I.card)) : Fin (Iᶜ.card) :=
  ⟨l.val, by
    have hJ2 := mem_compl_card (t := s) I
    omega⟩

/-- Weight at a `J`-block position. -/
theorem wt_jBlock_eq (l : Fin (s - I.card)) :
    trrWeight db dc d (trrReorder I
      (⟨I.card + 3 + l.val, by
        have h := card_le_s (t := s) I
        have hi := l.isLt
        omega⟩ : Fin (s + 3))) =
      (d ((Iᶜ.orderEmbOfFin rfl) (jOfL (s := s) (I := I) l)) : ℤ) := by
  have hbJ : I.card + 3 ≤
      (⟨I.card + 3 + l.val, by
        have h := card_le_s (t := s) I
        have hi := l.isLt
        omega⟩ : Fin (s + 3)).val := by
    show I.card + 3 ≤ I.card + 3 + l.val
    omega
  rw [trrReorder_Jblock I hbJ]
  have hidx : (⟨(⟨I.card + 3 + l.val, by
        have h := card_le_s (t := s) I
        have hi := l.isLt
        omega⟩ : Fin (s + 3)).val - (I.card + 3), by
      have hJ2 := mem_compl_card (t := s) I
      omega⟩ : Fin (Iᶜ.card)) = jOfL (s := s) (I := I) l := by
    apply Fin.ext
    show (I.card + 3 + l.val) - (I.card + 3) = l.val
    omega
  simp only [hidx]
  show trrWeight db dc d ⟨3 + (Iᶜ.orderEmbOfFin rfl (jOfL (s := s) (I := I) l)).val, by
        have h := card_le_s (t := s) I
        have hi := l.isLt
        omega⟩ = (d (Iᶜ.orderEmbOfFin rfl (jOfL (s := s) (I := I) l)) : ℤ)
  have hx := (Iᶜ.orderEmbOfFin rfl (jOfL (s := s) (I := I) l)).isLt
  have hik : ⟨(⟨3 + (Iᶜ.orderEmbOfFin rfl (jOfL (s := s) (I := I) l)).val, by
        have h := card_le_s (t := s) I
        have hi := l.isLt
        omega⟩ : Fin (s + 3)).val - 3, by
      have h := card_le_s (t := s) I
      have hc := card_le_s (t := s) Iᶜ
      omega⟩ = Iᶜ.orderEmbOfFin rfl (jOfL (s := s) (I := I) l) := by
    apply Fin.ext
    show (3 + (Iᶜ.orderEmbOfFin rfl (jOfL (s := s) (I := I) l)).val) - 3 =
      (Iᶜ.orderEmbOfFin rfl (jOfL (s := s) (I := I) l)).val
    omega
  rw [show trrWeight db dc d ⟨3 + (Iᶜ.orderEmbOfFin rfl (jOfL (s := s) (I := I) l)).val, by
        have h := card_le_s (t := s) I
        have hi := l.isLt
        omega⟩ =
      ((d ⟨(⟨3 + (Iᶜ.orderEmbOfFin rfl (jOfL (s := s) (I := I) l)).val, by
            have h := card_le_s (t := s) I
            have hi := l.isLt
            omega⟩ : Fin (s + 3)).val - 3, by
        have hJ2 := mem_compl_card (t := s) I
        omega⟩ : ℕ) : ℤ) from
    trrWeight_ge db dc d
      (p := (⟨3 + (Iᶜ.orderEmbOfFin rfl (jOfL (s := s) (I := I) l)).val, by
        have h := card_le_s (t := s) I
        have hi := l.isLt
        omega⟩ : Fin (s + 3)))
      (by
        show 3 ≤ 3 + (Iᶜ.orderEmbOfFin rfl (jOfL (s := s) (I := I) l)).val
        omega)]
  rw [hik]

end InnerEval2

end HodgeAtoms

namespace HodgeAtoms

section InnerEval3

variable {s : ℕ} (db dc : ℕ) (d : Fin s → ℕ) (I : Finset (Fin s))

theorem inversionInd_jBlock_eq (k : Fin (I.card)) (l : Fin (s - I.card)) :
    inversionInd db dc d I
      (⟨k.val + 1, by have h := card_le_s (t := s) I; omega⟩ : Fin (s + 3))
      (⟨I.card + 3 + l.val, by
        have h := card_le_s (t := s) I
        have hi := l.isLt
        omega⟩ : Fin (s + 3)) =
      (if Odd (d (I.orderEmbOfFin rfl k)) ∧
          Odd (d (Iᶜ.orderEmbOfFin rfl (jOfL (s := s) (I := I) l))) ∧
            (Iᶜ.orderEmbOfFin rfl (jOfL (s := s) (I := I) l)) <
              I.orderEmbOfFin rfl k
        then 1 else 0) := by
  classical
  have ha1 : 1 ≤ (⟨k.val + 1, by have h := card_le_s (t := s) I; omega⟩ : Fin (s + 3)).val := by
    show 1 ≤ k.val + 1
    omega
  have ha2 : (⟨k.val + 1, by have h := card_le_s (t := s) I; omega⟩ : Fin (s + 3)).val ≤
      I.card := by
    show k.val + 1 ≤ I.card
    have := k.isLt
    omega
  have hbJ : I.card + 3 ≤ (⟨I.card + 3 + l.val, by
        have h := card_le_s (t := s) I
        have hi := l.isLt
        omega⟩ : Fin (s + 3)).val := by
    show I.card + 3 ≤ I.card + 3 + l.val
    omega
  have hab : (⟨k.val + 1, by have h := card_le_s (t := s) I; omega⟩ : Fin (s + 3)) <
      ⟨I.card + 3 + l.val, by
        have h := card_le_s (t := s) I
        have hi := l.isLt
        omega⟩ := by
    rw [Fin.lt_def]
    show k.val + 1 < I.card + 3 + l.val
    have := k.isLt
    omega
  have hℓa : trrReorder I
        (⟨k.val + 1, by have h := card_le_s (t := s) I; omega⟩ : Fin (s + 3)) =
        ⟨3 + (I.orderEmbOfFin rfl k).val, by
          have h := card_le_s (t := s) I
          omega⟩ :=
    trrReorder_Iblock I ha1 ha2
  have hidx : (⟨(⟨I.card + 3 + l.val, by
        have h := card_le_s (t := s) I
        have hi := l.isLt
        omega⟩ : Fin (s + 3)).val - (I.card + 3), by
      have hJ2 := mem_compl_card (t := s) I
      omega⟩ : Fin (Iᶜ.card)) = jOfL (s := s) (I := I) l := by
    apply Fin.ext
    show (I.card + 3 + l.val) - (I.card + 3) = l.val
    omega
  have hℓb : trrReorder I
        (⟨I.card + 3 + l.val, by
          have h := card_le_s (t := s) I
          have hi := l.isLt
          omega⟩ : Fin (s + 3)) =
        ⟨3 + (Iᶜ.orderEmbOfFin rfl (jOfL (s := s) (I := I) l)).val, by
          have h := card_le_s (t := s) I
          have hi := l.isLt
          omega⟩ := by
    rw [trrReorder_Jblock I hbJ]
    simp only [hidx]
  have h3iff : (⟨3 + (Iᶜ.orderEmbOfFin rfl (jOfL (s := s) (I := I) l)).val, by
        have h := card_le_s (t := s) I
        have hi := l.isLt
        omega⟩ : Fin (s + 3)) <
      ⟨3 + (I.orderEmbOfFin rfl k).val, by
        have h := card_le_s (t := s) I
        omega⟩ ↔
        (Iᶜ.orderEmbOfFin rfl (jOfL (s := s) (I := I) l)) <
          I.orderEmbOfFin rfl k := by
    rw [Fin.lt_def, Fin.lt_def]
    show 3 + (Iᶜ.orderEmbOfFin rfl (jOfL (s := s) (I := I) l)).val <
        3 + (I.orderEmbOfFin rfl k).val ↔
      (Iᶜ.orderEmbOfFin rfl (jOfL (s := s) (I := I) l)).val <
        (I.orderEmbOfFin rfl k).val
    omega
  unfold inversionInd
  rw [wt_Iblock_eq db dc d I k, wt_jBlock_eq db dc d I l, hℓa, hℓb]
  have hcp : ((⟨k.val + 1, by have h := card_le_s (t := s) I; omega⟩ : Fin (s + 3)) <
        ⟨I.card + 3 + l.val, by
          have h := card_le_s (t := s) I
          have hi := l.isLt
          omega⟩ ∧
      Odd ((d (I.orderEmbOfFin rfl k) : ℤ)) ∧
      Odd ((d (Iᶜ.orderEmbOfFin rfl (jOfL (s := s) (I := I) l)) : ℤ)) ∧
      (⟨3 + (Iᶜ.orderEmbOfFin rfl (jOfL (s := s) (I := I) l)).val, by
          have h := card_le_s (t := s) I
          have hi := l.isLt
          omega⟩ : Fin (s + 3)) <
        ⟨3 + (I.orderEmbOfFin rfl k).val, by
          have h := card_le_s (t := s) I
          omega⟩) ↔
      Odd (d (I.orderEmbOfFin rfl k)) ∧
        Odd (d (Iᶜ.orderEmbOfFin rfl (jOfL (s := s) (I := I) l))) ∧
          (Iᶜ.orderEmbOfFin rfl (jOfL (s := s) (I := I) l)) < I.orderEmbOfFin rfl k := by
    refine ⟨fun ⟨_, h1, h2, h3⟩ => ⟨(Int.odd_natCast _).mp h1, (Int.odd_natCast _).mp h2, h3iff.mp h3⟩,
      fun ⟨h1, h2, h3⟩ =>
        ⟨hab, (Int.odd_natCast _).mpr h1, (Int.odd_natCast _).mpr h2, h3iff.mpr h3⟩⟩
  exact if_congr hcp rfl rfl

end InnerEval3

end HodgeAtoms

namespace HodgeAtoms

section PosEval

variable {s : ℕ} (db dc : ℕ) (d : Fin s → ℕ) (I : Finset (Fin s))

private theorem apos (k : Fin I.card) :
    1 ≤ (⟨k.val + 1, by have h := card_le_s (t := s) I; omega⟩ : Fin (s + 3)).val := by
  show 1 ≤ k.val + 1
  omega

private theorem apos_le (k : Fin I.card) :
    (⟨k.val + 1, by have h := card_le_s (t := s) I; omega⟩ : Fin (s + 3)).val ≤ I.card := by
  show k.val + 1 ≤ I.card
  have := k.isLt
  omega

theorem inversionInd_of_not_lt {a b : Fin (s + 3)} (h : ¬ a < b) :
    inversionInd db dc d I a b = 0 := by
  unfold inversionInd
  apply ite_eq_right
  rintro ⟨h1, -, -, -⟩
  exact h h1

theorem inversionInd_of_not_inv {a b : Fin (s + 3)} (h : ¬ trrReorder I b < trrReorder I a) :
    inversionInd db dc d I a b = 0 := by
  unfold inversionInd
  apply ite_eq_right
  rintro ⟨-, -, -, h4⟩
  exact h h4

/-- Within the `I`-block, reordering moves elements in increasing order, so no inversions. -/
theorem inversionInd_iBlock_eq_zero (k k' : Fin (I.card)) :
    inversionInd db dc d I
      (⟨k.val + 1, by have h := card_le_s (t := s) I; omega⟩ : Fin (s + 3))
      (⟨k'.val + 1, by have h := card_le_s (t := s) I; omega⟩ : Fin (s + 3)) = 0 := by
  by_cases h : (⟨k.val + 1, by have h := card_le_s (t := s) I; omega⟩ : Fin (s + 3)) <
      ⟨k'.val + 1, by have h := card_le_s (t := s) I; omega⟩
  · refine inversionInd_of_not_inv db dc d I ?_
    have hℓa : trrReorder I
          (⟨k.val + 1, by have h := card_le_s (t := s) I; omega⟩ : Fin (s + 3)) =
          ⟨3 + (I.orderEmbOfFin rfl k).val, by
            have h := card_le_s (t := s) I
            omega⟩ :=
      trrReorder_Iblock I (apos I k) (apos_le I k)
    have hℓb : trrReorder I
          (⟨k'.val + 1, by have h := card_le_s (t := s) I; omega⟩ : Fin (s + 3)) =
          ⟨3 + (I.orderEmbOfFin rfl k').val, by
            have h := card_le_s (t := s) I
            omega⟩ :=
      trrReorder_Iblock I (apos I k') (apos_le I k')
    rw [hℓa, hℓb, Fin.lt_def]
    show ¬ 3 + (I.orderEmbOfFin rfl k').val < 3 + (I.orderEmbOfFin rfl k).val
    have hkk : k.val < k'.val := by
      have hv : (⟨k.val + 1, by have h := card_le_s (t := s) I; omega⟩ : Fin (s + 3)).val <
          (⟨k'.val + 1, by have h := card_le_s (t := s) I; omega⟩ : Fin (s + 3)).val :=
        (Fin.lt_def).mp h
      have hv1 : (⟨k.val + 1, by have h := card_le_s (t := s) I; omega⟩ : Fin (s + 3)).val =
          k.val + 1 := rfl
      have hv2 : (⟨k'.val + 1, by have h := card_le_s (t := s) I; omega⟩ : Fin (s + 3)).val =
          k'.val + 1 := rfl
      rw [hv1, hv2] at hv
      omega
    have hm := (I.orderEmbOfFin rfl).strictMono (Fin.lt_def.mpr hkk)
    rw [Fin.lt_def] at hm
    omega
  · exact inversionInd_of_not_lt db dc d I h

/-- The contribution of the `b` (i.e. `⟨I.card + 1⟩`) slot. -/
theorem inversionInd_bPos_eq (k : Fin (I.card)) :
    inversionInd db dc d I
      (⟨k.val + 1, by have h := card_le_s (t := s) I; omega⟩ : Fin (s + 3))
      (⟨I.card + 1, by have h := card_le_s (t := s) I; omega⟩ : Fin (s + 3)) =
      if Odd (d (I.orderEmbOfFin rfl k)) ∧ Odd ((db : ℤ)) then 1 else 0 := by
  classical
  unfold inversionInd
  have hb : (⟨I.card + 1, by have h := card_le_s (t := s) I; omega⟩ : Fin (s + 3)).val = I.card + 1 := rfl
  have hℓa : trrReorder I
        (⟨k.val + 1, by have h := card_le_s (t := s) I; omega⟩ : Fin (s + 3)) =
        ⟨3 + (I.orderEmbOfFin rfl k).val, by
          have h := card_le_s (t := s) I
          omega⟩ :=
    trrReorder_Iblock I (apos I k) (apos_le I k)
  rw [wt_Iblock_eq db dc d I k, hℓa, trrReorder_b I hb]
  have hab : (⟨k.val + 1, by have h := card_le_s (t := s) I; omega⟩ : Fin (s + 3)) <
      ⟨I.card + 1, by omega⟩ := by
    rw [Fin.lt_def]
    show k.val + 1 < I.card + 1
    have := k.isLt
    omega
  have hinv : (⟨1, by omega⟩ : Fin (s + 3)) <
      ⟨3 + (I.orderEmbOfFin rfl k).val, by
        have hlt := (I.orderEmbOfFin rfl k).isLt
        have h := card_le_s (t := s) I
        omega⟩ := by
    rw [Fin.lt_def]
    show 1 < 3 + (I.orderEmbOfFin rfl k).val
    omega
  have hcp : ((⟨k.val + 1, by have h := card_le_s (t := s) I; omega⟩ : Fin (s + 3)) <
        ⟨I.card + 1, by omega⟩ ∧
      Odd ((d (I.orderEmbOfFin rfl k) : ℤ)) ∧
      Odd ((db : ℤ)) ∧
      (⟨1, by omega⟩ : Fin (s + 3)) <
        ⟨3 + (I.orderEmbOfFin rfl k).val, by
          have hlt := (I.orderEmbOfFin rfl k).isLt
          have h := card_le_s (t := s) I
          omega⟩) ↔
      Odd (d (I.orderEmbOfFin rfl k)) ∧ Odd ((db : ℤ)) := by
    refine ⟨fun ⟨_, h1, h2, _⟩ => ⟨(Int.odd_natCast _).mp h1, h2⟩,
      fun ⟨h1, h2⟩ => ⟨hab, (Int.odd_natCast _).mpr h1, h2, hinv⟩⟩
  exact if_congr hcp rfl rfl

/-- The contribution of the `c` (i.e. `⟨I.card + 2⟩`) slot. -/
theorem inversionInd_cPos_eq (k : Fin (I.card)) :
    inversionInd db dc d I
      (⟨k.val + 1, by have h := card_le_s (t := s) I; omega⟩ : Fin (s + 3))
      (⟨I.card + 2, by have h := card_le_s (t := s) I; omega⟩ : Fin (s + 3)) =
      if Odd (d (I.orderEmbOfFin rfl k)) ∧ Odd ((dc : ℤ)) then 1 else 0 := by
  classical
  unfold inversionInd
  have hb : (⟨I.card + 2, by have h := card_le_s (t := s) I; omega⟩ : Fin (s + 3)).val = I.card + 2 := rfl
  have hℓa : trrReorder I
        (⟨k.val + 1, by have h := card_le_s (t := s) I; omega⟩ : Fin (s + 3)) =
        ⟨3 + (I.orderEmbOfFin rfl k).val, by
          have h := card_le_s (t := s) I
          omega⟩ :=
    trrReorder_Iblock I (apos I k) (apos_le I k)
  rw [wt_Iblock_eq db dc d I k, hℓa, trrReorder_c I hb]
  have hab : (⟨k.val + 1, by have h := card_le_s (t := s) I; omega⟩ : Fin (s + 3)) <
      ⟨I.card + 2, by omega⟩ := by
    rw [Fin.lt_def]
    show k.val + 1 < I.card + 2
    have := k.isLt
    omega
  have hinv : (⟨2, by omega⟩ : Fin (s + 3)) <
      ⟨3 + (I.orderEmbOfFin rfl k).val, by
        have hlt := (I.orderEmbOfFin rfl k).isLt
        have h := card_le_s (t := s) I
        omega⟩ := by
    rw [Fin.lt_def]
    show 2 < 3 + (I.orderEmbOfFin rfl k).val
    omega
  have hcp : ((⟨k.val + 1, by have h := card_le_s (t := s) I; omega⟩ : Fin (s + 3)) <
        ⟨I.card + 2, by omega⟩ ∧
      Odd ((d (I.orderEmbOfFin rfl k) : ℤ)) ∧
      Odd ((dc : ℤ)) ∧
      (⟨2, by omega⟩ : Fin (s + 3)) <
        ⟨3 + (I.orderEmbOfFin rfl k).val, by
          have hlt := (I.orderEmbOfFin rfl k).isLt
          have h := card_le_s (t := s) I
          omega⟩) ↔
      Odd (d (I.orderEmbOfFin rfl k)) ∧ Odd ((dc : ℤ)) := by
    refine ⟨fun ⟨_, h1, h2, _⟩ => ⟨(Int.odd_natCast _).mp h1, h2⟩,
      fun ⟨h1, h2⟩ => ⟨hab, (Int.odd_natCast _).mpr h1, h2, hinv⟩⟩
  exact if_congr hcp rfl rfl

end PosEval

end HodgeAtoms

namespace HodgeAtoms

section Final

variable {s : ℕ} (db dc : ℕ) (d : Fin s → ℕ) (I : Finset (Fin s))

/-- The `J`-block count: the `l` with `e_J l < i` and `Odd (d (e_J l))` are in bijection with the
odd-weight elements of `Iᶜ` below `i`. -/
theorem card_filter_jOfL (k : Fin (I.card)) :
    (Finset.univ.filter fun l : Fin (s - I.card) =>
        Odd (d (Iᶜ.orderEmbOfFin rfl (jOfL (s := s) (I := I) l))) ∧
          (Iᶜ.orderEmbOfFin rfl (jOfL (s := s) (I := I) l)) < I.orderEmbOfFin rfl k).card =
      ((Iᶜ.filter fun j => j < I.orderEmbOfFin rfl k).filter fun j => Odd (d j)).card := by
  classical
  refine Finset.card_bij (fun l _ => Iᶜ.orderEmbOfFin rfl (jOfL (s := s) (I := I) l)) ?_ ?_ ?_
  · intro l hl
    rw [Finset.mem_filter] at hl
    obtain ⟨_, hodd, hlt⟩ := hl
    rw [Finset.mem_filter, Finset.mem_filter]
    exact ⟨⟨Finset.orderEmbOfFin_mem Iᶜ rfl _, hlt⟩, hodd⟩
  · intro l1 _ l2 _ h
    have h1 : jOfL (s := s) (I := I) l1 = jOfL (s := s) (I := I) l2 :=
      (Iᶜ.orderEmbOfFin rfl).injective h
    have hv := congrArg Fin.val h1
    exact Fin.ext hv
  · intro j hj
    rw [Finset.mem_filter, Finset.mem_filter] at hj
    obtain ⟨⟨hjI, hjlt⟩, hjodd⟩ := hj
    have himg : j ∈ Finset.image (Iᶜ.orderEmbOfFin rfl) Finset.univ := by
      rw [Finset.image_orderEmbOfFin_univ]
      exact hjI
    rw [Finset.mem_image] at himg
    obtain ⟨m, _, hm⟩ := himg
    have hmcard : m.val < Iᶜ.card := m.isLt
    have hJ2 := mem_compl_card (t := s) I
    let l : Fin (s - I.card) := ⟨m.val, by omega⟩
    have hjj : jOfL (s := s) (I := I) l = m := Fin.ext rfl
    refine ⟨l, ?_, ?_⟩
    · rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_, ?_⟩
      · rw [hjj, hm]; exact hjodd
      · rw [hjj, hm]; exact hjlt
    · show Iᶜ.orderEmbOfFin rfl (jOfL (s := s) (I := I) l) = j
      rw [hjj, hm]

/-- The inner sum over the `b` argument, for `a` in the `I`-block: the parity contribution of
`d (I.orderEmbOfFin rfl k)`. -/
theorem inner_inversionInd (k : Fin (I.card)) :
    ∑ b : Fin (s + 3), inversionInd db dc d I
        (⟨k.val + 1, by have h := card_le_s (t := s) I; omega⟩ : Fin (s + 3)) b =
      (if Odd (d (I.orderEmbOfFin rfl k)) then
        (if Odd db then 1 else 0) + (if Odd dc then 1 else 0) +
          ((Iᶜ.filter fun j => j < I.orderEmbOfFin rfl k).filter fun j => Odd (d j)).card
      else 0) := by
  classical
  by_cases hdi : Odd (d (I.orderEmbOfFin rfl k))
  · have h0 : inversionInd db dc d I
          (⟨k.val + 1, by have h := card_le_s (t := s) I; omega⟩ : Fin (s + 3))
          ⟨0, by omega⟩ = 0 :=
      inversionInd_of_not_lt db dc d I (by
        rw [Fin.lt_def]
        show ¬ k.val + 1 < 0
        omega)
    have hiBlk : ∑ p ∈ iBlock I.card, inversionInd db dc d I
          (⟨k.val + 1, by have h := card_le_s (t := s) I; omega⟩ : Fin (s + 3)) p = 0 := by
      rw [sum_iBlock (cI := I.card) (card_le_s (t := s) I)]
      exact Finset.sum_eq_zero (fun k' _ => inversionInd_iBlock_eq_zero db dc d I k k')
    have hbp : inversionInd db dc d I
          (⟨k.val + 1, by have h := card_le_s (t := s) I; omega⟩ : Fin (s + 3))
          ⟨I.card + 1, by have h := card_le_s (t := s) I; omega⟩ =
        if Odd db then 1 else 0 := by
      rw [inversionInd_bPos_eq db dc d I k]
      have e : (Odd (d (I.orderEmbOfFin rfl k)) ∧ Odd ((db : ℤ))) ↔ Odd db :=
        (and_iff_right hdi).trans (Int.odd_natCast _)
      rw [if_congr e rfl rfl]
    have hcp : inversionInd db dc d I
          (⟨k.val + 1, by have h := card_le_s (t := s) I; omega⟩ : Fin (s + 3))
          ⟨I.card + 2, by have h := card_le_s (t := s) I; omega⟩ =
        if Odd dc then 1 else 0 := by
      rw [inversionInd_cPos_eq db dc d I k]
      have e : (Odd (d (I.orderEmbOfFin rfl k)) ∧ Odd ((dc : ℤ))) ↔ Odd dc :=
        (and_iff_right hdi).trans (Int.odd_natCast _)
      rw [if_congr e rfl rfl]
    have hjBlk : ∑ p ∈ jBlock I.card, inversionInd db dc d I
          (⟨k.val + 1, by have h := card_le_s (t := s) I; omega⟩ : Fin (s + 3)) p =
        ((Iᶜ.filter fun j => j < I.orderEmbOfFin rfl k).filter fun j => Odd (d j)).card := by
      rw [sum_jBlock (cI := I.card) (card_le_s (t := s) I)]
      rw [Finset.sum_congr rfl (fun l _ => inversionInd_jBlock_eq db dc d I k l)]
      have hfact : ∀ l : Fin (s - I.card),
          (if Odd (d (I.orderEmbOfFin rfl k)) ∧
              Odd (d (Iᶜ.orderEmbOfFin rfl (jOfL (s := s) (I := I) l))) ∧
                (Iᶜ.orderEmbOfFin rfl (jOfL (s := s) (I := I) l)) < I.orderEmbOfFin rfl k
            then (1:ℕ) else 0) =
          if Odd (d (Iᶜ.orderEmbOfFin rfl (jOfL (s := s) (I := I) l))) ∧
              (Iᶜ.orderEmbOfFin rfl (jOfL (s := s) (I := I) l)) < I.orderEmbOfFin rfl k
            then 1 else 0 := by
        intro l
        have hiff : (Odd (d (I.orderEmbOfFin rfl k)) ∧
              Odd (d (Iᶜ.orderEmbOfFin rfl (jOfL (s := s) (I := I) l))) ∧
                (Iᶜ.orderEmbOfFin rfl (jOfL (s := s) (I := I) l)) < I.orderEmbOfFin rfl k) ↔
            (Odd (d (Iᶜ.orderEmbOfFin rfl (jOfL (s := s) (I := I) l))) ∧
                (Iᶜ.orderEmbOfFin rfl (jOfL (s := s) (I := I) l)) < I.orderEmbOfFin rfl k) :=
          ⟨fun ⟨_, hb, hc⟩ => ⟨hb, hc⟩, fun ⟨hb, hc⟩ => ⟨hdi, hb, hc⟩⟩
        exact if_congr hiff rfl rfl
      rw [Finset.sum_congr rfl (fun l _ => hfact l)]
      rw [Finset.sum_boole]
      exact card_filter_jOfL d I k
    rw [union_eq_blocks (cI := I.card) (hc := card_le_s (t := s) I)]
    show inversionInd db dc d I
        (⟨k.val + 1, by have h := card_le_s (t := s) I; omega⟩ : Fin (s + 3))
        ⟨0, by omega⟩ +
        (∑ p ∈ iBlock I.card, inversionInd db dc d I
          (⟨k.val + 1, by have h := card_le_s (t := s) I; omega⟩ : Fin (s + 3)) p) +
        inversionInd db dc d I
          (⟨k.val + 1, by have h := card_le_s (t := s) I; omega⟩ : Fin (s + 3))
          ⟨I.card + 1, by have h := card_le_s (t := s) I; omega⟩ +
        inversionInd db dc d I
          (⟨k.val + 1, by have h := card_le_s (t := s) I; omega⟩ : Fin (s + 3))
          ⟨I.card + 2, by have h := card_le_s (t := s) I; omega⟩ +
        (∑ p ∈ jBlock I.card, inversionInd db dc d I
          (⟨k.val + 1, by have h := card_le_s (t := s) I; omega⟩ : Fin (s + 3)) p) =
      if Odd (d (I.orderEmbOfFin rfl k)) then
        (if Odd db then 1 else 0) + (if Odd dc then 1 else 0) +
          ((Iᶜ.filter fun j => j < I.orderEmbOfFin rfl k).filter fun j => Odd (d j)).card
      else 0
    rw [h0, hiBlk, hbp, hcp, hjBlk, ite_eq_left hdi]
    simp
  · have hzero : ∀ b : Fin (s + 3), inversionInd db dc d I
        (⟨k.val + 1, by have h := card_le_s (t := s) I; omega⟩ : Fin (s + 3)) b = 0 := by
      intro b
      apply ite_eq_right
      rintro ⟨-, h1, -, -⟩
      rw [wt_Iblock_eq db dc d I k] at h1
      exact hdi ((Int.odd_natCast _).mp h1)
    rw [Finset.sum_eq_zero (fun b _ => hzero b)]
    rw [ite_eq_right hdi]

/-- The double sum over all position pairs equals the per-`I`-element parity sum. -/
theorem sum_inversionInd_eq_sum_I :
    ∑ a : Fin (s + 3), ∑ b : Fin (s + 3), inversionInd db dc d I a b =
      ∑ i ∈ I, (if Odd (d i) then (if Odd db then 1 else 0) + (if Odd dc then 1 else 0) +
        ((Iᶜ.filter fun j => j < i).filter fun j => Odd (d j)).card else 0) := by
  classical
  rw [union_eq_blocks (cI := I.card) (hc := card_le_s (t := s) I)]
  have h0 : (∑ b : Fin (s + 3), inversionInd db dc d I ⟨0, by omega⟩ b) = 0 :=
    sum_inversionInd_fst_zero db dc d I
  have hbp : (∑ b : Fin (s + 3), inversionInd db dc d I
        ⟨I.card + 1, by have h := card_le_s (t := s) I; omega⟩ b) = 0 :=
    sum_inversionInd_bPos_zero db dc d I
  have hcp : (∑ b : Fin (s + 3), inversionInd db dc d I
        ⟨I.card + 2, by have h := card_le_s (t := s) I; omega⟩ b) = 0 :=
    sum_inversionInd_cPos_zero db dc d I
  have hjB : ∑ p ∈ jBlock I.card, (∑ b : Fin (s + 3), inversionInd db dc d I p b) = 0 := by
    apply Finset.sum_eq_zero
    intro p hp
    unfold jBlock at hp
    rw [Finset.mem_filter] at hp
    exact sum_inversionInd_jBlock_zero db dc d I hp.2
  show (∑ b : Fin (s + 3), inversionInd db dc d I ⟨0, by omega⟩ b) +
      (∑ p ∈ iBlock I.card, ∑ b : Fin (s + 3), inversionInd db dc d I p b) +
      (∑ b : Fin (s + 3), inversionInd db dc d I
        ⟨I.card + 1, by have h := card_le_s (t := s) I; omega⟩ b) +
      (∑ b : Fin (s + 3), inversionInd db dc d I
        ⟨I.card + 2, by have h := card_le_s (t := s) I; omega⟩ b) +
      (∑ p ∈ jBlock I.card, ∑ b : Fin (s + 3), inversionInd db dc d I p b) =
      ∑ i ∈ I, (if Odd (d i) then (if Odd db then 1 else 0) + (if Odd dc then 1 else 0) +
        ((Iᶜ.filter fun j => j < i).filter fun j => Odd (d j)).card else 0)
  rw [h0, hbp, hcp, hjB, sum_iBlock (cI := I.card) (card_le_s (t := s) I)]
  rw [Finset.sum_congr rfl (fun k _ => inner_inversionInd db dc d I k)]
  have h1 := Finset.sum_image (s := Finset.univ) (g := I.orderEmbOfFin rfl)
    (f := fun i : Fin s => if Odd (d i) then (if Odd db then 1 else 0) + (if Odd dc then 1 else 0) +
        ((Iᶜ.filter fun j => j < i).filter fun j => Odd (d j)).card else 0)
    (fun i _ j _ h => (I.orderEmbOfFin rfl).injective h)
  rw [Finset.image_orderEmbOfFin_univ I rfl] at h1
  rw [← h1]
  simp

/-- The topological recursion relation sign: the node's exponent matches the Koszul sign of the
reordering. This is the sign half of the genus-zero TRR. -/
theorem neg_one_zpow_node_exp_eq_bulkKoszulSign :
    (-1 : ℤ) ^ (∑ i ∈ I, d i * (db + dc + ∑ j ∈ Iᶜ.filter (fun j => j < i), d j)) =
      bulkKoszulSign (trrWeight db dc d) (trrReorder I) := by
  classical
  have h1 := neg_one_zpow_eq_of_modEq (node_exp_modEq db dc d I)
  rw [h1, bulkKoszulSign_reorder db dc d I, ← sum_inversionInd_eq_sum_I db dc d I]

end Final

end HodgeAtoms
