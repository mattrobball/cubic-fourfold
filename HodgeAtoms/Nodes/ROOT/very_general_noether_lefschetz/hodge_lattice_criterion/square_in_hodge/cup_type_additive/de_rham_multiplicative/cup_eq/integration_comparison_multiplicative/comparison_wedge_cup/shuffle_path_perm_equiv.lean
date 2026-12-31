module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicTopology.SimplicialSet.Shuffle

public section

open CategoryTheory MonoidalCategory
open scoped Simplicial

namespace HodgeAtoms

/-- Lattice paths are shuffle permutations: for `n = p + q`, the `(p+q)`-simplices of
`Δ[p] ⊗ Δ[q]` whose coordinates at every vertex `i` sum to `i` correspond bijectively to the
permutations of `Fin (p+q)` whose inverse is strictly monotone on each of the two blocks
`Fin.castAdd` and `Fin.natAdd`, and under this correspondence the first `i` steps contain
exactly the first-coordinate values below the `i`-th first coordinate, and likewise for the
second coordinate. -/
@[blueprint "HodgeAtoms.shufflePath_perm_equiv"]
theorem shufflePath_perm_equiv {p q : ℕ} :
    ∃ e : {y : ((Δ[p] : SSet.{0}) ⊗ Δ[q]) _⦋p + q⦌ //
        ∀ i, (y.1 i).val + (y.2 i).val = i.val} ≃
      {σ : Equiv.Perm (Fin (p + q)) //
        StrictMono (σ.symm ∘ Fin.castAdd q) ∧ StrictMono (σ.symm ∘ Fin.natAdd p)},
      ∀ x : {y : ((Δ[p] : SSet.{0}) ⊗ Δ[q]) _⦋p + q⦌ //
          ∀ i, (y.1 i).val + (y.2 i).val = i.val}, ∀ i : Fin (p + q + 1),
        (∀ j : Fin p, ((e x).val.symm (Fin.castAdd q j)).val < i.val ↔
          j.val < (x.val.1 i).val) ∧
        (∀ j : Fin q, ((e x).val.symm (Fin.natAdd p j)).val < i.val ↔
          j.val < (x.val.2 i).val) := by
  -- The number of elements of `Fin m` with value `< k` is `k`, for `k ≤ m`.
  have hcardlt : ∀ {m k : ℕ}, k ≤ m →
      (Finset.univ.filter fun t : Fin m => t.val < k).card = k := by
    intro m k hk
    have e : {t : Fin m // t.val < k} ≃ Fin k :=
      ⟨fun t => ⟨t.val, t.property⟩,
       fun s => ⟨⟨s.val, s.isLt.trans_le hk⟩, s.isLt⟩,
       fun t => Subtype.ext (Fin.ext rfl),
       fun s => Fin.ext rfl⟩
    have h := Fintype.card_congr e
    rw [Fintype.card_fin] at h
    rw [← Fintype.card_subtype]
    exact h
  -- Coordinates of a path are monotone in value.
  have hmono1 : ∀ (x : {y : ((Δ[p] : SSet.{0}) ⊗ Δ[q]) _⦋p + q⦌ //
        ∀ i, (y.1 i).val + (y.2 i).val = i.val}) {i j : Fin (p + q + 1)}, i ≤ j →
      (x.val.1 i).val ≤ (x.val.1 j).val := by
    intro x i j hij
    exact SSet.stdSimplex.monotone_apply x.val.1 hij
  have hmono2 : ∀ (x : {y : ((Δ[p] : SSet.{0}) ⊗ Δ[q]) _⦋p + q⦌ //
        ∀ i, (y.1 i).val + (y.2 i).val = i.val}) {i j : Fin (p + q + 1)}, i ≤ j →
      (x.val.2 i).val ≤ (x.val.2 j).val := by
    intro x i j hij
    exact SSet.stdSimplex.monotone_apply x.val.2 hij
  -- At each step exactly one coordinate increments, by one.
  have hstep : ∀ (x : {y : ((Δ[p] : SSet.{0}) ⊗ Δ[q]) _⦋p + q⦌ //
        ∀ i, (y.1 i).val + (y.2 i).val = i.val}) (t : Fin (p + q)),
      ((x.val.1 t.succ).val = (x.val.1 t.castSucc).val + 1 ∧
        (x.val.2 t.succ).val = (x.val.2 t.castSucc).val) ∨
      ((x.val.1 t.succ).val = (x.val.1 t.castSucc).val ∧
        (x.val.2 t.succ).val = (x.val.2 t.castSucc).val + 1) := by
    intro x t
    have hle : t.castSucc ≤ t.succ := by
      show t.castSucc.val ≤ t.succ.val
      simp only [Fin.val_castSucc, Fin.val_succ]
      exact Nat.le_succ t.val
    have m1 := hmono1 x hle
    have m2 := hmono2 x hle
    have s1 := x.property t.castSucc
    have s2 := x.property t.succ
    simp only [Fin.val_castSucc, Fin.val_succ] at s1 s2
    omega
  -- The step function of a path: horizontal steps go to the first block, vertical to the second.
  let φ : {y : ((Δ[p] : SSet.{0}) ⊗ Δ[q]) _⦋p + q⦌ //
        ∀ i, (y.1 i).val + (y.2 i).val = i.val} → Fin (p + q) → Fin (p + q) :=
    fun x t =>
      if h : (x.val.1 t.succ).val = (x.val.1 t.castSucc).val + 1 then
        Fin.castAdd q ⟨(x.val.1 t.castSucc).val, by
          have hlt := (x.val.1 t.succ).isLt
          omega⟩
      else
        Fin.natAdd p ⟨(x.val.2 t.castSucc).val, by
          rcases hstep x t with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact absurd h1 h
          · have hlt := (x.val.2 t.succ).isLt
            omega⟩
  have hφA_val : ∀ (x : {y : ((Δ[p] : SSet.{0}) ⊗ Δ[q]) _⦋p + q⦌ //
        ∀ i, (y.1 i).val + (y.2 i).val = i.val}) (t : Fin (p + q)),
      (x.val.1 t.succ).val = (x.val.1 t.castSucc).val + 1 →
      (φ x t).val = (x.val.1 t.castSucc).val := by
    intro x t ht
    unfold φ
    rw [dite_eq_left ht]
    rfl
  have hφB_val : ∀ (x : {y : ((Δ[p] : SSet.{0}) ⊗ Δ[q]) _⦋p + q⦌ //
        ∀ i, (y.1 i).val + (y.2 i).val = i.val}) (t : Fin (p + q)),
      ¬(x.val.1 t.succ).val = (x.val.1 t.castSucc).val + 1 →
      (φ x t).val = p + (x.val.2 t.castSucc).val := by
    intro x t ht
    unfold φ
    rw [dite_eq_right ht]
    rfl
  -- Reading off a horizontal step from the value of `φ`.
  have hφ_cast : ∀ (x : {y : ((Δ[p] : SSet.{0}) ⊗ Δ[q]) _⦋p + q⦌ //
        ∀ i, (y.1 i).val + (y.2 i).val = i.val}) (t : Fin (p + q)) (j : Fin p),
      φ x t = Fin.castAdd q j →
      (x.val.1 t.succ).val = (x.val.1 t.castSucc).val + 1 ∧
        (x.val.1 t.castSucc).val = j.val := by
    intro x t j hEq
    rcases hstep x t with ⟨hA1, hB1⟩ | ⟨hA1, hB1⟩
    · refine ⟨hA1, ?_⟩
      have hv := congrArg Fin.val hEq
      rw [hφA_val x t hA1, Fin.val_castAdd] at hv
      exact hv
    · exfalso
      have hv := congrArg Fin.val hEq
      rw [hφB_val x t (by omega), Fin.val_castAdd] at hv
      have hj := j.isLt
      omega
  -- Reading off a vertical step from the value of `φ`.
  have hφ_nat : ∀ (x : {y : ((Δ[p] : SSet.{0}) ⊗ Δ[q]) _⦋p + q⦌ //
        ∀ i, (y.1 i).val + (y.2 i).val = i.val}) (t : Fin (p + q)) (j : Fin q),
      φ x t = Fin.natAdd p j →
      (x.val.2 t.succ).val = (x.val.2 t.castSucc).val + 1 ∧
        (x.val.2 t.castSucc).val = j.val := by
    intro x t j hEq
    rcases hstep x t with ⟨hA1, hB1⟩ | ⟨hA1, hB1⟩
    · exfalso
      have hv := congrArg Fin.val hEq
      rw [hφA_val x t hA1, Fin.val_natAdd] at hv
      have hlt := (x.val.1 t.succ).isLt
      omega
    · refine ⟨hB1, ?_⟩
      have hv := congrArg Fin.val hEq
      rw [hφB_val x t (by omega), Fin.val_natAdd] at hv
      omega
  -- The cut characterisation at a horizontal step.
  have hcharA : ∀ (x : {y : ((Δ[p] : SSet.{0}) ⊗ Δ[q]) _⦋p + q⦌ //
        ∀ i, (y.1 i).val + (y.2 i).val = i.val}) (t : Fin (p + q)),
      (x.val.1 t.succ).val = (x.val.1 t.castSucc).val + 1 →
      ∀ i : Fin (p + q + 1),
        t.val < i.val ↔ (x.val.1 t.castSucc).val < (x.val.1 i).val := by
    intro x t ht i
    constructor
    · intro hlt
      have hle := hmono1 x (i := t.succ) (j := i) (by
        show t.succ.val ≤ i.val
        simp only [Fin.val_succ]
        omega)
      omega
    · intro hlt
      by_contra hnot
      have hle := hmono1 x (i := i) (j := t.castSucc) (by
        show i.val ≤ t.castSucc.val
        simp only [Fin.val_castSucc]
        omega)
      omega
  -- The cut characterisation at a vertical step.
  have hcharB : ∀ (x : {y : ((Δ[p] : SSet.{0}) ⊗ Δ[q]) _⦋p + q⦌ //
        ∀ i, (y.1 i).val + (y.2 i).val = i.val}) (t : Fin (p + q)),
      (x.val.2 t.succ).val = (x.val.2 t.castSucc).val + 1 →
      ∀ i : Fin (p + q + 1),
        t.val < i.val ↔ (x.val.2 t.castSucc).val < (x.val.2 i).val := by
    intro x t ht i
    constructor
    · intro hlt
      have hle := hmono2 x (i := t.succ) (j := i) (by
        show t.succ.val ≤ i.val
        simp only [Fin.val_succ]
        omega)
      omega
    · intro hlt
      by_contra hnot
      have hle := hmono2 x (i := i) (j := t.castSucc) (by
        show i.val ≤ t.castSucc.val
        simp only [Fin.val_castSucc]
        omega)
      omega
  -- The step function is injective.
  have hφinj : ∀ (x : {y : ((Δ[p] : SSet.{0}) ⊗ Δ[q]) _⦋p + q⦌ //
        ∀ i, (y.1 i).val + (y.2 i).val = i.val}), Function.Injective (φ x) := by
    intro x s u hEq
    have hv := congrArg Fin.val hEq
    rcases hstep x s with ⟨hsA, hsB⟩ | ⟨hsA, hsB⟩
    · rw [hφA_val x s hsA] at hv
      rcases hstep x u with ⟨huA, huB⟩ | ⟨huA, huB⟩
      · rw [hφA_val x u huA] at hv
        rcases lt_trichotomy s.val u.val with hlt | heq | hgt
        · exfalso
          have hcut := (hcharA x s hsA u.castSucc).mp (by
            simp only [Fin.val_castSucc]
            exact hlt)
          omega
        · exact Fin.ext heq
        · exfalso
          have hcut := (hcharA x u huA s.castSucc).mp (by
            simp only [Fin.val_castSucc]
            exact hgt)
          omega
      · rw [hφB_val x u (by omega)] at hv
        exfalso
        have hlt := (x.val.1 s.succ).isLt
        omega
    · rw [hφB_val x s (by omega)] at hv
      rcases hstep x u with ⟨huA, huB⟩ | ⟨huA, huB⟩
      · rw [hφA_val x u huA] at hv
        exfalso
        have hlt := (x.val.2 s.succ).isLt
        omega
      · rw [hφB_val x u (by omega)] at hv
        rcases lt_trichotomy s.val u.val with hlt | heq | hgt
        · exfalso
          have hcut := (hcharB x s hsB u.castSucc).mp (by
            simp only [Fin.val_castSucc]
            exact hlt)
          omega
        · exact Fin.ext heq
        · exfalso
          have hcut := (hcharB x u huB s.castSucc).mp (by
            simp only [Fin.val_castSucc]
            exact hgt)
          omega
  have hφbij : ∀ (x : {y : ((Δ[p] : SSet.{0}) ⊗ Δ[q]) _⦋p + q⦌ //
        ∀ i, (y.1 i).val + (y.2 i).val = i.val}), Function.Bijective (φ x) :=
    fun x => (hφinj x).bijective_of_nat_card_le le_rfl
  -- The forward direction: a path gives a shuffle permutation with the cut property.
  have hforward : ∀ (x : {y : ((Δ[p] : SSet.{0}) ⊗ Δ[q]) _⦋p + q⦌ //
        ∀ i, (y.1 i).val + (y.2 i).val = i.val}),
      ∃ σ : {σ : Equiv.Perm (Fin (p + q)) //
          StrictMono (σ.symm ∘ Fin.castAdd q) ∧ StrictMono (σ.symm ∘ Fin.natAdd p)},
        (∀ t, σ.val t = φ x t) ∧
        ∀ i : Fin (p + q + 1),
          (∀ j : Fin p, (σ.val.symm (Fin.castAdd q j)).val < i.val ↔
            j.val < (x.val.1 i).val) ∧
          (∀ j : Fin q, (σ.val.symm (Fin.natAdd p j)).val < i.val ↔
            j.val < (x.val.2 i).val) := by
    intro x
    let Φ : Equiv.Perm (Fin (p + q)) := Equiv.ofBijective (φ x) (hφbij x)
    have hΦ : ∀ t, Φ t = φ x t := fun t => Equiv.ofBijective_apply (φ x) (hφbij x) t
    have hstrictA : StrictMono (Φ.symm ∘ Fin.castAdd q) := by
      intro j1 j2 hj
      simp only [Function.comp_apply]
      have e1 : φ x (Φ.symm (Fin.castAdd q j1)) = Fin.castAdd q j1 := by
        rw [← hΦ]
        exact Equiv.apply_symm_apply Φ _
      have e2 : φ x (Φ.symm (Fin.castAdd q j2)) = Fin.castAdd q j2 := by
        rw [← hΦ]
        exact Equiv.apply_symm_apply Φ _
      have ha1 := (hφ_cast x _ j1 e1).2
      have ha2 := (hφ_cast x _ j2 e2).2
      by_contra hnot
      have hle := hmono1 x (i := (Φ.symm (Fin.castAdd q j2)).castSucc)
        (j := (Φ.symm (Fin.castAdd q j1)).castSucc) (by
          show (Φ.symm (Fin.castAdd q j2)).castSucc.val ≤
            (Φ.symm (Fin.castAdd q j1)).castSucc.val
          simp only [Fin.val_castSucc]
          exact le_of_not_gt hnot)
      have hjv : j1.val < j2.val := hj
      omega
    have hstrictB : StrictMono (Φ.symm ∘ Fin.natAdd p) := by
      intro j1 j2 hj
      simp only [Function.comp_apply]
      have e1 : φ x (Φ.symm (Fin.natAdd p j1)) = Fin.natAdd p j1 := by
        rw [← hΦ]
        exact Equiv.apply_symm_apply Φ _
      have e2 : φ x (Φ.symm (Fin.natAdd p j2)) = Fin.natAdd p j2 := by
        rw [← hΦ]
        exact Equiv.apply_symm_apply Φ _
      have hb1 := (hφ_nat x _ j1 e1).2
      have hb2 := (hφ_nat x _ j2 e2).2
      by_contra hnot
      have hle := hmono2 x (i := (Φ.symm (Fin.natAdd p j2)).castSucc)
        (j := (Φ.symm (Fin.natAdd p j1)).castSucc) (by
          show (Φ.symm (Fin.natAdd p j2)).castSucc.val ≤
            (Φ.symm (Fin.natAdd p j1)).castSucc.val
          simp only [Fin.val_castSucc]
          exact le_of_not_gt hnot)
      have hjv : j1.val < j2.val := hj
      omega
    refine ⟨⟨Φ, hstrictA, hstrictB⟩, hΦ, ?_⟩
    intro i
    constructor
    · intro j
      have e : φ x (Φ.symm (Fin.castAdd q j)) = Fin.castAdd q j := by
        rw [← hΦ]
        exact Equiv.apply_symm_apply Φ _
      have hcast := hφ_cast x _ j e
      rw [← hcast.2]
      exact hcharA x _ hcast.1 i
    · intro j
      have e : φ x (Φ.symm (Fin.natAdd p j)) = Fin.natAdd p j := by
        rw [← hΦ]
        exact Equiv.apply_symm_apply Φ _
      have hnat := hφ_nat x _ j e
      rw [← hnat.2]
      exact hcharB x _ hnat.1 i
  -- Counting block positions below a cut: the two counts sum to the cut.
  have hsumσ : ∀ (σ : Equiv.Perm (Fin (p + q))) (i : Fin (p + q + 1)),
      (Finset.univ.filter fun j : Fin p =>
        (σ.symm (Fin.castAdd q j)).val < i.val).card +
      (Finset.univ.filter fun j : Fin q =>
        (σ.symm (Fin.natAdd p j)).val < i.val).card = i.val := by
    intro σ i
    have hci : i.val ≤ p + q := by
      have := i.isLt
      omega
    simp only [Finset.card_filter]
    have hsumtype :
        (∑ j : Fin p, if (σ.symm (Fin.castAdd q j)).val < i.val then 1 else 0) +
          (∑ j : Fin q, if (σ.symm (Fin.natAdd p j)).val < i.val then 1 else 0) =
          ∑ s : Fin p ⊕ Fin q,
            if ((finSumFinEquiv.trans σ.symm) s).val < i.val then 1 else 0 := by
      rw [Fintype.sum_sum_type]
      congr 1
    rw [hsumtype,
      Equiv.sum_comp (finSumFinEquiv.trans σ.symm)
        (fun t : Fin (p + q) => if t.val < i.val then (1 : ℕ) else 0),
      ← Finset.card_filter]
    exact hcardlt hci
  -- The backward direction: a shuffle permutation gives a path by counting below each cut.
  have hback : ∀ σ : {σ : Equiv.Perm (Fin (p + q)) //
        StrictMono (σ.symm ∘ Fin.castAdd q) ∧ StrictMono (σ.symm ∘ Fin.natAdd p)},
      ∃ x : {y : ((Δ[p] : SSet.{0}) ⊗ Δ[q]) _⦋p + q⦌ //
          ∀ i, (y.1 i).val + (y.2 i).val = i.val},
        (∀ i, (x.val.1 i).val = (Finset.univ.filter fun j : Fin p =>
          (σ.val.symm (Fin.castAdd q j)).val < i.val).card) ∧
        (∀ i, (x.val.2 i).val = (Finset.univ.filter fun j : Fin q =>
          (σ.val.symm (Fin.natAdd p j)).val < i.val).card) := by
    intro σ
    let Afun : Fin (p + q + 1) → Fin (p + 1) := fun i =>
      ⟨(Finset.univ.filter fun j : Fin p =>
        (σ.val.symm (Fin.castAdd q j)).val < i.val).card, by
        have h1 := Finset.card_le_card
          (Finset.filter_subset (fun j : Fin p =>
            (σ.val.symm (Fin.castAdd q j)).val < i.val) Finset.univ)
        simp only [Finset.card_univ, Fintype.card_fin] at h1
        omega⟩
    let Bfun : Fin (p + q + 1) → Fin (q + 1) := fun i =>
      ⟨(Finset.univ.filter fun j : Fin q =>
        (σ.val.symm (Fin.natAdd p j)).val < i.val).card, by
        have h1 := Finset.card_le_card
          (Finset.filter_subset (fun j : Fin q =>
            (σ.val.symm (Fin.natAdd p j)).val < i.val) Finset.univ)
        simp only [Finset.card_univ, Fintype.card_fin] at h1
        omega⟩
    have hAmono : Monotone Afun := by
      intro i j hij
      show (Finset.univ.filter fun k : Fin p =>
          (σ.val.symm (Fin.castAdd q k)).val < i.val).card ≤
        (Finset.univ.filter fun k : Fin p =>
          (σ.val.symm (Fin.castAdd q k)).val < j.val).card
      apply Finset.card_le_card
      intro z hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
      have hijv : i.val ≤ j.val := hij
      omega
    have hBmono : Monotone Bfun := by
      intro i j hij
      show (Finset.univ.filter fun k : Fin q =>
          (σ.val.symm (Fin.natAdd p k)).val < i.val).card ≤
        (Finset.univ.filter fun k : Fin q =>
          (σ.val.symm (Fin.natAdd p k)).val < j.val).card
      apply Finset.card_le_card
      intro z hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
      have hijv : i.val ≤ j.val := hij
      omega
    let Afin : (Δ[p] : SSet.{0}) _⦋p + q⦌ := SSet.stdSimplex.objMk ⟨Afun, hAmono⟩
    let Bfin : (Δ[q] : SSet.{0}) _⦋p + q⦌ := SSet.stdSimplex.objMk ⟨Bfun, hBmono⟩
    have hAapply : ∀ i, (Afin i).val = (Finset.univ.filter fun j : Fin p =>
        (σ.val.symm (Fin.castAdd q j)).val < i.val).card := fun i => rfl
    have hBapply : ∀ i, (Bfin i).val = (Finset.univ.filter fun j : Fin q =>
        (σ.val.symm (Fin.natAdd p j)).val < i.val).card := fun i => rfl
    refine ⟨⟨(Afin, Bfin), ?_⟩, hAapply, hBapply⟩
    intro i
    rw [hAapply i, hBapply i]
    exact hsumσ σ.val i
  -- Assemble the two directions.
  let f : {y : ((Δ[p] : SSet.{0}) ⊗ Δ[q]) _⦋p + q⦌ //
        ∀ i, (y.1 i).val + (y.2 i).val = i.val} →
      {σ : Equiv.Perm (Fin (p + q)) //
        StrictMono (σ.symm ∘ Fin.castAdd q) ∧ StrictMono (σ.symm ∘ Fin.natAdd p)} :=
    fun x => Classical.choose (hforward x)
  have hf : ∀ x, (∀ t, (f x).val t = φ x t) ∧
      ∀ i : Fin (p + q + 1),
        (∀ j : Fin p, ((f x).val.symm (Fin.castAdd q j)).val < i.val ↔
          j.val < (x.val.1 i).val) ∧
        (∀ j : Fin q, ((f x).val.symm (Fin.natAdd p j)).val < i.val ↔
          j.val < (x.val.2 i).val) :=
    fun x => Classical.choose_spec (hforward x)
  let g : {σ : Equiv.Perm (Fin (p + q)) //
        StrictMono (σ.symm ∘ Fin.castAdd q) ∧ StrictMono (σ.symm ∘ Fin.natAdd p)} →
      {y : ((Δ[p] : SSet.{0}) ⊗ Δ[q]) _⦋p + q⦌ //
        ∀ i, (y.1 i).val + (y.2 i).val = i.val} :=
    fun σ => Classical.choose (hback σ)
  have hg : ∀ σ, (∀ i, ((g σ).val.1 i).val = (Finset.univ.filter fun j : Fin p =>
        (σ.val.symm (Fin.castAdd q j)).val < i.val).card) ∧
      (∀ i, ((g σ).val.2 i).val = (Finset.univ.filter fun j : Fin q =>
        (σ.val.symm (Fin.natAdd p j)).val < i.val).card) :=
    fun σ => Classical.choose_spec (hback σ)
  have hleft : ∀ x, g (f x) = x := by
    intro x
    apply Subtype.ext
    apply Prod.ext
    · apply SSet.stdSimplex.ext
      intro i
      apply Fin.ext
      show ((g (f x)).val.1 i).val = (x.val.1 i).val
      rw [(hg (f x)).1 i]
      have hfilter : (Finset.univ.filter fun j : Fin p =>
            ((f x).val.symm (Fin.castAdd q j)).val < i.val) =
          Finset.univ.filter fun j : Fin p => j.val < (x.val.1 i).val :=
        Finset.filter_congr fun j _ => ((hf x).2 i).1 j
      rw [hfilter]
      exact hcardlt (Nat.le_of_lt_succ (x.val.1 i).isLt)
    · apply SSet.stdSimplex.ext
      intro i
      apply Fin.ext
      show ((g (f x)).val.2 i).val = (x.val.2 i).val
      rw [(hg (f x)).2 i]
      have hfilter : (Finset.univ.filter fun j : Fin q =>
            ((f x).val.symm (Fin.natAdd p j)).val < i.val) =
          Finset.univ.filter fun j : Fin q => j.val < (x.val.2 i).val :=
        Finset.filter_congr fun j _ => ((hf x).2 i).2 j
      rw [hfilter]
      exact hcardlt (Nat.le_of_lt_succ (x.val.2 i).isLt)
  have hright : ∀ σ, f (g σ) = σ := by
    intro σ
    apply Subtype.ext
    apply Equiv.ext
    intro t
    rw [(hf (g σ)).1 t]
    by_cases hlt : (σ.val t).val < p
    · set j : Fin p := ⟨(σ.val t).val, hlt⟩ with hj
      have hjv : j.val = (σ.val t).val := rfl
      have hσeq : σ.val t = Fin.castAdd q j := Fin.ext (by simp [hjv])
      have hpos : σ.val.symm (Fin.castAdd q j) = t := by
        rw [← hσeq]
        exact Equiv.symm_apply_apply _ _
      have hAcast : ((g σ).val.1 t.castSucc).val = j.val := by
        rw [(hg σ).1 t.castSucc]
        have hfilter : (Finset.univ.filter fun k : Fin p =>
              (σ.val.symm (Fin.castAdd q k)).val < t.castSucc.val) =
            Finset.univ.filter fun k : Fin p => k.val < j.val := by
          apply Finset.filter_congr
          intro k _
          simp only [Fin.val_castSucc]
          have hiff : (σ.val.symm (Fin.castAdd q k)).val < t.val ↔ k.val < j.val := by
            rw [← hpos]
            exact σ.property.1.lt_iff_lt
          exact hiff
        rw [hfilter]
        exact hcardlt j.isLt.le
      have hAsucc : ((g σ).val.1 t.succ).val = j.val + 1 := by
        rw [(hg σ).1 t.succ]
        have hfilter : (Finset.univ.filter fun k : Fin p =>
              (σ.val.symm (Fin.castAdd q k)).val < t.succ.val) =
            Finset.univ.filter fun k : Fin p => k.val < j.val + 1 := by
          apply Finset.filter_congr
          intro k _
          simp only [Fin.val_succ]
          have hiff : (σ.val.symm (Fin.castAdd q k)).val ≤ t.val ↔ k.val ≤ j.val := by
            rw [← hpos]
            exact σ.property.1.le_iff_le
          constructor
          · intro h
            have := hiff.mp (by omega)
            omega
          · intro h
            have := hiff.mpr (by omega)
            omega
        rw [hfilter]
        exact hcardlt (by
          have := j.isLt
          omega)
      apply Fin.ext
      rcases hstep (g σ) t with ⟨hA1, hB1⟩ | ⟨hA1, hB1⟩
      · rw [hφA_val _ _ hA1, hAcast]
      · exfalso
        omega
    · have hge : p ≤ (σ.val t).val := le_of_not_gt hlt
      set j : Fin q := ⟨(σ.val t).val - p, by
        have := (σ.val t).isLt
        omega⟩ with hj
      have hjv : j.val = (σ.val t).val - p := rfl
      have hσeq : σ.val t = Fin.natAdd p j := Fin.ext (by
        simp only [Fin.val_natAdd, hjv]
        omega)
      have hpos : σ.val.symm (Fin.natAdd p j) = t := by
        rw [← hσeq]
        exact Equiv.symm_apply_apply _ _
      have hBcast : ((g σ).val.2 t.castSucc).val = j.val := by
        rw [(hg σ).2 t.castSucc]
        have hfilter : (Finset.univ.filter fun k : Fin q =>
              (σ.val.symm (Fin.natAdd p k)).val < t.castSucc.val) =
            Finset.univ.filter fun k : Fin q => k.val < j.val := by
          apply Finset.filter_congr
          intro k _
          simp only [Fin.val_castSucc]
          have hiff : (σ.val.symm (Fin.natAdd p k)).val < t.val ↔ k.val < j.val := by
            rw [← hpos]
            exact σ.property.2.lt_iff_lt
          exact hiff
        rw [hfilter]
        exact hcardlt j.isLt.le
      have hBsucc : ((g σ).val.2 t.succ).val = j.val + 1 := by
        rw [(hg σ).2 t.succ]
        have hfilter : (Finset.univ.filter fun k : Fin q =>
              (σ.val.symm (Fin.natAdd p k)).val < t.succ.val) =
            Finset.univ.filter fun k : Fin q => k.val < j.val + 1 := by
          apply Finset.filter_congr
          intro k _
          simp only [Fin.val_succ]
          have hiff : (σ.val.symm (Fin.natAdd p k)).val ≤ t.val ↔ k.val ≤ j.val := by
            rw [← hpos]
            exact σ.property.2.le_iff_le
          constructor
          · intro h
            have := hiff.mp (by omega)
            omega
          · intro h
            have := hiff.mpr (by omega)
            omega
        rw [hfilter]
        exact hcardlt (by
          have := j.isLt
          omega)
      apply Fin.ext
      rcases hstep (g σ) t with ⟨hA1, hB1⟩ | ⟨hA1, hB1⟩
      · exfalso
        omega
      · rw [hφB_val _ _ (by omega), hBcast]
        simp only [hjv]
        omega
  refine ⟨⟨f, g, hleft, hright⟩, ?_⟩
  intro x i
  exact (hf x).2 i

end HodgeAtoms
