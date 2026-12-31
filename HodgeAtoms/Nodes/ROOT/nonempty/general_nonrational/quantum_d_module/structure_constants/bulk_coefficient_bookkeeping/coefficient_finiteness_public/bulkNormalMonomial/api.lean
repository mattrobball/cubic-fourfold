module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
public import Mathlib.Basic.Complex.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkCoefficient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkGenerator
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkMonomialIndex
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkNormalMonomial
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkGenerator
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkMonomialIndex
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkNormalMonomial

@[expose] public section

open scoped TensorProduct

universe u

local notation:max "ι₁(" x ")" => ExteriorAlgebra.ι ℂ (Finsupp.single x (1 : ℂ))

namespace HodgeAtoms








/-- Coefficient bookkeeping for the bulk structure constants, with the supercommutative algebra
modelled as `BulkSuperPolynomialAlgebra ℂ w` and the native tensor product basis giving its normal
monomials; `Q^d`
is carried by the index `d`. For admissible `I` (`I j ≤ 1` for odd `w j`): every ordered monomial
of profile `I` is `κ(ℓ) τ^I`; the coordinate of the ordered terms `T_{d,m}` along `τ^I` is
`c_{d,I}` if `m = |I|`, else `0`; for each `E` finitely many `d` with `e d ≤ E` have
`c_{d,I} ≠ 0`; and `c_{d,I} ≠ 0` gives a profile-`I` `ℓ` with `a ≠ 0` and nonzero ordered
monomial. -/
@[blueprint "ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness"]
theorem bulk_coefficient_finiteness
    {M : Type*} {J : Type u} [AddCommMonoid M] [LinearOrder J] [Fintype J]
    (e : M → ℝ) (_he0 : e 0 = 0) (_headd : ∀ d d', e (d + d') = e d + e d')
    (_henn : ∀ d, 0 ≤ e d) (hfin : ∀ E : ℝ, {d : M | e d ≤ E}.Finite)
    (w : J → ℤ) (a : M → (m : ℕ) → (Fin m → J) → ℂ) (ε : M → (m : ℕ) → (Fin m → J) → ℤˣ)
    (I : J → ℕ) (hI : ∀ j, Odd (w j) → I j ≤ 1) :
    (∀ (m : ℕ) (ℓ : Fin m → J), bulkProfile ℓ = I →
      (List.ofFn fun i => bulkGenerator ℂ w (ℓ i)).prod =
        (bulkKoszulSign w ℓ : ℂ) • bulkNormalMonomial ℂ w I) ∧
    (∀ (d : M) (m : ℕ),
      ((MvPolynomial.basisMonomials {j : J // Even (w j)} ℂ).tensorProduct
        (Finsupp.basisSingleOne (R := ℂ) (ι := {j : J // Odd (w j)})).ExteriorAlgebra).repr
        (∑ ℓ : Fin m → J, (((ε d m ℓ : ℤ) : ℂ) * a d m ℓ / (m.factorial : ℂ)) •
          (List.ofFn fun i => bulkGenerator ℂ w (ℓ i)).prod) (bulkMonomialIndex w I) =
      if m = ∑ j, I j then bulkCoefficient w (a d) (ε d) I else 0) ∧
    (∀ E : ℝ, {d : M | e d ≤ E ∧ bulkCoefficient w (a d) (ε d) I ≠ 0}.Finite) ∧
    (∀ d : M, bulkCoefficient w (a d) (ε d) I ≠ 0 →
      ∃ ℓ : Fin (∑ j, I j) → J, bulkProfile ℓ = I ∧ a d _ ℓ ≠ 0 ∧
        (List.ofFn fun i => bulkGenerator ℂ w (ℓ i)).prod ≠ 0) := by
  -- Ordered exterior products in an exterior algebra on an ordered set of generators.
  have h_list : ∀ {O : Type u} [LinearOrder O] (L : List O), L.Pairwise (· < ·) → ∀ o : O,
      ι₁(o) * (L.map fun x => ι₁(x)).prod = if o ∈ L then 0 else
        ((-1 : ℂ) ^ (L.countP fun x => decide (x < o))) •
          ((L.orderedInsert (· ≤ ·) o).map fun x => ι₁(x)).prod := by
    intro O _ L
    induction L with
    | nil => intro _ o; simp
    | cons x L ih =>
      intro hL o
      rw [List.pairwise_cons] at hL
      rcases lt_trichotomy o x with h | h | h
      · have hmem : o ∉ x :: L := by
          simp only [List.mem_cons, not_or]
          exact ⟨h.ne, fun ho => absurd (hL.1 o ho) (not_lt.mpr h.le)⟩
        simp only [hmem, ↓reduceIte, List.orderedInsert_cons, h.le]
        rw [List.countP_eq_zero.mpr]
        · simp
        · intro a ha
          rcases List.mem_cons.mp ha with rfl | ha
          · simpa using h.le
          · simpa using (h.trans (hL.1 a ha)).le
      · subst h
        simp only [List.mem_cons, true_or, ↓reduceIte, List.map_cons, List.prod_cons]
        rw [← mul_assoc, ExteriorAlgebra.ι_sq_zero, zero_mul]
      · have hmem : (o ∈ x :: L) ↔ o ∈ L := by simp [h.ne']
        simp only [List.map_cons, List.prod_cons]
        have hswap : ι₁(o) * ι₁(x) = -(ι₁(x) * ι₁(o)) :=
          eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap (R := ℂ) _ _)
        rw [← mul_assoc, hswap, neg_mul, mul_assoc, ih hL.2 o, if_congr hmem rfl rfl,
          List.orderedInsert_cons]
        simp only [not_le.mpr h, ↓reduceIte]
        by_cases ho : o ∈ L
        · simp [ho]
        · simp only [ho, ↓reduceIte, List.map_cons, List.prod_cons, mul_smul_comm,
            List.countP_cons, h, decide_true]
          rw [pow_succ, mul_neg_one, neg_smul]
  have h_basis : ∀ {O : Type u} [LinearOrder O] (s : Finset O),
      (Finsupp.basisSingleOne (R := ℂ) (ι := O)).ExteriorAlgebra s =
        (s.sort.map fun x => ι₁(x)).prod := by
    intro O _ s
    rw [ExteriorAlgebra.basis_apply_ofCard _ rfl, ExteriorAlgebra.ιMulti_family,
      ExteriorAlgebra.ιMulti_apply, ← Finset.listMap_orderEmbOfFin_finRange s rfl, List.map_map,
      List.ofFn_eq_map]
    rfl
  have h_insert : ∀ {O : Type u} [LinearOrder O] (s : Finset O) (o : O), o ∉ s →
      (insert o s).sort = s.sort.orderedInsert (· ≤ ·) o := by
    intro O _ s o ho
    have hp : (insert o s).sort.Perm (o :: s.sort) := by
      rw [← Multiset.coe_eq_coe, Finset.sort_eq, ← Multiset.cons_coe, Finset.sort_eq]
      exact Finset.insert_val_of_notMem ho
    exact (hp.trans (List.perm_orderedInsert _ _ _).symm).eq_of_pairwise'
      (Finset.pairwise_sort _ _) ((Finset.pairwise_sort s (· ≤ ·)).orderedInsert o _)
  have h_ext : ∀ {O : Type u} [LinearOrder O] (s : Finset O) (o : O),
      ι₁(o) * (Finsupp.basisSingleOne (R := ℂ) (ι := O)).ExteriorAlgebra s = if o ∈ s then 0 else
        ((-1 : ℂ) ^ (s.filter (· < o)).card) •
          (Finsupp.basisSingleOne (R := ℂ) (ι := O)).ExteriorAlgebra (insert o s) := by
    intro O _ s o
    rw [h_basis, h_list (s.sort (fun a b => a ≤ b)) (Finset.sortedLT_sort s).pairwise o]
    by_cases ho : o ∈ s
    · simp [ho]
    · simp only [ho, Finset.mem_sort, ↓reduceIte]
      rw [h_basis, h_insert s o ho]
      congr 2
      rw [← Multiset.coe_countP, Finset.sort_eq, Multiset.countP_eq_card_filter]
      rfl
  have h_zero : bulkNormalMonomial ℂ w 0 = 1 := by
    classical
    unfold bulkNormalMonomial bulkMonomialIndex
    simp only [Module.Basis.tensorProduct_apply, MvPolynomial.coe_basisMonomials, h_basis]
    have hs : (Finset.univ.filter fun o : {j : J // Odd (w j)} => (0 : J → ℕ) o.1 = 1) = ∅ := by
      ext; simp
    have h0 : (Finsupp.equivFunOnFinite.symm fun e : {j : J // Even (w j)} => (0 : J → ℕ) e.1) = 0 :=
      by ext; simp
    rw [hs, Finset.sort_empty, List.map_nil, List.prod_nil, Algebra.TensorProduct.one_def]
    congr 1
    rw [h0]
    rfl
  -- One generator times a normal monomial.
  have h_gen : ∀ (I : J → ℕ), (∀ j, Odd (w j) → I j ≤ 1) → ∀ j : J,
      bulkGenerator ℂ w j * bulkNormalMonomial ℂ w I =
        if Odd (w j) ∧ I j = 1 then 0 else
          ((-1 : ℂ) ^ (if Odd (w j) then
            (Finset.univ.filter fun x => x < j ∧ Odd (w x) ∧ I x = 1).card else 0)) •
            bulkNormalMonomial ℂ w (I + Pi.single j 1) := by
    intro I hI j
    classical
    by_cases h : Even (w j)
    · have hodd : ¬ Odd (w j) := Int.not_odd_iff_even.mpr h
      simp only [hodd, false_and, ↓reduceIte, pow_zero, one_smul]
      unfold bulkNormalMonomial bulkGenerator
      simp only [h, dite_true, Module.Basis.tensorProduct_apply, MvPolynomial.coe_basisMonomials,
        bulkMonomialIndex, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
      have h1 : (Finset.univ.filter fun o : {j : J // Odd (w j)} =>
            (I + Pi.single j (1 : ℕ) : J → ℕ) o.1 = 1) =
          Finset.univ.filter fun o : {j : J // Odd (w j)} => I o.1 = 1 := by
        refine Finset.filter_congr fun o _ => ?_
        have : o.1 ≠ j := fun hoj => (Int.not_even_iff_odd.mpr o.2) (hoj ▸ h)
        simp [this]
      rw [h1]
      congr 1
      rw [show (MvPolynomial.X ⟨j, h⟩ : MvPolynomial {j : J // Even (w j)} ℂ) =
        MvPolynomial.monomial (Finsupp.single ⟨j, h⟩ 1) 1 from rfl,
        MvPolynomial.monomial_mul_monomial, one_mul]
      congr 2
      ext e
      simp [Finsupp.single_apply, Pi.single_apply, Subtype.ext_iff, eq_comm, add_comm]
    · have hodd : Odd (w j) := Int.not_even_iff_odd.mp h
      unfold bulkNormalMonomial bulkGenerator
      simp only [h, dite_false, Module.Basis.tensorProduct_apply, MvPolynomial.coe_basisMonomials,
        bulkMonomialIndex, Algebra.TensorProduct.tmul_mul_tmul, one_mul, hodd, true_and]
      rw [h_ext]
      by_cases hj : I j = 1
      · simp [hj]
      · have hj0 : I j = 0 := by have := hI j hodd; omega
        have hmem : (⟨j, hodd⟩ : {j : J // Odd (w j)}) ∉
            Finset.univ.filter (fun o : {j : J // Odd (w j)} => I o.1 = 1) := by simp [hj]
        have h1 : (Finset.univ.filter fun o : {j : J // Odd (w j)} =>
              (I + Pi.single j (1 : ℕ) : J → ℕ) o.1 = 1) =
            insert ⟨j, hodd⟩ (Finset.univ.filter fun o : {j : J // Odd (w j)} => I o.1 = 1) := by
          ext o
          by_cases hoj : o.1 = j
          · obtain rfl : o = ⟨j, hodd⟩ := Subtype.ext hoj
            simp [hj0]
          · simp [Pi.single_apply, Subtype.ext_iff, hoj]
        have h2 : (Finsupp.equivFunOnFinite.symm fun e : {j : J // Even (w j)} =>
              (I + Pi.single j (1 : ℕ) : J → ℕ) e.1) =
            Finsupp.equivFunOnFinite.symm fun e : {j : J // Even (w j)} => I e.1 := by
          ext e
          have : e.1 ≠ j := fun hej => h (hej ▸ e.2)
          simp [Pi.single_apply, this]
        have h3 : (((Finset.univ.filter fun o : {j : J // Odd (w j)} => I o.1 = 1).filter
              (fun x => x < ⟨j, hodd⟩)).card) =
            (Finset.univ.filter fun x : J => x < j ∧ Odd (w x) ∧ I x = 1).card := by
          refine Finset.card_bij (fun (x : {j : J // Odd (w j)}) _ => x.1) (fun x hx => ?_)
            (fun x _ y _ hxy => Subtype.ext hxy) fun b hb => ?_
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
            exact ⟨hx.2, x.2, hx.1⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
            exact ⟨⟨b, hb.2.1⟩, by simp [hb.2.2, hb.1], rfl⟩
        rw [h1, h2]
        simp only [hmem, hj, ↓reduceIte, h3, TensorProduct.tmul_smul]
        congr 2
        congr 1
        apply Finset.ext
        intro x
        simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
  -- Profiles and inversions when the first entry of a tuple is peeled off.
  have h_prof : ∀ {m : ℕ} (ℓ : Fin (m + 1) → J),
      bulkProfile ℓ = bulkProfile (fun i => ℓ i.succ) + Pi.single (ℓ 0) 1 := by
    intro m ℓ
    funext j
    simp only [bulkProfile, Finset.card_filter, Fin.sum_univ_succ, Pi.add_apply, Pi.single_apply]
    rw [add_comm]
    simp [eq_comm]
  have h_inv : ∀ {m : ℕ} (ℓ : Fin (m + 1) → J),
      (∑ a : Fin (m + 1), ∑ b : Fin (m + 1),
        if a < b ∧ Odd (w (ℓ a)) ∧ Odd (w (ℓ b)) ∧ ℓ b < ℓ a then 1 else 0) =
      (∑ b : Fin m, if Odd (w (ℓ 0)) ∧ Odd (w (ℓ b.succ)) ∧ ℓ b.succ < ℓ 0 then 1 else 0) +
      ∑ a : Fin m, ∑ b : Fin m,
        if a < b ∧ Odd (w (ℓ a.succ)) ∧ Odd (w (ℓ b.succ)) ∧ ℓ b.succ < ℓ a.succ then 1
        else 0 := by
    intro m ℓ
    simp [Fin.sum_univ_succ, Fin.succ_lt_succ_iff, -Finset.sum_boole]
  have h_cross : ∀ {m : ℕ} (ℓ : Fin m → J), (∀ x, Odd (w x) → bulkProfile ℓ x ≤ 1) →
      ∀ j : J, (∑ b : Fin m, if Odd (w j) ∧ Odd (w (ℓ b)) ∧ ℓ b < j then 1 else 0) =
        if Odd (w j) then
          (Finset.univ.filter fun x => x < j ∧ Odd (w x) ∧ bulkProfile ℓ x = 1).card else 0 := by
    intro m ℓ hadm j
    by_cases hj : Odd (w j)
    · simp only [hj, true_and, ↓reduceIte, ← Finset.card_filter]
      refine Finset.card_bij (fun b _ => ℓ b) (fun b hb => ?_) (fun b1 hb1 b2 _ h12 => ?_)
        fun x hx => ?_
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
        have h1 := hadm _ hb.1
        have h2 : 0 < bulkProfile ℓ (ℓ b) := Finset.card_pos.mpr ⟨b, by simp⟩
        exact ⟨hb.2, hb.1, by omega⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb1
        have h1 := hadm _ hb1.1
        unfold bulkProfile at h1
        exact Finset.card_le_one.mp h1 b1 (by simp) b2 (by simp [h12.symm])
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        obtain ⟨b, hb⟩ := Finset.card_pos.mp (show 0 < bulkProfile ℓ x by omega)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
        exact ⟨b, by simp [hb, hx.1, hx.2.1], hb⟩
    · simp [hj]
  -- Admissibility of a tuple in terms of its tail.
  have h_adm : ∀ {m : ℕ} (ℓ : Fin (m + 1) → J), (∀ x, Odd (w x) → bulkProfile ℓ x ≤ 1) ↔
      (∀ x, Odd (w x) → bulkProfile (fun i => ℓ i.succ) x ≤ 1) ∧
        ¬(Odd (w (ℓ 0)) ∧ bulkProfile (fun i => ℓ i.succ) (ℓ 0) = 1) := by
    intro m ℓ
    simp only [h_prof ℓ, Pi.add_apply, Pi.single_apply]
    refine ⟨fun h => ⟨fun x hx => ?_, fun hc => ?_⟩, fun ⟨h1, h2⟩ x hx => ?_⟩
    · have := h x hx
      split_ifs at this <;> omega
    · have := h _ hc.1
      simp only [↓reduceIte] at this
      omega
    · have := h1 x hx
      split_ifs with hxj
      · subst hxj
        have : bulkProfile (fun i => ℓ i.succ) (ℓ 0) ≠ 1 := fun h => h2 ⟨hx, h⟩
        omega
      · omega
  -- Ordered monomial = Koszul sign times normal monomial of the profile, or zero (odd repeat).
  have h_ordered : ∀ (m : ℕ) (ℓ : Fin m → J),
      (List.ofFn fun i => bulkGenerator ℂ w (ℓ i)).prod =
        if ∀ x, Odd (w x) → bulkProfile ℓ x ≤ 1 then
          (bulkKoszulSign w ℓ : ℂ) • bulkNormalMonomial ℂ w (bulkProfile ℓ) else 0 := by
    intro m
    induction m with
    | zero =>
      intro ℓ
      have hp : bulkProfile ℓ = 0 := by funext x; simp [bulkProfile]
      simp [hp, bulkKoszulSign, h_zero]
    | succ m ih =>
      intro ℓ
      rw [List.ofFn_succ, List.prod_cons, ih (fun i => ℓ i.succ)]
      have hP := h_prof ℓ
      by_cases hadm : ∀ x, Odd (w x) → bulkProfile (fun i => ℓ i.succ) x ≤ 1
      · simp only [eq_true hadm, ↓reduceIte]
        rw [mul_smul_comm, h_gen _ hadm (ℓ 0)]
        by_cases hc : Odd (w (ℓ 0)) ∧ bulkProfile (fun i => ℓ i.succ) (ℓ 0) = 1
        · simp [h_adm ℓ, hc]
        · have hA := (h_adm ℓ).2 ⟨hadm, hc⟩
          simp only [hc, eq_true hA, ↓reduceIte, smul_smul]
          rw [hP]
          have hK : bulkKoszulSign w ℓ = (-1) ^ (if Odd (w (ℓ 0)) then
              (Finset.univ.filter fun x => x < ℓ 0 ∧ Odd (w x) ∧
                bulkProfile (fun i => ℓ i.succ) x = 1).card else 0) *
              bulkKoszulSign w (fun i => ℓ i.succ) := by
            unfold bulkKoszulSign
            rw [h_inv, ← h_cross _ hadm, pow_add]
          rw [hK]
          push_cast
          rw [mul_comm]
      · simp [h_adm ℓ, hadm]
  -- Admissible normal monomials have distinct indices.
  have h_idx : ∀ P I : J → ℕ, (∀ x, Odd (w x) → P x ≤ 1) → (∀ x, Odd (w x) → I x ≤ 1) →
      bulkMonomialIndex w P = bulkMonomialIndex w I → P = I := by
    intro P I hP hI h
    funext x
    by_cases hx : Even (w x)
    · simpa [bulkMonomialIndex] using congrArg (fun q => q.1 ⟨x, hx⟩) h
    · have hx' := Int.not_even_iff_odd.mp hx
      have := congrArg (fun q => (⟨x, hx'⟩ : {j : J // Odd (w j)}) ∈ q.2) h
      simp only [bulkMonomialIndex, Finset.mem_filter, Finset.mem_univ, true_and,
        eq_iff_iff] at this
      have := hP x hx'
      have := hI x hx'
      omega
  have h_prof_eq : ∀ (m : ℕ) (ℓ : Fin m → J), ∑ j, bulkProfile ℓ j = m := by
    intro m ℓ
    have := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin m)))
      (t := (Finset.univ : Finset J)) (f := ℓ) (fun _ _ => Finset.mem_univ _)
    simpa [bulkProfile] using this.symm
  -- The coordinate of one ordered monomial along `τ^I`.
  have h_term : ∀ (m : ℕ) (ℓ : Fin m → J),
      ((MvPolynomial.basisMonomials {j : J // Even (w j)} ℂ).tensorProduct
        (Finsupp.basisSingleOne (R := ℂ) (ι := {j : J // Odd (w j)})).ExteriorAlgebra).repr
        (List.ofFn fun i => bulkGenerator ℂ w (ℓ i)).prod
          (bulkMonomialIndex w I) =
        if bulkProfile ℓ = I then (bulkKoszulSign w ℓ : ℂ) else 0 := by
    intro m ℓ
    rw [h_ordered m ℓ]
    by_cases hadm : ∀ x, Odd (w x) → bulkProfile ℓ x ≤ 1
    · simp only [eq_true hadm, ↓reduceIte, map_smul, Finsupp.smul_apply]
      unfold bulkNormalMonomial
      rw [Module.Basis.repr_self, Finsupp.single_apply]
      by_cases hp : bulkProfile ℓ = I
      · simp [hp]
      · simp [hp, show bulkMonomialIndex w (bulkProfile ℓ) ≠ bulkMonomialIndex w I from
          fun h => hp (h_idx _ _ hadm hI h)]
    · have hne : bulkProfile ℓ ≠ I := fun h => hadm (h ▸ hI)
      simp [eq_false hadm, hne]
  have h_main : ∀ (m : ℕ) (ℓ : Fin m → J), bulkProfile ℓ = I →
      (List.ofFn fun i => bulkGenerator ℂ w (ℓ i)).prod =
        (bulkKoszulSign w ℓ : ℂ) • bulkNormalMonomial ℂ w I := by
    intro m ℓ hℓ
    rw [h_ordered m ℓ, hℓ]
    simp only [eq_true hI, ↓reduceIte]
  refine ⟨h_main, ?_, fun E => (hfin E).subset fun d hd => hd.1, ?_⟩
  · intro d m
    simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply,
      smul_eq_mul, h_term, mul_ite, mul_zero]
    rw [← Finset.sum_filter]
    by_cases hm : m = ∑ j, I j
    · subst hm
      simp only [↓reduceIte, bulkCoefficient]
      refine Finset.sum_congr rfl fun ℓ _ => ?_
      ring
    · simp only [hm, ↓reduceIte]
      refine Finset.sum_eq_zero fun ℓ hℓ => absurd ?_ hm
      rw [← (Finset.mem_filter.mp hℓ).2, h_prof_eq]
  · intro d hd
    obtain ⟨ℓ, hℓ, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hℓ
    refine ⟨ℓ, hℓ, fun h0 => hne (by rw [h0]; simp), ?_⟩
    rw [h_main _ ℓ hℓ]
    refine smul_ne_zero ?_ (Module.Basis.ne_zero _ _)
    unfold bulkKoszulSign
    push_cast
    exact pow_ne_zero _ (by norm_num)

end HodgeAtoms
