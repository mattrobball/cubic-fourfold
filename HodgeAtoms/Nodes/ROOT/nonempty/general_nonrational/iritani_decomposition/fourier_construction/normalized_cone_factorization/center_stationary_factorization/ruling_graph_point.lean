module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.ordinary_ruling_on_formal_germ
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.ordinary_ruling_on_formal_germ.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.actual_genus_zero_givental_cone.formal_germ_graph
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.actual_genus_zero_givental_cone.formal_germ_graph.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.actual_genus_zero_givental_cone.formal_germ_graph.germ_evaluation.api
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.super_monomials
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.super_monomials.api
public import HodgeAtoms.Nodes.change.fb337426221b6cb685b96360.coordinate_left_derivative
public import HodgeAtoms.Nodes.change.fb337426221b6cb685b96360.coordinate_left_derivative.api
public import HodgeAtoms.Nodes.«def».iritani.fourier_left_bulk_coefficient
public import HodgeAtoms.Nodes.«def».iritani.fourier_left_bulk_coefficient.api

public noncomputable section

open HodgeAtoms.Nodes.«def».ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.zero_origin_inverse

namespace HodgeAtoms

open scoped Classical

section RulingGraphPointLemmas

variable {L : ℕ}

/-- The val of `(d : ZMod 2)` is `d % 2`. -/
theorem ruling_zmod2_val (d : ℕ) : ((d : ZMod 2)).val = d % 2 :=
  ZMod.val_natCast 2 d

/-- Parity in `ZMod 2`: `(d : ZMod 2) = 1` iff `d` is odd. -/
theorem ruling_zmod2_eq_one_iff (d : ℕ) : (d : ZMod 2) = 1 ↔ Odd d :=
  ZMod.natCast_eq_one_iff_odd

/-- Integer exponents for `-1` do not see the residue mod 2. -/
theorem ruling_neg_one_pow_add_mod_two {A : Type*} [Ring A] (k a : ℕ) :
    (-1 : A) ^ (k + a) = (-1 : A) ^ (k + a % 2) := by
  have h : k + a = k + a % 2 + 2 * (a / 2) := by omega
  rw [h, pow_add, pow_mul, neg_one_sq, one_pow, mul_one]

/-- Integer casts act by central multiplication. -/
theorem ruling_intCast_comm {A : Type*} [Ring A] (z : ℤ) (x : A) :
    ((z : A)) * x = x * ((z : A)) := by
  have h1 : z • x = (z : A) * x := zsmul_eq_mul x z
  have h2 : z • x = x * (z : A) := zsmul_eq_mul' x z
  rw [← h1, ← h2]

/-- An even-graded element of a supercommutative ring commutes with everything. -/
theorem ruling_mul_comm_of_even_grading {A : Type*} [Ring A] [SupercommutativeRing A]
    {x y : A}
    (hx : ∃ w : ℤ, x ∈ SupercommutativeRing.grading (A := A) (w, (0 : ZMod 2))) :
    x * y = y * x := by
  obtain ⟨w, hw⟩ := hx
  let : GradedRing (SupercommutativeRing.grading (A := A)) := SupercommutativeRing.graded (A := A)
  induction y using (DirectSum.Decomposition.inductionOn
      (ℳ := SupercommutativeRing.grading (A := A))) with
  | zero => rw [mul_zero, zero_mul]
  | homogeneous m =>
    have h := SupercommutativeRing.supercomm hw m.property
    rw [if_neg (fun hbad => zero_ne_one hbad.1)] at h
    exact h
  | add a b ha hb => rw [mul_add, add_mul, ha, hb]

/-- The `let`-bound body of the left derivative in the defining equation of the ruling,
written out, is the coordinate left derivative. -/
theorem ruling_leftDerivative_eq_coordinateLeftDerivative {A : Type*} [Ring A]
    (degree : Fin L → ℕ) (G : ((ℕ ×ₗ Fin L) →₀ ℕ) → A) (j : ℕ ×ₗ Fin L)
    (m : (ℕ ×ₗ Fin L) →₀ ℕ) :
    (if (∀ j' : ℕ ×ₗ Fin L, (degree (ofLex j').2 : ZMod 2) = 1 →
          (m + Finsupp.single j (1 : ℕ)) j' ≤ 1) then
      (-1 : A) ^ ((degree (ofLex j).2 : ZMod 2).val *
          m.sum (fun l e => if l < j then (degree (ofLex l).2 : ZMod 2).val * e else 0)) *
        (m j + 1 : ℕ) * G (m + Finsupp.single j (1 : ℕ))
    else 0)
    = coordinateLeftDerivative (fun jj => (degree (ofLex jj).2 : ℤ)) j G m := by
  rw [coordinateLeftDerivative_apply, fourierLeftBulkCoefficient_def]
  by_cases hvalid : (∀ j' : ℕ ×ₗ Fin L, (degree (ofLex j').2 : ZMod 2) = 1 →
      (m + Finsupp.single j (1 : ℕ)) j' ≤ 1)
  · rw [if_pos hvalid]
    have hrep : ¬ ∃ i, Odd ((degree (ofLex i).2 : ℤ)) ∧
        1 < m i + Finsupp.single j (1 : ℕ) i := by
      rintro ⟨i, hi, hlt⟩
      have hdeg : (degree (ofLex i).2 : ZMod 2) = 1 :=
        ruling_zmod2_eq_one_iff _ |>.mpr ((Int.odd_natCast _).mp hi)
      have hle := hvalid i hdeg
      rw [Finsupp.add_apply] at hle
      omega
    rw [if_neg hrep]
    by_cases hj : Odd (degree (ofLex j).2)
    · have hθ : Odd ((degree (ofLex j).2 : ℤ)) := (Int.odd_natCast _).mpr hj
      rw [if_pos hθ]
      have hval : (degree (ofLex j).2 : ZMod 2).val = 1 := by
        rw [ZMod.val_natCast, Nat.odd_iff.mp hj]
      rw [hval, one_mul]
      have hsum : m.sum (fun l e => if l < j then (degree (ofLex l).2 : ZMod 2).val * e else 0)
          = m.sum (fun i n => if i < j ∧ Odd ((degree (ofLex i).2 : ℤ)) then n else 0) := by
        apply Finset.sum_congr rfl
        intro l hl
        show (if l < j then (degree (ofLex l).2 : ZMod 2).val * m l else 0) =
          (if l < j ∧ Odd ((degree (ofLex l).2 : ℤ)) then m l else 0)
        by_cases hlj : l < j
        · rw [if_pos hlj]
          by_cases hl : Odd (degree (ofLex l).2)
          · rw [if_pos ⟨hlj, (Int.odd_natCast _).mpr hl⟩,
              ZMod.val_natCast, Nat.odd_iff.mp hl, one_mul]
          · rw [if_neg (fun hbad => hl ((Int.odd_natCast _).mp hbad.2))]
            have h0 : degree (ofLex l).2 % 2 = 0 := by
              rcases Nat.mod_two_eq_zero_or_one (degree (ofLex l).2) with h0 | h1
              · exact h0
              · exact absurd (Nat.odd_iff.mpr h1) hl
            rw [ZMod.val_natCast, h0, zero_mul]
        · rw [if_neg hlj, if_neg (fun hbad => hlj hbad.1)]
      rw [hsum, zsmul_eq_mul, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
        Int.cast_add, Int.cast_natCast, Int.cast_one, Nat.cast_add, Nat.cast_one]
    · have hθ : ¬ Odd ((degree (ofLex j).2 : ℤ)) := by
        rw [Int.odd_natCast]
        exact hj
      rw [if_neg hθ]
      have h0 : (degree (ofLex j).2 : ZMod 2).val = 0 := by
        rw [ZMod.val_natCast]
        rcases Nat.mod_two_eq_zero_or_one (degree (ofLex j).2) with h0 | h1
        · exact h0
        · exact absurd (Nat.odd_iff.mpr h1) hj
      rw [h0, zero_mul, pow_zero, one_mul, zsmul_eq_mul,
        Int.cast_mul, Int.cast_pow, pow_zero, one_mul, Int.cast_add, Int.cast_natCast,
        Int.cast_one, Nat.cast_add, Nat.cast_one]
  · rw [if_neg hvalid]
    have hrep : ∃ i, Odd ((degree (ofLex i).2 : ℤ)) ∧
        1 < m i + Finsupp.single j (1 : ℕ) i := by
      by_contra hcon
      apply hvalid
      intro j' hdeg
      by_contra hgt
      apply hcon
      rw [not_le, Finsupp.add_apply] at hgt
      refine ⟨j', ?_, hgt⟩
      · exact (Int.odd_natCast _).mpr (ruling_zmod2_eq_one_iff _ |>.mp hdeg)
    rw [if_pos hrep, zero_smul]

/-- A list of factors one of which is zero has zero product. -/
theorem ruling_prod_eq_zero_of_mem {B : Type*} [MonoidWithZero B] (l : List B)
    (h : ∃ x ∈ l, x = 0) : l.prod = 0 := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    obtain ⟨x, hx, rfl⟩ := h
    rcases List.mem_cons.mp hx with h | h
    · rw [← h, List.prod_cons, zero_mul]
    · rw [List.prod_cons, ih ⟨0, h, rfl⟩, mul_zero]

/-- Grouped powers equal the product of the flattened repetitions. -/
theorem ruling_prod_map_pow_eq_flatMap {ι R : Type*} [Ring R] (l : List ι) (n : ι → ℕ) (f : ι → R) :
    (l.map fun i => f i ^ n i).prod = ((l.flatMap fun i => List.replicate (n i) i).map f).prod := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons, List.flatMap_cons, List.map_append, List.prod_append,
      List.map_replicate, List.prod_replicate, ih]

/-- The flattened repetitions of a sorted list of distinct letters stay sorted. -/
theorem ruling_pairwise_flatMap_replicate {ι : Type*} [LinearOrder ι] (P : ι →₀ ℕ) (l : List ι)
    (h : l.Pairwise (· ≤ ·)) :
    (l.flatMap fun i => List.replicate (P i) i).Pairwise (· ≤ ·) := by
  rw [List.pairwise_flatMap]
  refine ⟨fun a ha => List.pairwise_replicate.mpr (Or.inr (le_refl a)), h.imp ?_⟩
  intro a b hab x hx y hy
  rw [List.mem_replicate] at hx hy
  rw [hx.2, hy.2]
  exact hab

/-- The sorted multiset of an exponent is the sorted word of its letters with repetitions. -/
theorem ruling_toMultiset_sort_eq_flatMap_support {ι : Type*} [LinearOrder ι] [DecidableEq ι]
    (P : ι →₀ ℕ) :
    P.toMultiset.sort (· ≤ ·)
      = (P.support.sort (· ≤ ·)).flatMap (fun i => List.replicate (P i) i) := by
  classical
  have nodup : (P.support.sort (· ≤ ·)).Nodup := Finset.sort_nodup P.support (· ≤ ·)
  have hpair : (P.toMultiset.sort (· ≤ ·)).Pairwise (· ≤ ·) := Multiset.pairwise_sort _ _
  have hpairflat := ruling_pairwise_flatMap_replicate P (P.support.sort (· ≤ ·))
    (Finset.pairwise_sort P.support (· ≤ ·))
  have htoFin : Multiset.toFinsupp (↑((P.support.sort (· ≤ ·)).flatMap
      fun i => List.replicate (P i) i)) = P := by
    ext a
    rw [Multiset.toFinsupp_apply, Multiset.coe_count, List.count_flatMap]
    have hsum : ((P.support.sort (· ≤ ·)).map
          (List.count a ∘ fun b => List.replicate (P b) b)).sum
        = ((P.support.sort (· ≤ ·)).map fun b => if b = a then P b else 0).sum := by
      congr 1
      apply List.map_congr_left
      intro b hb
      show List.count a (List.replicate (P b) b) = if b = a then P b else 0
      rw [List.count_replicate]
      by_cases hb : b = a
      · rw [if_pos hb, if_pos ((beq_iff_eq).mpr hb)]
      · rw [if_neg hb, if_neg (fun hbad => hb ((beq_iff_eq).mp hbad))]
    rw [hsum, ← List.sum_toFinset _ nodup, Finset.sort_toFinset, Finset.sum_ite_eq']
    by_cases ha : a ∈ P.support
    · rw [if_pos ha]
    · rw [if_neg ha]
      by_contra hne
      exact ha (Finsupp.mem_support_iff.mpr (Ne.symm hne))
  have hmulti : P.toMultiset
      = ↑((P.support.sort (· ≤ ·)).flatMap fun i => List.replicate (P i) i) := by
    have h2 : Finsupp.toMultiset (Multiset.toFinsupp
        (↑((P.support.sort (· ≤ ·)).flatMap fun i => List.replicate (P i) i) : Multiset ι))
        = Finsupp.toMultiset P := congrArg Finsupp.toMultiset htoFin
    have h3 : Finsupp.toMultiset (Multiset.toFinsupp
        (↑((P.support.sort (· ≤ ·)).flatMap fun i => List.replicate (P i) i) : Multiset ι))
        = ↑((P.support.sort (· ≤ ·)).flatMap fun i => List.replicate (P i) i) :=
      Multiset.ext.mpr (fun b => by
        rw [Finsupp.count_toMultiset, Multiset.toFinsupp_apply, Multiset.coe_count])
    rw [← h3, h2]
  have hperm : List.Perm (P.toMultiset.sort (· ≤ ·))
      ((P.support.sort (· ≤ ·)).flatMap fun i => List.replicate (P i) i) :=
    Multiset.coe_eq_coe.mp (by rw [Multiset.sort_eq, hmulti])
  exact List.Perm.eq_of_pairwise' hpair hpairflat hperm

/-- The letters-of-exponent product of a primary monomial is the matching super monomial. -/
theorem ruling_primary_pow_prod {A : Type*} [Ring A] {L : ℕ} (τ : Fin L → A) (P : Fin L →₀ ℕ) :
    (((P.mapDomain fun i => toLex ((0 : ℕ), i)).support.sort (· ≤ ·)).map fun j =>
        (if (j.1 : ℤ) = 0 then τ j.2 else 0) ^ (P.mapDomain fun i => toLex ((0 : ℕ), i)) j).prod
    = superMonomial τ P := by
  classical
  let e : Fin L ↪ (ℕ ×ₗ Fin L) := ⟨fun i => toLex ((0 : ℕ), i), fun a b h => by
    have h2 := congrArg ofLex h
    rw [ofLex_toLex, ofLex_toLex] at h2
    exact (Prod.ext_iff.mp h2).2⟩
  have hinj : Function.Injective (fun i : Fin L => toLex ((0 : ℕ), i)) := e.injective
  have hsupp : (P.mapDomain fun i => toLex ((0 : ℕ), i)).support = P.support.map e :=
    Finsupp.support_mapDomain_embedding e P
  have hsort : (P.support.map e).sort (· ≤ ·) = (P.support.sort (· ≤ ·)).map e :=
    (Finset.map_sort (s := P.support) (r := (· ≤ ·)) (r' := (· ≤ ·)) (f := e)
      (fun a _ b _ => by
        show (a ≤ b) ↔ toLex ((0 : ℕ), a) ≤ toLex ((0 : ℕ), b)
        rw [Prod.Lex.toLex_le_toLex]
        simp)).symm
  rw [hsupp, hsort, List.map_map]
  have hfac : ((fun j => (if (j.1 : ℤ) = 0 then τ j.2 else 0)
        ^ (P.mapDomain fun i => toLex ((0 : ℕ), i)) j) ∘ ⇑e) = fun i => τ i ^ P i := by
    funext i
    have hm : (P.mapDomain (fun i => toLex ((0 : ℕ), i))) (toLex ((0 : ℕ), i)) = P i :=
      Finsupp.mapDomain_apply_of_injective hinj P i
    change (if (((0, i) : ℕ × Fin L).1 : ℤ) = 0 then τ ((0, i) : ℕ × Fin L).2 else 0)
        ^ (P.mapDomain fun i => toLex ((0 : ℕ), i)) (toLex ((0 : ℕ), i)) = τ i ^ P i
    rw [hm, if_pos (by simp)]
  rw [hfac, superMonomial_def_ring, ruling_toMultiset_sort_eq_flatMap_support P]
  exact ruling_prod_map_pow_eq_flatMap (P.support.sort (· ≤ ·)) P τ

/-- A monomial with a letter of nonzero first index contributes zero. -/
theorem ruling_primary_term_eq_zero {A : Type*} [Ring A] {L : ℕ} (τ : Fin L → A) (G : ((ℕ ×ₗ Fin L) →₀ ℕ) → A)
    (m : (ℕ ×ₗ Fin L) →₀ ℕ) (hm : ∃ j ∈ m.support, j.1 ≠ 0) :
    G m * ((m.support.sort (· ≤ ·)).map fun j =>
      (if (j.1 : ℤ) = 0 then τ j.2 else 0) ^ m j).prod = 0 := by
  obtain ⟨j, hj, hj1⟩ := hm
  have hmem : j ∈ m.support.sort (· ≤ ·) := (Finset.mem_sort (· ≤ ·)).mpr hj
  have hfac : (if (j.1 : ℤ) = 0 then τ j.2 else 0) ^ m j = 0 := by
    rw [if_neg (fun h => hj1 (Nat.cast_eq_zero.mp h)), zero_pow]
    exact Finsupp.mem_support_iff.mp hj
  have hzero : ((m.support.sort (· ≤ ·)).map fun j =>
      (if (j.1 : ℤ) = 0 then τ j.2 else 0) ^ m j).prod = 0 := by
    apply ruling_prod_eq_zero_of_mem
    exact ⟨(if (j.1 : ℤ) = 0 then τ j.2 else 0) ^ m j, List.mem_map_of_mem hmem, hfac⟩
  rw [hzero, mul_zero]

/-- Summing over all monomials of a primary-support-vanishing family is summing over primary
monomials. -/
theorem ruling_tsum_eq_of_primary_support {A : Type*} [Ring A] [TopologicalSpace A] {L : ℕ} (τ : Fin L → A)
    (G : ((ℕ ×ₗ Fin L) →₀ ℕ) → A) :
    ∑' m, G m * ((m.support.sort (· ≤ ·)).map fun j =>
        (if (j.1 : ℤ) = 0 then τ j.2 else 0) ^ m j).prod
      = ∑' P : Fin L →₀ ℕ, G (P.mapDomain fun i => toLex ((0 : ℕ), i)) * superMonomial τ P := by
  classical
  have hiti : Function.Injective fun i : Fin L => toLex ((0 : ℕ), i) := fun a b h => by
    have h2 := congrArg ofLex h
    rw [ofLex_toLex, ofLex_toLex] at h2
    exact (Prod.ext_iff.mp h2).2
  have hinj : Function.Injective
      (fun P : Fin L →₀ ℕ => P.mapDomain fun i => toLex ((0 : ℕ), i)) :=
    Finsupp.mapDomain_injective hiti
  have hsub : Function.support (fun m => G m * ((m.support.sort (· ≤ ·)).map fun j =>
      (if (j.1 : ℤ) = 0 then τ j.2 else 0) ^ m j).prod)
      ⊆ Set.range (fun P : Fin L →₀ ℕ => P.mapDomain fun i => toLex ((0 : ℕ), i)) := by
    intro m hm
    rw [Function.mem_support] at hm
    by_contra hrange
    apply hm
    have hex : ∃ j ∈ m.support, j.1 ≠ 0 := by
      by_contra hnone
      apply hrange
      have hall : ∀ j ∈ m.support, j.1 = 0 := by
        intro j hj
        by_contra hj1
        exact hnone ⟨j, hj, hj1⟩
      have injOn : Set.InjOn (fun i : Fin L => toLex ((0 : ℕ), i))
          ((fun i : Fin L => toLex ((0 : ℕ), i)) ⁻¹' ↑m.support) :=
        fun a _ b _ h => hiti h
      have hl : ↑m.support ⊆ Set.range (fun i : Fin L => toLex ((0 : ℕ), i)) := by
        intro x hx
        rw [Finset.mem_coe] at hx
        have h1 : x.1 = 0 := hall x hx
        obtain ⟨a, b⟩ := x
        obtain rfl := h1
        exact ⟨b, rfl⟩
      refine ⟨Finsupp.comapDomain (fun i : Fin L => toLex ((0 : ℕ), i)) m injOn, ?_⟩
      exact Finsupp.mapDomain_comapDomain (fun i : Fin L => toLex ((0 : ℕ), i)) hiti m hl

    exact ruling_primary_term_eq_zero τ G m hex
  have key := Function.Injective.tsum_eq hinj (f := fun m => G m * ((m.support.sort (· ≤ ·)).map
      fun j => (if (j.1 : ℤ) = 0 then τ j.2 else 0) ^ m j).prod) hsub
  rw [← key, tsum_congr (fun P => by rw [ruling_primary_pow_prod τ P])]

/-- Summability over all monomials passes to the primary monomials when the family vanishes off
the primary support. -/
theorem ruling_summable_of_primary_support {A : Type*} [Ring A] [TopologicalSpace A] {L : ℕ}
    (τ : Fin L → A) (G : ((ℕ ×ₗ Fin L) →₀ ℕ) → A)
    (h : Summable fun m => G m * ((m.support.sort (· ≤ ·)).map fun j =>
      (if (j.1 : ℤ) = 0 then τ j.2 else 0) ^ m j).prod) :
    Summable fun P : Fin L →₀ ℕ =>
      G (P.mapDomain fun i => toLex ((0 : ℕ), i)) * superMonomial τ P := by
  classical
  have hiti : Function.Injective fun i : Fin L => toLex ((0 : ℕ), i) := fun a b h => by
    have h2 := congrArg ofLex h
    rw [ofLex_toLex, ofLex_toLex] at h2
    exact (Prod.ext_iff.mp h2).2
  have hinj : Function.Injective
      (fun P : Fin L →₀ ℕ => P.mapDomain fun i => toLex ((0 : ℕ), i)) :=
    Finsupp.mapDomain_injective hiti
  have hsub : ∀ m ∉ Set.range (fun P : Fin L →₀ ℕ => P.mapDomain fun i => toLex ((0 : ℕ), i)),
      G m * ((m.support.sort (· ≤ ·)).map fun j =>
        (if (j.1 : ℤ) = 0 then τ j.2 else 0) ^ m j).prod = 0 := by
    intro m hm
    rw [Set.mem_range] at hm
    have hex : ∃ j ∈ m.support, j.1 ≠ 0 := by
      by_contra hnone
      apply hm
      have hall : ∀ j ∈ m.support, j.1 = 0 := by
        intro j hj
        by_contra hj1
        exact hnone ⟨j, hj, hj1⟩
      have injOn : Set.InjOn (fun i : Fin L => toLex ((0 : ℕ), i))
          ((fun i : Fin L => toLex ((0 : ℕ), i)) ⁻¹' ↑m.support) :=
        fun a _ b _ h => hiti h
      have hl : ↑m.support ⊆ Set.range (fun i : Fin L => toLex ((0 : ℕ), i)) := by
        intro x hx
        rw [Finset.mem_coe] at hx
        have h1 : x.1 = 0 := hall x hx
        obtain ⟨a, b⟩ := x
        obtain rfl := h1
        exact ⟨b, rfl⟩
      refine ⟨Finsupp.comapDomain (fun i : Fin L => toLex ((0 : ℕ), i)) m injOn, ?_⟩
      exact Finsupp.mapDomain_comapDomain (fun i : Fin L => toLex ((0 : ℕ), i)) hiti m hl
    exact ruling_primary_term_eq_zero τ G m hex
  have key := (Function.Injective.summable_iff hinj hsub).mpr h
  have e : (fun m => G m * ((m.support.sort (· ≤ ·)).map fun j =>
        (if (j.1 : ℤ) = 0 then τ j.2 else 0) ^ m j).prod) ∘
        (fun P : Fin L →₀ ℕ => P.mapDomain fun i => toLex ((0 : ℕ), i))
      = fun P => G (P.mapDomain fun i => toLex ((0 : ℕ), i)) * superMonomial τ P := by
    funext P
    rw [Function.comp_apply, ruling_primary_pow_prod τ P]
  rwa [e] at key

/-- The left coordinate derivative of a family with even coefficients has even coefficients. -/
theorem ruling_coordinateLeftDerivative_even {A : Type*} [Ring A] [SupercommutativeRing A]
    {I : Type*} [LinearOrder I] (θ : I → ℤ) (j : I) (G : (I →₀ ℕ) → A)
    (hG : ∀ m, ∃ w : ℤ, G m ∈ SupercommutativeRing.grading (A := A) (w, (0 : ZMod 2)))
    (m : I →₀ ℕ) :
    ∃ w : ℤ, coordinateLeftDerivative θ j G m
      ∈ SupercommutativeRing.grading (A := A) (w, (0 : ZMod 2)) := by
  rw [coordinateLeftDerivative_apply]
  obtain ⟨w, hw⟩ := hG (m + Finsupp.single j 1)
  exact ⟨w, AddSubgroup.zsmul_mem _ hw _⟩

/-- Evaluation of the left derivative at a nonnegatively-supported loop agrees with the formal
germ evaluation at its nonnegative part. -/
theorem ruling_eval_leftDerivative_eq_germEvaluation {K A : Type} [CommRing K] [Ring A]
    [Algebra K A] [SupercommutativeRing A] [TopologicalSpace A] {L : ℕ} (degree : Fin L → ℕ)
    (F : ((ℕ ×ₗ Fin L) →₀ ℕ) → A)
    (hFe : ∀ m, ∃ w : ℤ, F m ∈ SupercommutativeRing.grading (A := A) (w, (0 : ZMod 2)))
    (t : ℤ → Fin L → A) (τ : ℕ → Fin L → A)
    (htτ : ∀ (k : ℕ) a, t (k : ℤ) a = τ k a) (j : Lex (ℕ × Fin L)) :
    ∑' m, (if (∀ j' : Lex (ℕ × Fin L), (degree (ofLex j').2 : ZMod 2) = 1 →
            (m + Finsupp.single j (1 : ℕ)) j' ≤ 1) then
        (-1 : A) ^ ((degree (ofLex j).2 : ZMod 2).val *
            m.sum (fun l e => if l < j then (degree (ofLex l).2 : ZMod 2).val * e else 0)) *
          (m j + 1 : ℕ) * F (m + Finsupp.single j (1 : ℕ))
      else 0) * (List.map (fun j' => t (↑j'.1) j'.2 ^ m j')
        (m.support.sort (· ≤ ·))).prod
      = germEvaluation (coordinateLeftDerivative (fun jj => (degree (ofLex jj).2 : ℤ)) j F) τ := by
  classical
  rw [germEvaluation_def]
  refine tsum_congr fun m => ?_
  rw [ruling_leftDerivative_eq_coordinateLeftDerivative degree F j m]
  have hprod : (List.map (fun j' => t (↑j'.1) j'.2 ^ m j') (m.support.sort (· ≤ ·))).prod
      = (List.map (fun j' => τ (ofLex j').1 (ofLex j').2 ^ m j')
        (m.support.sort (· ≤ ·))).prod := by
    congr 1
    apply List.map_congr_left
    intro j' hj'
    exact congrArg (fun x => x ^ m j') (htτ (ofLex j').1 (ofLex j').2)
  rw [hprod]
  have hev : ∃ w : ℤ, coordinateLeftDerivative (fun jj => (degree (ofLex jj).2 : ℤ)) j F m
      ∈ SupercommutativeRing.grading (A := A) (w, (0 : ZMod 2)) :=
    ruling_coordinateLeftDerivative_even (fun jj => (degree (ofLex jj).2 : ℤ)) j F hFe m
  exact ruling_mul_comm_of_even_grading hev

end RulingGraphPointLemmas

/-- Under the normalized ruling over `A`, a primary displacement `τ` and a unit loop `v` give a
point of the formal graph. Its coefficient at `z ^ n` is the coefficient of `v` at `z ^ (n - 1)`
plus the sum of the columns of the Hessian of the potential at `τ`, with the coefficients of `v`
on the left. The Hessian is summed over the monomials in the primary coordinates. -/
theorem OrdinaryRulingAtCoefficients.exists_graphPoint
    {K A : Type} [CommRing K] [Ring A] [Algebra K A]
    [SupercommutativeRing A] [TopologicalSpace A] [IsTopologicalRing A] [T2Space A]
    {L : ℕ} (unitIndex : Fin L) (degree : Fin L → ℕ) (dim : ℕ)
    (dualBasis : (Fin L → K) ≃ₗ[K] (Fin L → K))
    (F : ((ℕ ×ₗ Fin L) →₀ ℕ) → A)
    (h : OrdinaryRulingAtCoefficients unitIndex degree dim dualBasis F)
    (τ : Fin L → A) (v : ℕ → Fin L → A)
    (hτ : ∀ a, τ a ∈ SupercommutativeRing.grading (A := A)
      (2 - (degree a : ℤ), -(degree a : ZMod 2)))
    (hτn : ∀ a, IsTopologicallyNilpotent (τ a))
    (hv : ∀ (n : ℕ) a, v n a ∈ SupercommutativeRing.grading (A := A)
      (-(degree a : ℤ) - 2 * (n : ℤ), -(degree a : ZMod 2)))
    (hvn : ∀ n a, IsTopologicallyNilpotent
      (v n a - (if n = 0 ∧ a = unitIndex then 1 else 0)))
    (hvf : ∀ U ∈ nhds (0 : A), {j : ℕ × Fin L | v j.1 j.2 ∉ U}.Finite) :
    let θ : ℕ ×ₗ Fin L → ℤ := fun j => (degree (ofLex j).2 : ℤ)
    let hess (t c : Fin L) (k : ℕ) (P : Fin L →₀ ℕ) : A :=
      coordinateLeftDerivative θ (toLex (0, t)) (coordinateLeftDerivative θ (toLex (k, c)) F)
        (P.mapDomain fun i => toLex (0, i))
    (∀ t c k, Summable fun P => hess t c k P * superMonomial τ P) ∧
    ∃ pt : ℤ → Fin L → A,
      pt ∈ formalGermGraph degree unitIndex (fun a b => dualBasis (Pi.single a 1) b) F ∧
      (fun (k : ℕ) a => pt (k : ℤ) a - (if k = 1 ∧ a = unitIndex then 1 else 0)) ∈
        germDisplacements (A := A) (fun i => (degree i : ℤ)) ∧
      (∀ n a, pt n a ∈ SupercommutativeRing.grading (A := A)
        (2 - (degree a : ℤ) - 2 * n, -(degree a : ZMod 2))) ∧
      (∀ U ∈ nhds (0 : A), {j : ℤ × Fin L | pt j.1 j.2 ∉ U}.Finite) ∧
      ∀ n a, HasSum
        (fun l : ℕ × Fin L => v l.1 l.2 *
          (if n ≤ (l.1 : ℤ) then
            ∑ c, algebraMap K A (dualBasis (Pi.single c 1) a) *
              (-1 : A) ^ (((l.1 : ℤ) - n).toNat + degree c) *
              ∑' P, hess l.2 c ((l.1 : ℤ) - n).toNat P * superMonomial τ P
          else 0))
        (pt n a - (if 1 ≤ n then v (n - 1).toNat a else 0)) := by
  classical
  rw [ordinaryRulingAtCoefficients_iff] at h
  dsimp only at h ⊢
  obtain ⟨hK, hunit0, hdualNe, hdualSym, hFg, hFver, hFtn, hdispl, hprim, hpair, huniq⟩ := h
  -- Every coefficient of `F` is even (its parity exponent is `0`).
  have hFe : ∀ m : (ℕ ×ₗ Fin L) →₀ ℕ, ∃ w : ℤ,
      F m ∈ SupercommutativeRing.grading (A := A) (w, (0 : ZMod 2)) := by
    intro m
    exact ⟨6 - 2 * (dim : ℤ) - m.sum (fun j e => (e : ℤ) * (2 - (degree j.2 : ℤ) - 2 * (j.1 : ℤ))),
      hFg m⟩
  -- The primary loop of the coefficients of a primary `τ`, and the unit loop of `v`.
  let t0 : ℤ → Fin L → A := fun n a => if n = 0 then τ a else 0
  have ht0 : ∀ n a, t0 n a = if n = 0 then τ a else 0 := fun _ _ => rfl
  let v0 : ℤ → Fin L → A := fun n a => if 0 ≤ n then v n.toNat a else 0
  have hv0 : ∀ n a, v0 n a = if 0 ≤ n then v n.toNat a else 0 := fun _ _ => rfl
  -- Membership of `t0` in the neighbourhood part of `P`.
  have ht0_nhds : ∀ U ∈ nhds (0 : A), {j : ℤ × Fin L | t0 j.1 j.2 ∉ U}.Finite := by
    intro U hU
    have hU0 : (0 : A) ∈ U := mem_of_mem_nhds hU
    have hsub : {j : ℤ × Fin L | t0 j.1 j.2 ∉ U} ⊆
        Set.range (fun a : Fin L => ((0 : ℤ), a)) := by
      intro j hj
      rw [Set.mem_setOf_eq] at hj
      by_cases hj1 : j.1 = 0
      · rw [Set.mem_range]
        exact ⟨j.2, Prod.ext_iff.mpr ⟨hj1.symm, rfl⟩⟩
      · exfalso
        apply hj
        have e : t0 j.1 j.2 = 0 := by rw [ht0, if_neg hj1]
        rw [e]
        exact hU0
    exact Set.Finite.subset (Set.finite_range fun a : Fin L => ((0 : ℤ), a)) hsub
  -- Membership of `t0` in the graded-component part of `P`.
  have ht0_W : ∃ W : Finset (ℤ × ZMod 2), ∀ n a,
      t0 n a ∈ ⨆ w ∈ W,
        SupercommutativeRing.grading (A := A)
          (w.1 - (degree a : ℤ) - 2 * n, w.2 - (degree a : ZMod 2)) := by
    refine ⟨{(2, (0 : ZMod 2))}, fun n a => ?_⟩
    have hmem : SupercommutativeRing.grading (A := A)
        ((2 : ℤ) - (degree a : ℤ) - 2 * n, (0 : ZMod 2) - (degree a : ZMod 2))
        ≤ ⨆ w ∈ ({(2, (0 : ZMod 2))} : Finset (ℤ × ZMod 2)),
            SupercommutativeRing.grading (A := A)
              (w.1 - (degree a : ℤ) - 2 * n, w.2 - (degree a : ZMod 2)) :=
      le_iSup₂ (f := fun w (_ : w ∈ ({(2, (0 : ZMod 2))} : Finset (ℤ × ZMod 2))) =>
          SupercommutativeRing.grading (A := A)
            (w.1 - (degree a : ℤ) - 2 * n, w.2 - (degree a : ZMod 2)))
        (2, (0 : ZMod 2)) (Finset.mem_singleton_self (2, (0 : ZMod 2)))
    refine le_iff_mem_imp_mem.mp hmem ?_
    by_cases hn : n = 0
    · subst hn
      have h3 : ((2 : ℤ) - (degree a : ℤ) - 2 * 0, (0 : ZMod 2) - (degree a : ZMod 2))
          = (2 - (degree a : ℤ), -(degree a : ZMod 2)) := by
        ext <;> simp
      rw [ht0, if_pos rfl, h3]
      exact hτ a
    · rw [ht0, if_neg hn]
      exact AddSubgroup.zero_mem _
  have ht0_pos : (fun n a => if n < 0 then (0 : A) else t0 n a) = t0 := by
    funext n a
    show (if n < 0 then (0 : A) else t0 n a) = t0 n a
    by_cases hn : n < 0
    · rw [if_pos hn, ht0, if_neg (by omega : ¬ n = 0)]
    · rw [if_neg hn]
  have ht0_P : t0 ∈ {v |
      ((∀ U ∈ nhds (0 : A), {j : ℤ × Fin L | v j.1 j.2 ∉ U}.Finite) ∧
        ∃ W : Finset (ℤ × ZMod 2), ∀ (n : ℤ) (a : Fin L), v n a ∈
          ⨆ w ∈ W, SupercommutativeRing.grading (A := A)
            (w.1 - (degree a : ℤ) - 2 * n, w.2 - (degree a : ZMod 2))) ∧
        (fun n a => if n < 0 then (0 : A) else v n a) = v} :=
    ⟨⟨ht0_nhds, ht0_W⟩, ht0_pos⟩
  have ht0_disp : t0 ∈ {t |
      t ∈ {v |
        ((∀ U ∈ nhds (0 : A), {j : ℤ × Fin L | v j.1 j.2 ∉ U}.Finite) ∧
          ∃ W : Finset (ℤ × ZMod 2), ∀ (n : ℤ) (a : Fin L), v n a ∈
            ⨆ w ∈ W, SupercommutativeRing.grading (A := A)
              (w.1 - (degree a : ℤ) - 2 * n, w.2 - (degree a : ZMod 2))) ∧
          (fun n a => if n < 0 then (0 : A) else v n a) = v} ∧
        (∀ (n : ℤ) (a : Fin L), t n a ∈ SupercommutativeRing.grading (A := A)
          (2 - (degree a : ℤ) - 2 * n, (0 : ZMod 2) - (degree a : ZMod 2))) ∧
        ∀ (n : ℤ) (a : Fin L), IsTopologicallyNilpotent (t n a)} := by
    refine ⟨ht0_P, ?_, ?_⟩
    · intro n a
      rw [ht0]
      by_cases hn : n = 0
      · subst hn
        have h3 : ((2 : ℤ) - (degree a : ℤ) - 2 * 0, (0 : ZMod 2) - (degree a : ZMod 2))
            = (2 - (degree a : ℤ), -(degree a : ZMod 2)) := by
          ext <;> simp
        rw [if_pos rfl, h3]
        exact hτ a
      · rw [if_neg hn]
        exact AddSubgroup.zero_mem _
    · intro n a
      rw [ht0]
      by_cases hn : n = 0
      · rw [if_pos hn]
        subst hn
        exact hτn a
      · rw [if_neg hn]
        exact IsTopologicallyNilpotent.zero
  have ht0_prim : t0 ∈ {τ |
      τ ∈ {t |
        t ∈ {v |
          ((∀ U ∈ nhds (0 : A), {j : ℤ × Fin L | v j.1 j.2 ∉ U}.Finite) ∧
            ∃ W : Finset (ℤ × ZMod 2), ∀ (n : ℤ) (a : Fin L), v n a ∈
              ⨆ w ∈ W, SupercommutativeRing.grading (A := A)
                (w.1 - (degree a : ℤ) - 2 * n, w.2 - (degree a : ZMod 2))) ∧
            (fun n a => if n < 0 then (0 : A) else v n a) = v} ∧
          (∀ (n : ℤ) (a : Fin L), t n a ∈ SupercommutativeRing.grading (A := A)
            (2 - (degree a : ℤ) - 2 * n, (0 : ZMod 2) - (degree a : ZMod 2))) ∧
          ∀ (n : ℤ) (a : Fin L), IsTopologicallyNilpotent (t n a)} ∧
        ∀ (n : ℤ), n ≠ 0 → ∀ (a : Fin L), τ n a = 0} :=
    ⟨ht0_disp, fun n hn a => by rw [ht0, if_neg hn]⟩
  -- Membership of `v0` in the neighbourhood part of `P`.
  have hv0_nhds : ∀ U ∈ nhds (0 : A), {j : ℤ × Fin L | v0 j.1 j.2 ∉ U}.Finite := by
    intro U hU
    have hU0 : (0 : A) ∈ U := mem_of_mem_nhds hU
    have hsub : {j : ℤ × Fin L | v0 j.1 j.2 ∉ U} ⊆
        Set.image (fun jn : ℕ × Fin L => ((jn.1 : ℤ), jn.2)) {j : ℕ × Fin L | v j.1 j.2 ∉ U} := by
      intro j hj
      rw [Set.mem_setOf_eq] at hj
      by_cases hj1 : 0 ≤ j.1
      · have hto : (j.1.toNat : ℤ) = j.1 := Int.toNat_of_nonneg hj1
        refine ⟨(j.1.toNat, j.2), ?_, ?_⟩
        · show v j.1.toNat j.2 ∉ U
          have e : v0 j.1 j.2 = v j.1.toNat j.2 := by rw [hv0, if_pos hj1]
          rwa [e] at hj
        · show ((j.1.toNat : ℤ), j.2) = j
          rw [hto]
      · exfalso
        apply hj
        have e : v0 j.1 j.2 = 0 := by rw [hv0, if_neg (by omega : ¬ (0 : ℤ) ≤ j.1)]
        rwa [e]
    exact Set.Finite.subset (Set.Finite.image (fun jn : ℕ × Fin L => ((jn.1 : ℤ), jn.2)) (hvf U hU)) hsub
  have hv0_W : ∃ W : Finset (ℤ × ZMod 2), ∀ n a,
      v0 n a ∈ ⨆ w ∈ W,
        SupercommutativeRing.grading (A := A)
          (w.1 - (degree a : ℤ) - 2 * n, w.2 - (degree a : ZMod 2)) := by
    refine ⟨{(0, (0 : ZMod 2))}, fun n a => ?_⟩
    have hmem : SupercommutativeRing.grading (A := A)
        ((0 : ℤ) - (degree a : ℤ) - 2 * n, (0 : ZMod 2) - (degree a : ZMod 2))
        ≤ ⨆ w ∈ ({(0, (0 : ZMod 2))} : Finset (ℤ × ZMod 2)),
            SupercommutativeRing.grading (A := A)
              (w.1 - (degree a : ℤ) - 2 * n, w.2 - (degree a : ZMod 2)) :=
      le_iSup₂ (f := fun w (_ : w ∈ ({(0, (0 : ZMod 2))} : Finset (ℤ × ZMod 2))) =>
          SupercommutativeRing.grading (A := A)
            (w.1 - (degree a : ℤ) - 2 * n, w.2 - (degree a : ZMod 2)))
        (0, (0 : ZMod 2)) (Finset.mem_singleton_self (0, (0 : ZMod 2)))
    refine le_iff_mem_imp_mem.mp hmem ?_
    by_cases hn : 0 ≤ n
    · have hto : (n.toNat : ℤ) = n := Int.toNat_of_nonneg hn
      have e : v0 n a = v n.toNat a := by rw [hv0, if_pos hn]
      rw [e]
      have h4 : ((0 : ℤ) - (degree a : ℤ) - 2 * n, (0 : ZMod 2) - (degree a : ZMod 2))
          = (-(degree a : ℤ) - 2 * (n.toNat : ℤ), -(degree a : ZMod 2)) := by
        ext <;> simp [hto]
      rw [h4]
      exact hv n.toNat a
    · have e : v0 n a = 0 := by rw [hv0, if_neg (by omega : ¬ (0 : ℤ) ≤ n)]
      rw [e]
      exact AddSubgroup.zero_mem _
  have hv0_pos : (fun n a => if n < 0 then (0 : A) else v0 n a) = v0 := by
    funext n a
    show (if n < 0 then (0 : A) else v0 n a) = v0 n a
    by_cases hn : n < 0
    · rw [if_pos hn, hv0, if_neg (by omega : ¬ (0 : ℤ) ≤ n)]
    · rw [if_neg hn]
  have hv0_P : v0 ∈ {v |
      ((∀ U ∈ nhds (0 : A), {j : ℤ × Fin L | v j.1 j.2 ∉ U}.Finite) ∧
        ∃ W : Finset (ℤ × ZMod 2), ∀ (n : ℤ) (a : Fin L), v n a ∈
          ⨆ w ∈ W, SupercommutativeRing.grading (A := A)
            (w.1 - (degree a : ℤ) - 2 * n, w.2 - (degree a : ZMod 2))) ∧
        (fun n a => if n < 0 then (0 : A) else v n a) = v} :=
    ⟨⟨hv0_nhds, hv0_W⟩, hv0_pos⟩
  have hv0_small : ∀ n a,
      IsTopologicallyNilpotent ((v0 - fun (n : ℤ) (a : Fin L) => if n = 0 ∧ a = unitIndex then (1 : A) else 0) n a) := by
    intro n a
    show IsTopologicallyNilpotent (v0 n a - (if n = 0 ∧ a = unitIndex then (1 : A) else 0))
    by_cases hn : 0 ≤ n
    · rw [hv0, if_pos hn]
      have hto : (n.toNat : ℤ) = n := Int.toNat_of_nonneg hn
      by_cases hn0 : n = 0
      · subst hn0
        have e : (0 : ℤ).toNat = 0 := rfl
        rw [e]
        have hu : (if (0 : ℤ) = 0 ∧ a = unitIndex then (1 : A) else 0)
            = if (0 : ℕ) = 0 ∧ a = unitIndex then (1 : A) else 0 := by
          norm_num
        rw [hu]
        have hvn0 := hvn 0 a
        rw [show (0 : ℕ) = 0 from rfl] at hvn0
        exact hvn0
      · have hpos : 1 ≤ n.toNat := by
          have : (1 : ℤ) ≤ n := by omega
          omega
        rw [if_neg (by omega : ¬ (n = 0 ∧ a = unitIndex)), sub_zero]
        have hvn1 := hvn n.toNat a
        rw [if_neg (by omega : ¬ (n.toNat = 0 ∧ a = unitIndex)), sub_zero] at hvn1
        exact hvn1
    · rw [hv0, if_neg (by omega : ¬ (0 : ℤ) ≤ n), if_neg (by omega : ¬ (n = 0 ∧ a = unitIndex))]
      rw [sub_zero]
      exact IsTopologicallyNilpotent.zero
  have hv0_units : v0 ∈ {v |
      v ∈ {v |
        ((∀ U ∈ nhds (0 : A), {j : ℤ × Fin L | v j.1 j.2 ∉ U}.Finite) ∧
          ∃ W : Finset (ℤ × ZMod 2), ∀ (n : ℤ) (a : Fin L), v n a ∈
            ⨆ w ∈ W, SupercommutativeRing.grading (A := A)
              (w.1 - (degree a : ℤ) - 2 * n, w.2 - (degree a : ZMod 2))) ∧
          (fun n a => if n < 0 then (0 : A) else v n a) = v} ∧
        (∀ (n : ℤ) (a : Fin L), v n a ∈ SupercommutativeRing.grading (A := A)
          (0 - (degree a : ℤ) - 2 * n, (0 : ZMod 2) - (degree a : ZMod 2))) ∧
        ∀ (n : ℤ) (a : Fin L),
          IsTopologicallyNilpotent ((v - fun (n : ℤ) (a : Fin L) => if n = 0 ∧ a = unitIndex then (1 : A) else 0) n a)} := by
    refine ⟨hv0_P, ?_, hv0_small⟩
    intro n a
    by_cases hn : 0 ≤ n
    · have hto : (n.toNat : ℤ) = n := Int.toNat_of_nonneg hn
      have e : v0 n a = v n.toNat a := by rw [hv0, if_pos hn]
      rw [e]
      have h4 : ((0 : ℤ) - (degree a : ℤ) - 2 * n, (0 : ZMod 2) - (degree a : ZMod 2))
          = (-(degree a : ℤ) - 2 * (n.toNat : ℤ), -(degree a : ZMod 2)) := by
        ext <;> simp [hto]
      rw [h4]
      exact hv n.toNat a
    · have e : v0 n a = 0 := by rw [hv0, if_neg (by omega : ¬ (0 : ℤ) ≤ n)]
      rw [e]
      exact AddSubgroup.zero_mem _
  -- Apply the pairing clause: the graph of `t` is the loop of the primary solution.
  obtain ⟨ht_disp, hpt_eq, hptan⟩ := hpair t0 ht0_prim v0 hv0_units
  -- Local copies of the ruling's internal definitions, with the same bodies.
  let D' (j : ℕ ×ₗ Fin L) (f : ((ℕ ×ₗ Fin L) →₀ ℕ) → A) : ((ℕ ×ₗ Fin L) →₀ ℕ) → A := fun m =>
    let next := m + Finsupp.single j 1
    if (∀ j' : ℕ ×ₗ Fin L, (degree (ofLex j').2 : ZMod 2) = 1 → next j' ≤ 1) then
      let exponent := (degree j.2 : ZMod 2).val *
        m.sum (fun l e => if l < j then (degree l.2 : ZMod 2).val * e else 0)
      (-1 : A) ^ exponent * (m j + 1 : ℕ) * f next
    else 0
  let term' (f : ((ℕ ×ₗ Fin L) →₀ ℕ) → A) (t : ℤ → Fin L → A) (m : (ℕ ×ₗ Fin L) →₀ ℕ) : A :=
    f m * ((m.support.sort (· ≤ ·)).map fun j => t j.1 j.2 ^ m j).prod
  let eval' (f : ((ℕ ×ₗ Fin L) →₀ ℕ) → A) (t : ℤ → Fin L → A) : A := ∑' m, term' f t m
  let unit' : ℤ → Fin L → A := fun n a => if n = 0 ∧ a = unitIndex then 1 else 0
  let z' (v : ℤ → Fin L → A) : ℤ → Fin L → A := fun n a => v (n - 1) a
  let residue' (f : ℕ ×ₗ Fin L → A) : ℤ → Fin L → A := fun n b =>
    if n < 0 then
      let k := (-n - 1).toNat
      ∑ a, algebraMap K A (dualBasis (Pi.single a 1) b) *
        (-1 : A) ^ (k + (degree a : ZMod 2).val) * f (toLex (k, a))
    else 0
  let gradient' (t : ℤ → Fin L → A) : ℤ → Fin L → A := residue' fun j => eval' (D' j F) t
  let graph' (t : ℤ → Fin L → A) : ℤ → Fin L → A := z' unit' + t + gradient' t
  let pos' (v : ℤ → Fin L → A) : ℤ → Fin L → A := fun n a => if n < 0 then 0 else v n a
  let second' (t : ℤ → Fin L → A) (l : ℕ ×ₗ Fin L) : ℤ → Fin L → A :=
    residue' fun j => eval' (D' l (D' j F)) t
  let M' (τ : ℤ → Fin L → A) (v : ℤ → Fin L → A) : ℤ → Fin L → A :=
    v + fun n a => ∑' l : ℕ ×ₗ Fin L, v ((l.1 : ℕ)) l.2 * second' τ (toLex (0, l.2)) (n - (l.1 : ℤ)) a
  let pt : ℤ → Fin L → A := z' (M' t0 v0)
  let t : ℤ → Fin L → A := pos' pt - z' unit'
  have hptd : pt = graph' t := hpt_eq
  -- Part 1: summability of the Hessian blocks on primary monomials.
  have hhess : ∀ (t' : Fin L) (c : Fin L) (k : ℕ),
      Summable fun P : Fin L →₀ ℕ =>
        coordinateLeftDerivative (fun j => (degree (ofLex j).2 : ℤ)) (toLex (0, t'))
          (coordinateLeftDerivative (fun j => (degree (ofLex j).2 : ℤ)) (toLex (k, c)) F)
          (P.mapDomain fun i => toLex (0, i)) * superMonomial τ P := by
    intro t' c k
    have hs := (hdispl t0 ht0_disp).2.2.1 (toLex (k, c)) (toLex (0, t'))
    have hs2 := ruling_summable_of_primary_support τ _ hs
    refine hs2.congr fun P => ?_
    refine congrArg₂ (fun (x y : A) => x * y) ?_ rfl
    exact (ruling_leftDerivative_eq_coordinateLeftDerivative degree
        (D' (toLex (k, c)) F) (toLex (0, t'))
        (P.mapDomain fun i => toLex ((0 : ℕ), i))).trans
      (congrArg (fun (H : ((ℕ ×ₗ Fin L) →₀ ℕ) → A) =>
          coordinateLeftDerivative (fun j => (degree (ofLex j).2 : ℤ)) (toLex (0, t')) H
            (P.mapDomain fun i => toLex ((0 : ℕ), i)))
        (funext fun mm => ruling_leftDerivative_eq_coordinateLeftDerivative degree F
          (toLex (k, c)) mm))
  -- The displacement family of the point, written out.
  have hts : ∀ (k : ℕ) (a : Fin L),
      pt (k : ℤ) a - (if k = 1 ∧ a = unitIndex then (1 : A) else 0) = t (k : ℤ) a := by
    intro k a
    show pt (k : ℤ) a - (if k = 1 ∧ a = unitIndex then (1 : A) else 0)
      = (if (k : ℤ) < 0 then (0 : A) else pt (k : ℤ) a)
        - (if (k : ℤ) - 1 = 0 ∧ a = unitIndex then (1 : A) else 0)
    rw [if_neg (by omega : ¬ (k : ℤ) < 0)]
    congr 1
    exact (if_congr (by omega) rfl rfl).symm
  have htmem : (fun (k : ℕ) (a : Fin L) => pt (k : ℤ) a -
        (if k = 1 ∧ a = unitIndex then (1 : A) else 0))
      ∈ germDisplacements (A := A) (fun i => (degree i : ℤ)) := by
    refine (mem_germDisplacements_iff (deg := fun i => (degree i : ℤ)) _).mpr ⟨?_, ?_, ?_⟩
    · intro k a
      show pt (k : ℤ) a - (if k = 1 ∧ a = unitIndex then (1 : A) else 0)
        ∈ SupercommutativeRing.grading (A := A)
          (2 - (degree a : ℤ) - 2 * (k : ℤ), -((degree a : ℤ) : ZMod 2))
      rw [hts k a]
      have hw := ht_disp.2.1 (k : ℤ) a
      rw [zero_sub] at hw
      have hcast : ((degree a : ℤ) : ZMod 2) = (degree a : ZMod 2) :=
        Int.cast_natCast (degree a)
      rw [hcast]
      exact hw
    · intro k a
      show IsTopologicallyNilpotent (pt (k : ℤ) a -
        (if k = 1 ∧ a = unitIndex then (1 : A) else 0))
      rw [hts k a]
      exact ht_disp.2.2 (k : ℤ) a
    · intro U hU
      have hfin := ht_disp.1.1.1 U hU
      show {j : ℕ × Fin L |
          pt (↑j.1 : ℤ) j.2 - (if j.1 = 1 ∧ j.2 = unitIndex then (1 : A) else 0) ∉ U}.Finite
      have hpre : {j : ℕ × Fin L |
            pt (↑j.1 : ℤ) j.2 - (if j.1 = 1 ∧ j.2 = unitIndex then (1 : A) else 0) ∉ U}
          = (fun j : ℕ × Fin L => ((j.1 : ℤ), j.2)) ⁻¹'
            {j' : ℤ × Fin L | t j'.1 j'.2 ∉ U} := by
        ext j
        show pt ((j.1 : ℤ)) j.2 - (if j.1 = 1 ∧ j.2 = unitIndex then (1 : A) else 0) ∉ U
            ↔ t ((j.1 : ℤ)) j.2 ∉ U
        rw [hts j.1 j.2]
      rw [hpre]
      exact Set.Finite.preimage
        (fun j _ j' _ h => Prod.ext (Int.natCast_inj.mp (Prod.ext_iff.mp h).1)
          (Prod.ext_iff.mp h).2)
        hfin
  refine ⟨hhess, pt, ?hfg, ?hdisp, ?hg, ?hn, ?hhassum⟩
  -- Part 2: the point of the formal graph.
  · refine (mem_formalGermGraph_iff degree unitIndex _ F pt).mpr
      ⟨fun (k : ℕ) (a : Fin L) => pt (k : ℤ) a -
          (if k = 1 ∧ a = unitIndex then (1 : A) else 0), htmem, ?_⟩
    funext n b
    by_cases hn : 0 ≤ n
    · rw [germGraphPoint_of_nonneg degree unitIndex _ F _ hn]
      have hto : (n.toNat : ℤ) = n := Int.toNat_of_nonneg hn
      show pt ((n.toNat : ℤ)) b - (if n.toNat = 1 ∧ b = unitIndex then (1 : A) else 0)
          + (if n = 1 ∧ b = unitIndex then (1 : A) else 0) = pt n b
      rw [hts n.toNat b, hto, hptd]
      show t n b + (if n = 1 ∧ b = unitIndex then (1 : A) else 0)
        = unit' (n - 1) b + t n b + gradient' t n b
      have hg0 : gradient' t n b = 0 := by
        show (if n < 0 then
            let k := (-n - 1).toNat
            ∑ a, algebraMap K A (dualBasis (Pi.single a 1) b) *
              (-1 : A) ^ (k + (degree a : ZMod 2).val) *
              (fun j => eval' (D' j F) t) (toLex (k, a))
          else 0) = 0
        rw [if_neg (not_lt.mpr hn)]
      have hunit : unit' (n - 1) b = (if n = 1 ∧ b = unitIndex then (1 : A) else 0) := by
        show (if n - 1 = 0 ∧ b = unitIndex then (1 : A) else 0) = _
        exact if_congr (⟨fun ⟨h1, h2⟩ => ⟨by omega, h2⟩,
          fun ⟨h1, h2⟩ => ⟨by omega, h2⟩⟩ :
          (n - 1 = 0 ∧ b = unitIndex) ↔ (n = 1 ∧ b = unitIndex)) rfl rfl
      rw [hg0, add_zero, hunit]
      exact add_comm _ _
    · have hnlt : n < 0 := not_le.mp hn
      rw [germGraphPoint_of_neg degree unitIndex _ F _ hnlt, hptd]
      have hsumb : graph' t n b =
          ∑ a, algebraMap K A (dualBasis (Pi.single a 1) b) *
            (-1 : A) ^ ((-n - 1).toNat + (degree a : ZMod 2).val) *
            eval' (D' (toLex ((-n - 1).toNat, a)) F) t := by
        have hu : unit' (n - 1) b = 0 := if_neg (by omega)
        have htm : (pos' pt - z' unit') n b = 0 := by
          show (if n < 0 then (0 : A) else pt n b) - unit' (n - 1) b = 0
          rw [if_pos hnlt, hu, sub_zero]
        have hg : gradient' t n b =
            ∑ a, algebraMap K A (dualBasis (Pi.single a 1) b) *
              (-1 : A) ^ ((-n - 1).toNat + (degree a : ZMod 2).val) *
              eval' (D' (toLex ((-n - 1).toNat, a)) F) t := by
          show (if n < 0 then
              let k := (-n - 1).toNat
              ∑ a, algebraMap K A (dualBasis (Pi.single a 1) b) *
                (-1 : A) ^ (k + (degree a : ZMod 2).val) *
                (fun j => eval' (D' j F) t) (toLex (k, a))
            else 0) = _
          rw [if_pos hnlt]
        show unit' (n - 1) b + (pos' pt - z' unit') n b + gradient' t n b = _
        rw [hu, htm, zero_add, zero_add, hg]
      rw [hsumb]
      refine Finset.sum_congr rfl fun a _ => ?_
      have hmp := ruling_eval_leftDerivative_eq_germEvaluation (K := K) degree F hFe t
        (fun k' b => graph' t ((k' : ℤ)) b - (if k' = 1 ∧ b = unitIndex then (1 : A) else 0))
        (fun k' b => by rw [← hptd]; exact (hts k' b).symm) (toLex ((-n - 1).toNat, a))
      have hexp : (-1 : A) ^ ((-n - 1).toNat + degree a)
          = (-1 : A) ^ ((-n - 1).toNat + (degree a : ZMod 2).val) := by
        rw [ruling_zmod2_val,
          ruling_neg_one_pow_add_mod_two ((-n - 1).toNat) (degree a)]
      rw [hexp]
      congr 1
      congr 1
      exact hmp.symm
  -- Part 3: the literal displacement family (same proof as for the graph).
  · exact htmem
  -- Part 4: grading and neighbourhood-finiteness of the point.
  · intro n a
    rw [hptd]
    have hw := (hdispl _ ht_disp).2.2.2.2.1 n a
    rw [zero_sub] at hw
    exact hw
  · intro U hU
    rw [hptd]
    exact (hdispl _ ht_disp).2.2.2.1.1 U hU
  -- Part 5: the HasSum for the coefficients of the point.
  · intro n a
    have hv0eq : v0 (n - 1) a = (if 1 ≤ n then v (n - 1).toNat a else 0) := by
      show (if 0 ≤ n - 1 then v (n - 1).toNat a else 0) = _
      exact if_congr (by omega) rfl rfl
    -- The pointwise peel: goal summand at `(k, c)` equals the primary-solution summand.
    have hfe : ∀ (q : ℕ) (c c' : Fin L),
        eval' (D' (toLex (0, c)) (D' (toLex (q, c')) F)) t0 =
          ∑' P : Fin L →₀ ℕ,
            coordinateLeftDerivative (fun j => (degree (ofLex j).2 : ℤ))
              (toLex (0, c))
              (coordinateLeftDerivative (fun j => (degree (ofLex j).2 : ℤ))
                (toLex (q, c')) F)
              (P.mapDomain fun i => toLex ((0 : ℕ), i)) * superMonomial τ P := by
      intro q c c'
      refine (ruling_tsum_eq_of_primary_support τ _).trans (tsum_congr fun P => ?_)
      refine congrArg₂ (fun (x y : A) => x * y) ?_ rfl
      exact (ruling_leftDerivative_eq_coordinateLeftDerivative degree
          (D' (toLex (q, c')) F) (toLex (0, c))
          (P.mapDomain fun i => toLex ((0 : ℕ), i))).trans
        (congrArg (fun (H : ((ℕ ×ₗ Fin L) →₀ ℕ) → A) =>
            coordinateLeftDerivative (fun j => (degree (ofLex j).2 : ℤ))
              (toLex (0, c)) H (P.mapDomain fun i => toLex ((0 : ℕ), i)))
          (funext fun mm => ruling_leftDerivative_eq_coordinateLeftDerivative degree F
            (toLex (q, c')) mm))
    have hpeel : ∀ (k : ℕ) (c : Fin L),
        v0 ((k : ℤ)) c * (if (n - 1) - (k : ℤ) < 0 then
            ∑ c', algebraMap K A (dualBasis (Pi.single c' 1) a) *
              (-1 : A) ^ ((-((n - 1) - (k : ℤ)) - 1).toNat + (degree c' : ZMod 2).val) *
              eval' (D' (toLex (0, c)) (D' (toLex ((-((n - 1) - (k : ℤ)) - 1).toNat, c')) F)) t0
          else 0)
        = v k c * (if n ≤ (k : ℤ) then
            ∑ c', algebraMap K A (dualBasis (Pi.single c' 1) a) *
              (-1 : A) ^ (((k : ℤ) - n).toNat + degree c') *
              ∑' P, coordinateLeftDerivative (fun j => (degree (ofLex j).2 : ℤ))
                (toLex (0, c))
                (coordinateLeftDerivative (fun j => (degree (ofLex j).2 : ℤ))
                  (toLex ((((k : ℤ) - n).toNat, c'))) F)
                (P.mapDomain fun i => toLex ((0 : ℕ), i)) * superMonomial τ P
          else 0) := by
      intro k c
      have hv0c : v0 ((k : ℤ)) c = v k c := by
        show (if 0 ≤ (k : ℤ) then v ((k : ℤ).toNat) c else 0) = v k c
        rw [if_pos (by omega), Int.toNat_natCast]
      by_cases hk : n ≤ (k : ℤ)
      · rw [if_pos hk, hv0c]
        have hm : (n - 1) - (k : ℤ) < 0 := by omega
        rw [if_pos hm]
        rw [show (-((n - 1) - (k : ℤ)) - 1).toNat = ((k : ℤ) - n).toNat from by omega]
        congr 1
        refine Finset.sum_congr rfl fun c' _ => ?_
        rw [ruling_zmod2_val, ← ruling_neg_one_pow_add_mod_two
          (((k : ℤ) - n).toNat) (degree c')]
        rw [hfe ((k : ℤ) - n).toNat c c']
      · rw [if_neg hk, if_neg (by omega : ¬ (n - 1) - (k : ℤ) < 0), hv0c, mul_zero]
    have hsumm : Summable (fun l : ℕ × Fin L => v l.1 l.2 *
        (if n ≤ (l.1 : ℤ) then
          ∑ c', algebraMap K A (dualBasis (Pi.single c' 1) a) *
            (-1 : A) ^ ((((l.1 : ℤ) - n)).toNat + degree c') *
            ∑' P, coordinateLeftDerivative (fun j => (degree (ofLex j).2 : ℤ))
              (toLex (0, l.2))
              (coordinateLeftDerivative (fun j => (degree (ofLex j).2 : ℤ))
                (toLex ((((l.1 : ℤ) - n).toNat, c'))) F)
              (P.mapDomain fun i => toLex ((0 : ℕ), i)) * superMonomial τ P
        else 0)) := by
      have hs := ((hprim t0 ht0_prim).1 v0 hv0_P).1 (n - 1) a
      rw [← Equiv.summable_iff toLex] at hs
      refine hs.congr fun l => ?_
      obtain ⟨k, c⟩ := l
      exact hpeel k c
    have hpt : pt n a = v0 (n - 1) a + ∑' l : Lex (ℕ × Fin L),
        v0 ((l.1 : ℤ)) l.2 * (if (n - 1) - (l.1 : ℤ) < 0 then
          ∑ c', algebraMap K A (dualBasis (Pi.single c' 1) a) *
            (-1 : A) ^ ((-((n - 1) - (l.1 : ℤ)) - 1).toNat + (degree c' : ZMod 2).val) *
            eval' (D' (toLex (0, l.2))
              (D' (toLex ((-((n - 1) - (l.1 : ℤ)) - 1).toNat, c')) F)) t0
        else 0) := rfl
    have ht2 : (∑' l : ℕ × Fin L, v l.1 l.2 * (if n ≤ (l.1 : ℤ) then
            ∑ c', algebraMap K A (dualBasis (Pi.single c' 1) a) *
              (-1 : A) ^ ((((l.1 : ℤ)) - n).toNat + degree c') *
              ∑' P, coordinateLeftDerivative (fun j => (degree (ofLex j).2 : ℤ))
                (toLex (0, l.2))
                (coordinateLeftDerivative (fun j => (degree (ofLex j).2 : ℤ))
                  (toLex ((((l.1 : ℤ) - n).toNat, c'))) F)
                (P.mapDomain fun i => toLex ((0 : ℕ), i)) * superMonomial τ P
          else 0))
        = ∑' l : Lex (ℕ × Fin L),
            v0 ((l.1 : ℤ)) l.2 * (if (n - 1) - (l.1 : ℤ) < 0 then
              ∑ c', algebraMap K A (dualBasis (Pi.single c' 1) a) *
                (-1 : A) ^ ((-((n - 1) - (l.1 : ℤ)) - 1).toNat + (degree c' : ZMod 2).val) *
                eval' (D' (toLex (0, l.2))
                  (D' (toLex ((-((n - 1) - (l.1 : ℤ)) - 1).toNat, c')) F)) t0
            else 0) := by
      rw [tsum_congr (fun l : ℕ × Fin L => (hpeel l.1 l.2).symm)]
      exact (Equiv.tsum_eq toLex
        (fun l : Lex (ℕ × Fin L) => v0 ((l.1 : ℕ) : ℤ) l.2 *
          (if (n - 1) - (l.1 : ℤ) < 0 then
            ∑ c', algebraMap K A (dualBasis (Pi.single c' 1) a) *
              (-1 : A) ^ ((-((n - 1) - (l.1 : ℤ)) - 1).toNat + (degree c' : ZMod 2).val) *
              eval' (D' (toLex (0, l.2))
                (D' (toLex ((-((n - 1) - (l.1 : ℤ)) - 1).toNat, c')) F)) t0
          else 0))).symm
    have heq : (∑' l : ℕ × Fin L, v l.1 l.2 * (if n ≤ (l.1 : ℤ) then
            ∑ c', algebraMap K A (dualBasis (Pi.single c' 1) a) *
              (-1 : A) ^ ((((l.1 : ℤ)) - n).toNat + degree c') *
              ∑' P, coordinateLeftDerivative (fun j => (degree (ofLex j).2 : ℤ))
                (toLex (0, l.2))
                (coordinateLeftDerivative (fun j => (degree (ofLex j).2 : ℤ))
                  (toLex ((((l.1 : ℤ) - n).toNat, c'))) F)
                (P.mapDomain fun i => toLex ((0 : ℕ), i)) * superMonomial τ P
          else 0))
        = pt n a - (if 1 ≤ n then v (n - 1).toNat a else 0) := by
      rw [ht2, hpt, hv0eq]
      abel
    rw [← heq]
    exact hsumm.hasSum

end HodgeAtoms

