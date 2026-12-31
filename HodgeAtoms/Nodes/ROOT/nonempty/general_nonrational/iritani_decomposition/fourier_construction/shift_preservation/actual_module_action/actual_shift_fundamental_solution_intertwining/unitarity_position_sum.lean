module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Data.Finsupp.Multiset
public import Mathlib.Data.List.Permutation
public import Mathlib.Data.List.FinRange
import TauCeti.Data.Fintype.Fiber
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.BigOperators.GroupWithZero.Action

public import HodgeAtoms.Nodes.change.descendant_bulk_coefficient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution
import HodgeAtoms.Nodes.change.descendant_bulk_coefficient.words.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.unitarity_reindex
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.sign
import Mathlib.Data.Finsupp.Weight

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign
public import Mathlib.Data.Multiset.Sort
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.bulk_qde_trr_sign
import Mathlib.Algebra.Order.BigOperators.Group.Finset

public section

namespace HodgeAtoms

open scoped BigOperators Classical

/-- Summing a word evaluation over permutations of the positions counts every
distinct word with the product of its letter factorials. -/
theorem bulk_position_sum {I R : Type*} [DecidableEq I] [AddCommMonoid R]
    {n : ℕ} (f : Fin n → I) (m : I →₀ ℕ)
    (hf : (List.ofFn f : Multiset I) = m.toMultiset) (F : List I → R) :
    (∑ σ : Equiv.Perm (Fin n), F (List.ofFn (f ∘ σ))) =
      (m.prod fun _ a => a.factorial) • ∑ w ∈ m.toMultiset.toList.permutations.toFinset, F w := by
  have hu (g : Fin n → I) : Finset.univ.val.map g = (List.ofFn g : Multiset I) := by
    have h : (List.finRange n).toFinset = Finset.univ := by ext i; simp
    rw [List.ofFn_eq_map, ← Multiset.map_coe, ← h, List.toFinset_val,
      (List.nodup_finRange n).dedup]
  have hm : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))),
      List.ofFn (f ∘ σ) ∈ m.toMultiset.toList.permutations.toFinset := by
    intro σ _
    rw [List.mem_toFinset, List.mem_permutations, ← Multiset.coe_eq_coe,
      Multiset.coe_toList, ← hf]
    exact Multiset.coe_eq_coe.mpr (Equiv.Perm.ofFn_comp_perm σ f)
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun σ : Equiv.Perm (Fin n) => List.ofFn (f ∘ σ)) hm (fun σ => F (List.ofFn (f ∘ σ))), Finset.smul_sum]
  refine Finset.sum_congr rfl fun w hw => ?_
  rw [List.mem_toFinset, List.mem_permutations, ← Multiset.coe_eq_coe,
    Multiset.coe_toList] at hw
  have hwlen : w.length = n := by
    have h := congrArg Multiset.card (hw.trans hf.symm)
    simpa using h
  obtain ⟨g, rfl⟩ : ∃ g : Fin n → I, List.ofFn g = w := by
    exact (show ∀ k, w.length = k → ∃ g : Fin k → I, List.ofFn g = w from
      fun k hk => by subst k; exact ⟨w.get, List.ofFn_get w⟩) n hwlen
  have hc := Nat.card_subtype_equiv_of_map_univ_eq ((hu g).trans hw) ((hu f).trans hf)
  have hs : m.toMultiset.toFinset = m.support := by
    ext i
    simp
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, hs] at hc
  simp only [Finsupp.count_toMultiset] at hc
  refine Eq.trans (Finset.sum_congr rfl (fun σ hσ =>
    congrArg F (Finset.mem_filter.mp hσ).2)) ?_
  rw [Finset.sum_const]
  refine congrArg (fun k : ℕ => k • F (List.ofFn g)) (Eq.trans ?_ hc)
  refine congrArg Finset.card (Finset.filter_congr fun σ _ => ?_)
  exact List.ofFn_injective.eq_iff.trans funext_iff

/-- A squarefree list of labels mapping onto a multiset yields the
factorial-weighted sum over its distinct words. -/
theorem bulk_word_polarization {I J R : Type*} [DecidableEq I] [DecidableEq J]
    [AddCommMonoid R] (e : J → I) (v : J →₀ ℕ) (hv : ∀ j, v j ≤ 1) (F : List I → R) :
    (∑ w ∈ v.toMultiset.toList.permutations.toFinset, F (w.map e)) =
      ((v.mapDomain e).prod fun _ a => a.factorial) •
        ∑ w ∈ (v.mapDomain e).toMultiset.toList.permutations.toFinset, F w := by
  have h1 : (v.prod fun _ a => a.factorial) = 1 := by
    refine Finset.prod_eq_one fun j hj => ?_
    have hj' := Finsupp.mem_support_iff.mp hj
    have := hv j
    simp only [show v j = 1 by omega, Nat.factorial_one]
  have hf : (List.ofFn v.toMultiset.toList.get : Multiset J) = v.toMultiset := by
    rw [List.ofFn_get, Multiset.coe_toList]
  have hg : (List.ofFn (e ∘ v.toMultiset.toList.get) : Multiset I) =
      (v.mapDomain e).toMultiset := by
    rw [← List.map_ofFn, ← Multiset.map_coe, hf, Finsupp.toMultiset_map]
  have h := bulk_position_sum _ v hf (fun w => F (w.map e))
  rw [h1, one_smul] at h
  rw [← h, ← bulk_position_sum _ _ hg F]
  simp only [List.map_ofFn, Function.comp_assoc]


variable {I J : Type*} [LinearOrder I] [LinearOrder J]
  (e : J → I) (o : I → Bool)
  (he : ∀ i j, o (e i) = true → o (e j) = true → (e i < e j ↔ i < j))
  (v : J →₀ ℕ) (hv : ∀ j, v j ≤ 1)
  (hm : ∀ i, o i = true → v.mapDomain e i ≤ 1)

include he hv hm in
/-- Collapsing labelled occurrences multiplies the descendant coefficient
by the multiplicity factorials, provided the odd labels retain their order. -/
theorem descendantBulkCoefficient_polarization
    {R : Type*} [AddCommGroup R] [Module ℚ R] (F : List I → R) :
    descendantBulkCoefficient (o ∘ e) v (fun w => F (w.map e)) =
      ((v.mapDomain e).prod fun _ a => a.factorial) •
        descendantBulkCoefficient o (v.mapDomain e) F := by
  have hinv (w : List J) :
      monomialInversionCount o (w.map e) = monomialInversionCount (o ∘ e) w := by
    rw [monomialInversionCount_eq_tails, monomialInversionCount_eq_tails]
    induction w with
    | nil => simp
    | cons a xs ih =>
      simp only [List.map_cons, List.tails_cons, List.sum_cons, ih, Function.comp_apply]
      by_cases ha : o (e a) = true
      · rw [ite_eq_left ha, ite_eq_left ha, List.countP_map]
        have hfun : (fun i => o i && decide (i < e a)) ∘ e =
            (fun i => o (e i) && decide (i < a)) := by
          funext i
          cases hi : o (e i) with
          | false => simp [hi]
          | true => simp [hi, he i a hi ha]
        rw [hfun]
      · simp [ha]
  have hc : (v.mapDomain e).toMultiset.toList.countP o = v.toMultiset.toList.countP (o ∘ e) := by
    rw [toMultiset_toList_countP_eq, toMultiset_toList_countP_eq, toMultiset_countP_mapDomain]
    rfl
  have hl : (v.mapDomain e).toMultiset.toList.length = v.toMultiset.toList.length := by
    rw [← Finsupp.toMultiset_map]
    simp
  rw [descendantBulkCoefficient_eq_sum_words _ _ _ (by
        rintro ⟨j, -, -, hj⟩; exact (not_lt_of_ge (hv j)) hj),
    descendantBulkCoefficient_eq_sum_words _ _ _ (by
        rintro ⟨i, -, hi, hh⟩; exact (not_lt_of_ge (hm i hi)) hh),
    hl, hc, smul_comm (_ : ℕ) (_ : ℚ),
    ← bulk_word_polarization e v hv]
  simp only [hinv]

include he hv hm in
/-- The fundamental solution at distinct slots is the coefficient after
identifying their labels, scaled by the factorials of the resulting exponents. -/
theorem genusZeroFundamentalSolution_polarization
    {A H D : Type*} [CommRing A] [Algebra ℚ A] [AddCommGroup H] [Module A H]
    [Zero D] [DecidableEq D] (B : H ≃ₗ[A] Module.Dual A H) (x : I → H)
    (cor : D → ℕ → List H → Module.Dual A H) (a : H) (p : Bool) (d : D) (k : ℕ) :
    genusZeroFundamentalSolution B (x ∘ e) (o ∘ e) cor a p d v k =
      ((v.mapDomain e).prod fun _ n => n.factorial) •
        genusZeroFundamentalSolution B x o cor a p d (v.mapDomain e) k := by
  have hz : v.mapDomain e = 0 ↔ v = 0 := by
    rw [← Finsupp.degree_eq_zero_iff, Finsupp.degree_mapDomain, Finsupp.degree_eq_zero_iff]
  have hc : (v.mapDomain e).toMultiset.toList.countP o = v.toMultiset.toList.countP (o ∘ e) := by
    rw [toMultiset_toList_countP_eq, toMultiset_toList_countP_eq, toMultiset_countP_mapDomain]
    rfl
  cases k with
  | zero =>
    simp only [genusZeroFundamentalSolution_zero, hz]
    by_cases h : d = 0 ∧ v = 0
    · simp [h.1, h.2]
    · simp [h]
  | succ k =>
    rw [genusZeroFundamentalSolution_succ, genusZeroFundamentalSolution_succ, hc]
    simp only [hz]
    split
    · rw [smul_zero]
    · have h := descendantBulkCoefficient_polarization e o he v hv hm
        (fun w => cor d k (a :: w.map x))
      simp only [List.map_map] at h
      rw [h, map_nsmul, smul_comm]


include he in
/-- The split-word Koszul sign is unchanged when only even letters coalesce. -/
theorem bulkKoszulSign_polarization (a b : J →₀ ℕ) :
    bulkKoszulSign (fun i => if o i then 1 else 0)
      (((a.mapDomain e).toMultiset.sort (· ≤ ·) ++ (b.mapDomain e).toMultiset.sort (· ≤ ·)).get) =
    bulkKoszulSign (fun j => if o (e j) then 1 else 0)
      ((a.toMultiset.sort (· ≤ ·) ++ b.toMultiset.sort (· ≤ ·)).get) := by
  rw [bulkQDETRRCrossSign, bulkQDETRRCrossSign]
  congr 1
  rw [Finsupp.sum_mapDomain_index (fun i => zero_mul _) (fun i n k => add_mul n k _)]
  refine Finsupp.sum_congr fun j _ => ?_
  congr 1
  rw [Finsupp.sum_mapDomain_index (by intro; simp) (by intro i n k; rw [ite_add_ite, add_zero])]
  refine Finsupp.sum_congr fun i _ => ?_
  cases hi : o (e i) <;> cases hj : o (e j) <;> simp [Int.not_odd_zero]
  exact if_congr (he i j hi hj) rfl rfl

/-- Give a distinct slot to every occurrence, retaining the order of the odd labels. -/
theorem bulk_ordered_slots (m : I →₀ ℕ) (h : ∀ i, o i = true → m i ≤ 1) :
    ∃ (n : ℕ) (f : Fin n → I) (u : Fin n →₀ ℕ), (∀ i, u i = 1) ∧ u.mapDomain f = m ∧
      ∀ i j, o (f i) = true → o (f j) = true → (f i < f j ↔ i < j) := by
  let l := m.toMultiset.sort (· ≤ ·)
  let f := l.get
  let u := Multiset.toFinsupp (Finset.univ : Finset (Fin l.length)).val
  have hu (i : Fin l.length) : u i = 1 := by
    exact (Multiset.toFinsupp_apply _ _).trans (Multiset.count_univ i)
  have hf : u.mapDomain f = m := by
    rw [← Finsupp.toMultiset_toFinsupp (u.mapDomain f), ← Finsupp.toMultiset_map,
      show u.toMultiset = Finset.univ.val from Multiset.toFinsupp_toMultiset _]
    have hl : Finset.univ.val.map f = (l : Multiset I) := by simp [f]
    rw [hl, Multiset.sort_eq, Finsupp.toMultiset_toFinsupp]
  refine ⟨l.length, f, u, hu, hf, ?_⟩
  have mono : Monotone f := fun _ _ hij => (Multiset.pairwise_sort _ _).rel_get_of_le hij
  intro i j hi _
  refine ⟨fun hij => lt_of_not_ge fun hji => hij.not_ge (mono hji),
    fun hij => (mono hij.le).lt_of_ne ?_⟩
  intro heq
  have hb := h (f i) hi
  rw [← hf, Finsupp.mapDomain_apply_eq_sum] at hb
  have hsub : ({i,j} : Finset (Fin l.length)) ⊆ u.support.filter (fun k => f k = f i) := by
    intro k hk
    rw [Finset.mem_filter, Finsupp.mem_support_iff, hu]
    rcases Finset.mem_insert.mp hk with rfl | hk
    · exact ⟨one_ne_zero, rfl⟩
    · exact ⟨one_ne_zero, (congrArg f (Finset.mem_singleton.mp hk)).trans heq.symm⟩
  have hh := (Finset.sum_le_sum_of_subset (f := fun k => u k) hsub).trans hb
  rw [Finset.sum_pair hij.ne, hu, hu] at hh
  omega

end HodgeAtoms
