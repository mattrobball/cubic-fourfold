module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.child1.finite_bulk_series_helpers
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.countable_super_polynomial_algebra_public.monomialBidegree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign
public import Mathlib.Data.Finsupp.Multiset
public import Mathlib.Data.Multiset.Sort
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.countable_super_polynomial_algebra.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.koszul_word
import Mathlib.Data.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.Ring.Parity

public section

namespace HodgeAtoms

open scoped Classical

set_option autoImplicit false
set_option cleanup.letToHave false

local notation "Pos" => {a : ℕ // 0 < a}

/-- On multi-indices with no repeated odd coordinate, the bulk index map is injective. -/
theorem bulkIndexEmbedInjectiveOnGood
    {J : Type} [LinearOrder J] (enum : J ≃ Pos) (d : Pos → ℕ) :
    Set.InjOn (embedBulkIndex d enum.toEmbedding)
      {m : J →₀ ℕ | ∀ j : J, Odd (d (enum j)) → m j ≤ 1} := by
  classical
  have hmd : ∀ (n : J →₀ ℕ) (i : J),
      Finsupp.mapDomain enum.toEmbedding n (enum i) = n i := by
    intro n i
    exact Finsupp.mapDomain_apply_of_injective
      (f := (enum : J → Pos)) enum.injective n i
  intro m₁ hm₁ m₂ hm₂ heq
  rw [embedBulkIndex_eq, embedBulkIndex_eq] at heq
  have h1 : ∀ a : {a : Pos // Even (d a)},
      Finsupp.mapDomain enum.toEmbedding m₁ a.1 =
        Finsupp.mapDomain enum.toEmbedding m₂ a.1 :=
    fun a => congrArg (fun p => p.1 a) heq
  have h2 : ∀ a : {a : Pos // Odd (d a)},
      a.1 ∈ (Finsupp.mapDomain enum.toEmbedding m₁).support ↔
        a.1 ∈ (Finsupp.mapDomain enum.toEmbedding m₂).support := by
    intro a
    have h : (a.1 ∈ (Finsupp.mapDomain enum.toEmbedding m₁).support) =
        (a.1 ∈ (Finsupp.mapDomain enum.toEmbedding m₂).support) := by
      have h0 := congrArg (fun p => a ∈ p.2) heq
      simpa only [Finset.mem_subtype] using h0
    exact h.to_iff
  ext i
  rw [← hmd m₁ i, ← hmd m₂ i]
  by_cases he : Even (d (enum i))
  · exact h1 ⟨enum i, he⟩
  · have ho : Odd (d (enum i)) := Nat.not_even_iff_odd.mp he
    have hl1 : Finsupp.mapDomain enum.toEmbedding m₁ (enum i) ≤ 1 := by
      rw [hmd m₁ i]
      exact hm₁ i ho
    have hl2 : Finsupp.mapDomain enum.toEmbedding m₂ (enum i) ≤ 1 := by
      rw [hmd m₂ i]
      exact hm₂ i ho
    have hiff : Finsupp.mapDomain enum.toEmbedding m₁ (enum i) ≠ 0 ↔
        Finsupp.mapDomain enum.toEmbedding m₂ (enum i) ≠ 0 := by
      simpa only [Finsupp.mem_support_iff] using h2 ⟨enum i, ho⟩
    omega

/-- Every bulk index is the image of a good multi-index under `embedBulkIndex`. -/
theorem bulkIndexEmbedSurjective
    {J : Type} [LinearOrder J] (enum : J ≃ Pos) (d : Pos → ℕ)
    (ν : ({a : Pos // Even (d a)} →₀ ℕ) × Finset {a : Pos // Odd (d a)}) :
    ∃ m : J →₀ ℕ, (∀ j : J, Odd (d (enum j)) → m j ≤ 1) ∧
      embedBulkIndex d enum.toEmbedding m = ν := by
  classical
  rcases ν with ⟨e, S⟩
  let n' : Pos →₀ ℕ :=
    Finsupp.mapDomain (Subtype.val : {a : Pos // Even (d a)} → Pos) e +
      ∑ s ∈ S, Finsupp.single (s.1 : Pos) 1
  let m : J →₀ ℕ := Finsupp.domCongr enum.symm n'
  have hm_apply : ∀ j : J, m j = n' (enum j) := by
    intro j
    have h : m = Finsupp.equivMapDomain (enum.symm : Pos ≃ J) n' := by
      dsimp only [m]
      exact Finsupp.domCongr_apply (enum.symm : Pos ≃ J) n'
    rw [h, Finsupp.equivMapDomain_apply]
    simp
  have hmap : Finsupp.mapDomain enum.toEmbedding m = n' := by
    ext a
    obtain ⟨j, rfl⟩ := enum.surjective a
    have h := Finsupp.mapDomain_apply_of_injective
      (f := (enum.toEmbedding : J → Pos)) enum.toEmbedding.injective m j
    exact h.trans (hm_apply j)
  have hsub_even : n'.subtypeDomain (fun j : Pos => Even (d j)) = e := by
    ext a
    rw [Finsupp.subtypeDomain_apply]
    have hodd0 : (∑ s ∈ S, Finsupp.single (s.1 : Pos) (1 : ℕ)) a.1 = 0 := by
      rw [Finsupp.finsetSum_apply]
      refine Finset.sum_eq_zero fun s _ => ?_
      refine Finsupp.single_eq_of_ne fun h => ?_
      have hodd : Odd (d a.1) := h ▸ s.2
      exact (Nat.not_odd_iff_even.mpr a.2) hodd
    dsimp only [n']
    rw [Finsupp.add_apply,
      Finsupp.mapDomain_apply_of_injective
        (f := (Subtype.val : {a : Pos // Even (d a)} → Pos)) Subtype.val_injective e a,
      hodd0, add_zero]
  have hn'_odd_eval : ∀ a : {x : Pos // Odd (d x)},
      n' a.1 = if a ∈ S then 1 else 0 := by
    intro a
    have heven0 :
        Finsupp.mapDomain (Subtype.val : {x : Pos // Even (d x)} → Pos) e a.1 = 0 := by
      rw [Finsupp.mapDomain_apply]
      have hsum0 : (e.sum fun x n => Finsupp.single x.1 n a.1) = 0 := by
        rw [Finsupp.sum]
        refine Finset.sum_eq_zero fun x _ => ?_
        refine Finsupp.single_eq_of_ne fun h => ?_
        have hev : Even (d a.1) := h ▸ x.2
        exact (Nat.not_odd_iff_even.mpr hev) a.2
      exact hsum0
    have hsumS : (∑ s ∈ S, Finsupp.single (s.1 : Pos) (1 : ℕ)) a.1 =
        if a ∈ S then 1 else 0 := by
      rw [Finsupp.finsetSum_apply]
      simp only [Finsupp.single_apply, Subtype.val_inj, Finset.sum_ite_eq']
    dsimp only [n']
    rw [Finsupp.add_apply, heven0, zero_add, hsumS]
  have hsub_odd :
      n'.support.subtype (fun j : Pos => Odd (d j)) = S := by
    ext a
    rw [Finset.mem_subtype, Finsupp.mem_support_iff, hn'_odd_eval a]
    by_cases ha : a ∈ S <;> simp [ha]
  refine ⟨m, ?_, ?_⟩
  · intro j hj
    rw [hm_apply j]
    have h : n' (enum j) =
        if (⟨enum j, hj⟩ : {x : Pos // Odd (d x)}) ∈ S then 1 else 0 :=
      hn'_odd_eval ⟨enum j, hj⟩
    rw [h]
    split_ifs <;> omega
  · rw [embedBulkIndex_eq, hmap]
    change (n'.subtypeDomain (fun j : Pos => Even (d j)),
      n'.support.subtype (fun j : Pos => Odd (d j))) = (e, S)
    rw [hsub_even, hsub_odd]

/-- The bidegree of the bulk index of a good multi-index, written as sums over its support. -/
theorem bulkIndexEmbedMonomialBidegree
    {J : Type} [LinearOrder J] (enum : J ≃ Pos) (d : Pos → ℕ)
    {m : J →₀ ℕ} (hm : ∀ j : J, Odd (d (enum j)) → m j ≤ 1) :
    CountableSuperPolynomialAlgebra.monomialBidegree d
        (embedBulkIndex d enum.toEmbedding m) =
      (m.sum (fun a n => (n : ℤ) * (2 - (d (enum a) : ℤ))),
       ((m.sum (fun a n => n * d (enum a)) : ℕ) : ZMod 2)) := by
  classical
  let n' : Pos →₀ ℕ := Finsupp.mapDomain enum.toEmbedding m
  have hdef : n' = Finsupp.mapDomain enum.toEmbedding m := rfl
  have hmd : ∀ (n : J →₀ ℕ) (i : J),
      Finsupp.mapDomain enum.toEmbedding n (enum i) = n i := by
    intro n i
    exact Finsupp.mapDomain_apply_of_injective
      (f := (enum : J → Pos)) enum.injective n i
  have hsupp : n'.support = m.support.image enum := by
    dsimp only [n']
    exact Finsupp.mapDomain_support_of_injective
      (f := (enum : J → Pos)) enum.injective m
  have hn'_odd : ∀ a ∈ n'.support, Odd (d a) → n' a = 1 := by
    intro a ha ho
    have ha' : a ∈ m.support.image enum := by rwa [hsupp] at ha
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha'
    have hne : m i ≠ 0 := by
      rw [← hmd m i]
      exact Finsupp.mem_support_iff.mp ha
    have hle : m i ≤ 1 := hm i ho
    rw [hmd m i]
    omega
  rw [CountableSuperPolynomialAlgebra.monomialBidegree_def, embedBulkIndex_eq, ← hdef]
  apply Prod.ext
  · change (∑ a ∈ (n'.subtypeDomain (fun j : Pos => Even (d j))).support,
        (n' a.1 : ℤ) * (2 - (d a.1 : ℤ))) +
      (∑ a ∈ n'.support.subtype (fun j : Pos => Odd (d j)),
        (2 - (d a.1 : ℤ))) =
      ∑ i ∈ m.support, (m i : ℤ) * (2 - (d (enum i) : ℤ))
    have hev_eq : ∑ a ∈ (n'.subtypeDomain (fun j : Pos => Even (d j))).support,
          (n' a.1 : ℤ) * (2 - (d a.1 : ℤ)) =
        ∑ a ∈ n'.support.filter (fun j : Pos => Even (d j)),
          (n' a : ℤ) * (2 - (d a : ℤ)) :=
      Finset.sum_nbij Subtype.val
        (fun a ha => Finset.mem_filter.mpr
          ⟨Finsupp.mem_support_iff.mpr (by
            simpa only [Finsupp.subtypeDomain_apply] using Finsupp.mem_support_iff.mp ha),
           a.2⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun a ha => ⟨⟨a, (Finset.mem_filter.mp ha).2⟩,
          Finsupp.mem_support_iff.mpr (by
            rw [Finsupp.subtypeDomain_apply]
            exact Finsupp.mem_support_iff.mp (Finset.mem_filter.mp ha).1),
          rfl⟩)
        (fun _ _ => rfl)
    have hodd_eq : ∑ a ∈ n'.support.subtype (fun j : Pos => Odd (d j)),
          (2 - (d a.1 : ℤ)) =
        ∑ a ∈ n'.support.filter (fun j : Pos => ¬Even (d j)),
          (n' a : ℤ) * (2 - (d a : ℤ)) :=
      Finset.sum_nbij Subtype.val
        (fun a ha => Finset.mem_filter.mpr
          ⟨Finset.mem_subtype.mp ha, Nat.not_even_iff_odd.mpr a.2⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun a ha => ⟨⟨a, Nat.not_even_iff_odd.mp (Finset.mem_filter.mp ha).2⟩,
          Finset.mem_subtype.mpr (Finset.mem_filter.mp ha).1, rfl⟩)
        (fun a ha => by
          rw [hn'_odd a.1 (Finset.mem_subtype.mp ha) a.2, Nat.cast_one, one_mul])
    rw [hev_eq, hodd_eq, Finset.sum_filter_add_sum_filter_not, hsupp,
      Finset.sum_image (fun _ _ _ _ h => enum.injective h)]
    exact Finset.sum_congr rfl fun i _ => by rw [hmd m i]
  · change ((n'.support.subtype (fun j : Pos => Odd (d j))).card : ZMod 2) =
      ((m.sum (fun a n => n * d (enum a)) : ℕ) : ZMod 2)
    have hcard : ((n'.support.subtype (fun j : Pos => Odd (d j))).card : ZMod 2) =
        ∑ a ∈ n'.support.filter (fun j : Pos => Odd (d j)), (1 : ZMod 2) := by
      rw [show ((n'.support.subtype (fun j : Pos => Odd (d j))).card : ZMod 2) =
          ∑ _a ∈ n'.support.subtype (fun j : Pos => Odd (d j)), (1 : ZMod 2) by simp]
      exact Finset.sum_nbij Subtype.val
        (fun a ha => Finset.mem_filter.mpr
          ⟨Finset.mem_subtype.mp ha, a.2⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun a ha => ⟨⟨a, (Finset.mem_filter.mp ha).2⟩,
          Finset.mem_subtype.mpr (Finset.mem_filter.mp ha).1, rfl⟩)
        (fun _ _ => rfl)
    rw [hcard, Finset.sum_filter]
    have hsum_eq : ∑ a ∈ n'.support, (if Odd (d a) then (1 : ZMod 2) else 0) =
        ∑ a ∈ n'.support, (n' a : ZMod 2) * (d a : ZMod 2) := by
      refine Finset.sum_congr rfl fun a ha => ?_
      by_cases ho : Odd (d a)
      · rw [ite_eq_left ho, hn'_odd a ha ho, Nat.cast_one, one_mul,
          ho.natCast_zmod_two]
      · have he : Even (d a) := Nat.not_odd_iff_even.mp ho
        rw [ite_eq_right ho, he.natCast_zmod_two, mul_zero]
    rw [hsum_eq, hsupp, Finset.sum_image (fun _ _ _ _ h => enum.injective h)]
    have hrewrite :
        (∑ i ∈ m.support, (n' (enum i) : ZMod 2) * (d (enum i) : ZMod 2)) =
          ∑ i ∈ m.support, (m i : ZMod 2) * (d (enum i) : ZMod 2) :=
      Finset.sum_congr rfl fun i _ => by rw [hmd m i]
    rw [hrewrite]
    symm
    change ((∑ i ∈ m.support, m i * d (enum i) : ℕ) : ZMod 2) =
      ∑ i ∈ m.support, (m i : ZMod 2) * (d (enum i) : ZMod 2)
    rw [Nat.cast_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [Nat.cast_mul]

/-- The Koszul sign of the word sorted in `J` and transported along `enum` squares to one. -/
theorem bulkKoszulSignEnumSortMulSelf
    {J : Type} [LinearOrder J] (enum : J ≃ Pos) (d : Pos → ℕ) (m : J →₀ ℕ) :
    (bulkKoszulSign (fun b : Pos => (d b : ℤ))
        (enum ∘ (m.toMultiset.sort (· ≤ ·)).get)) *
      (bulkKoszulSign (fun b : Pos => (d b : ℤ))
        (enum ∘ (m.toMultiset.sort (· ≤ ·)).get)) = 1 := by
  exact HodgeAtoms.QRR.bulkKoszulSign_mul_self
    (fun b : Pos => (d b : ℤ))
    (enum ∘ (m.toMultiset.sort (· ≤ ·)).get)

end HodgeAtoms
