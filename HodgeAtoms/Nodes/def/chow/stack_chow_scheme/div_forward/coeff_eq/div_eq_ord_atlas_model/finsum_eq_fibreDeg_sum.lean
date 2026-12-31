module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators

public section

open Finset

namespace HodgeAtoms.Stack

universe u

set_option linter.style.haveILetI false in
/-- Reindexing a finite double sum by the fibres of an attachment map: if over
each index `i` the value `o i` is the `resdeg`-weighted sum of the orders `ordD`
of the attached divisors, the orders vanish off a finset `S` of divisors, and for
every divisor `D` the value `fibreDeg D` is the sum of residue degrees over the
pairs attached to `D`, then the sum of the `o i` is the fibre-degree-weighted sum
of the orders over `S`. -/
theorem finsum_eq_sum_fibreDeg {I : Type u} [Finite I] {Q : I → Type u} (hfinQ : ∀ i, Finite (Q i))
    {DIndex : Type (u + 1)} (attach : ∀ i, Q i → DIndex) (ordD : DIndex → ℤ)
    (resdeg : ∀ i, Q i → ℤ) (fibreDeg : DIndex → ℤ) (S : Finset DIndex)
    (hord0 : ∀ D ∉ S, ordD D = 0)
    (hfibre : ∀ D, fibreDeg D =
      ∑ᶠ q : {q : Σ i, Q i // attach q.1 q.2 = D}, resdeg q.val.1 q.val.2)
    (oi : I → ℤ) (hform : ∀ i, oi i = ∑ᶠ t : Q i, resdeg i t * ordD (attach i t)) :
    (∑ᶠ i, oi i) = ∑ D ∈ S, fibreDeg D * ordD D := by
  classical
  haveI : ∀ i, Fintype (Q i) := fun i => Fintype.ofFinite _
  haveI : Fintype I := Fintype.ofFinite _
  have huniv : (Finset.univ : Finset (Σ i, Q i)) =
      Finset.univ.sigma (fun _ => Finset.univ) := by
    ext ⟨i, t⟩
    simp
  have hL : (∑ᶠ i, oi i) = ∑ q : Σ i, Q i, ordD (attach q.1 q.2) * resdeg q.1 q.2 := by
    have step1 : (∑ᶠ i, oi i) = ∑ i, ∑ t, ordD (attach i t) * resdeg i t := by
      rw [finsum_eq_sum_of_fintype]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hform i, finsum_eq_sum_of_fintype]
      refine Finset.sum_congr rfl fun t _ => mul_comm _ _
    rw [step1, Finset.sum_sigma', ← huniv]
  have hR : ∀ D, fibreDeg D * ordD D =
      ∑ q ∈ Finset.univ.filter (fun q : Σ i, Q i => attach q.1 q.2 = D),
        ordD D * resdeg q.1 q.2 := by
    intro D
    have huniv_sub : (Finset.univ : Finset {q : Σ i, Q i // attach q.1 q.2 = D}) =
        Finset.subtype _ Finset.univ := by
      ext ⟨q, hq⟩
      simp
    rw [hfibre D, finsum_eq_sum_of_fintype, Finset.sum_mul, huniv_sub,
      Finset.sum_subtype_eq_sum_filter (fun q : Σ i, Q i => resdeg q.1 q.2 * ordD D)]
    refine Finset.sum_congr rfl fun q _ => mul_comm _ _
  have hfilter : (∑ q : Σ i, Q i, ordD (attach q.1 q.2) * resdeg q.1 q.2) =
      ∑ q ∈ Finset.univ.filter (fun q : Σ i, Q i => attach q.1 q.2 ∈ S),
        ordD (attach q.1 q.2) * resdeg q.1 q.2 := by
    refine (Finset.sum_subset (Finset.filter_subset _ _) fun q _ hq => ?_).symm
    rw [Finset.mem_filter] at hq
    have hnot : attach q.1 q.2 ∉ S := fun hmem => hq ⟨Finset.mem_univ q, hmem⟩
    rw [hord0 _ hnot, zero_mul]
  rw [hL, Finset.sum_congr rfl (fun D _ => hR D), hfilter,
    ← Finset.sum_fiberwise_of_maps_to (t := S)
      (g := fun q : Σ i, Q i => attach q.1 q.2)
      (fun q hq => (Finset.mem_filter.mp hq).2)]
  refine Finset.sum_congr rfl fun D hD => ?_
  have hfin : (Finset.univ.filter (fun q : Σ i, Q i => attach q.1 q.2 ∈ S)).filter
        (fun q : Σ i, Q i => attach q.1 q.2 = D) =
      Finset.univ.filter (fun q : Σ i, Q i => attach q.1 q.2 = D) := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h
      exact h.2
    · intro h
      exact ⟨h ▸ hD, h⟩
  rw [hfin]
  refine Finset.sum_congr rfl fun q hq => ?_
  rw [(Finset.mem_filter.mp hq).2]

end HodgeAtoms.Stack
