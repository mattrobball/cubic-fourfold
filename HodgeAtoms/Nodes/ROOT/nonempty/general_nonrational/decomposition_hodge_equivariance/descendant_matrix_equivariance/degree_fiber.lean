module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Order.Antidiag.Finsupp
public import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Fintype.BigOperators

public section

namespace HodgeAtoms

/-- Summing all bulk monomials of a given degree at a fixed basis label and
lattice point is a finite sum over the corresponding antidiagonal. -/
theorem finsum_bulk_degree_fiber
    {I L K R : Type*} [Fintype K] [LinearOrder K] [AddCommMonoid R]
    (b : I × L × ℕ) (f : I × L × (K →₀ ℕ) → R) :
    let π := fun x : I × L × (K →₀ ℕ) => (x.1, x.2.1, x.2.2.degree)
    Finite {x // π x = b} ∧
      (∑ᶠ x : {x // π x = b}, f x.val) =
        ∑ m ∈ Finset.finsuppAntidiag (Finset.univ : Finset K) b.2.2, f (b.1, b.2.1, m) := by
  classical
  rcases b with ⟨i, l, d⟩
  intro π
  let s := Finset.finsuppAntidiag (Finset.univ : Finset K) d
  let T := {x // π x = (i, l, d)}
  let j : s → T := fun m =>
    ⟨(i, l, m.val), by
      have h : m.val.degree = d := (Finset.mem_finsuppAntidiag'.mp m.property).1
      exact congrArg (fun e => (i, l, e)) h⟩
  have hj : Function.Bijective j := by
    constructor
    · exact fun x y e => Subtype.ext (congrArg (fun t : T => t.val.2.2) e)
    · rintro ⟨⟨i', l', m⟩, h⟩
      change (i', l', m.degree) = (i, l, d) at h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, hd⟩ := h
      exact ⟨⟨m, Finset.mem_finsuppAntidiag'.mpr ⟨hd, Finset.subset_univ _⟩⟩, rfl⟩
  let e := Equiv.ofBijective j hj
  let : Finite T := Finite.of_equiv s e
  let : Fintype T := Fintype.ofFinite _
  refine ⟨inferInstance, ?_⟩
  rw [finsum_eq_sum_of_fintype, ← e.sum_comp]
  exact Finset.sum_coe_sort s (fun m => f (i, l, m))

end HodgeAtoms
