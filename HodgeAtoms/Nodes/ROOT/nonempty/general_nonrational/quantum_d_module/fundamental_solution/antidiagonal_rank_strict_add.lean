module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Order.Antidiag.Prod

public section

namespace HodgeAtoms

/-- The strict rank step for antidiagonals in a cancellative, pointed additive
commutative monoid: if `b ≠ 0`, then `a` has strictly fewer first components of
antidiagonal decompositions than `a + b`. Every decomposition of `a` gives one
of `a + b` by adding `b` to the second component, and `a + b` itself (with
second component `0`) is a new first component, since `(a + b) + y = a` would
give `b + y = 0` by cancellation, forcing `b = 0` by pointedness. This is the
rank inequality used for finite support in the fundamental solution
invertibility proof, stated for a general monoid `D`. -/
@[blueprint "antidiagonal_rank_strict_add"]
theorem antidiagonalRankStrictAdd {D : Type*} [AddCommMonoid D] [IsCancelAdd D]
    [DecidableEq D] [Finset.HasAntidiagonal D]
    (hPointed : ∀ d₁ d₂ : D, d₁ + d₂ = 0 → d₁ = 0) (a b : D) (hb : b ≠ 0) :
    ((Finset.antidiagonal a).image Prod.fst).card <
      ((Finset.antidiagonal (a + b)).image Prod.fst).card := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  constructor
  · intro x hx
    rw [Finset.mem_image] at hx ⊢
    obtain ⟨p, hp, rfl⟩ := hx
    have hp' : p.1 + p.2 = a := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    refine ⟨(p.1, p.2 + b), ?_, rfl⟩
    rw [Finset.HasAntidiagonal.mem_antidiagonal]
    calc p.1 + (p.2 + b) = (p.1 + p.2) + b := (add_assoc p.1 p.2 b).symm
      _ = a + b := by rw [hp']
  · intro hEq
    have hmem : a + b ∈ (Finset.antidiagonal (a + b)).image Prod.fst := by
      rw [Finset.mem_image]
      refine ⟨(a + b, 0), ?_, rfl⟩
      rw [Finset.HasAntidiagonal.mem_antidiagonal]
      simp
    have hmem' : a + b ∈ (Finset.antidiagonal a).image Prod.fst := by
      rw [hEq]
      exact hmem
    rw [Finset.mem_image] at hmem'
    obtain ⟨p, hp, hp1⟩ := hmem'
    have hp' : p.1 + p.2 = a := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    have hcalc : a + (b + p.2) = a := by
      calc a + (b + p.2) = (a + b) + p.2 := (add_assoc a b p.2).symm
        _ = p.1 + p.2 := by rw [← hp1]
        _ = a := hp'
    have h0 : b + p.2 = 0 := add_left_cancel (by rw [add_zero]; exact hcalc)
    exact hb (hPointed b p.2 h0)

end HodgeAtoms
