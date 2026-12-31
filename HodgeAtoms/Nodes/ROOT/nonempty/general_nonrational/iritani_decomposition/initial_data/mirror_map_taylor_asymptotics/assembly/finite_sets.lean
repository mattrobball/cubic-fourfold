module

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Basic.Complex.Basic
import TauCeti.Algebra.BigOperators.Finprod
import Mathlib.Tactic
import Mathlib.Data.Finsupp.Weight

/-!
# Finiteness bookkeeping for the composed mirror maps
-/

public section

noncomputable section

namespace HodgeAtoms

/-- Finitely many families of `N` polynomials have only finitely many nonzero coefficients. -/
theorem polynomialFrame_coeff_support_finite {N : ℕ} {A R : Type*} [Finite A] [Semiring R]
    (p : A → Fin N → Polynomial R) :
    {a : Fin N ×ₗ ℕ | ∃ α : A, (p α a.1).coeff a.2 ≠ 0}.Finite := by
  have h1 : {a : Fin N ×ₗ ℕ | ∃ α : A, (p α a.1).coeff a.2 ≠ 0} ⊆
      ⋃ α : A, ⋃ i : Fin N,
        (fun n => (toLex (i, n) : Fin N ×ₗ ℕ)) '' ((p α i).support : Set ℕ) := by
    rintro a ⟨α, h2⟩
    exact Set.mem_iUnion.mpr ⟨α, Set.mem_iUnion.mpr ⟨a.1, a.2,
      Finset.mem_coe.mpr (Polynomial.mem_support_iff.mpr h2), rfl⟩⟩
  exact (Set.finite_iUnion fun α => Set.finite_iUnion fun i =>
    (Finset.finite_toSet _).image _).subset h1

/-- A family over `ℤ` which vanishes at negative integers has finite support as soon as its
restriction to the natural numbers has. -/
theorem int_support_finite_of_nat {V : Type*} [Zero V] (f : ℤ → V)
    (h0 : ∀ k < 0, f k = 0) (h1 : (Function.support fun k : ℕ => f k).Finite) :
    (Function.support f).Finite := by
  refine (h1.image fun k : ℕ => (k : ℤ)).subset fun k hk => ?_
  rcases lt_or_ge k 0 with hk0 | hk0
  · exact absurd (h0 k hk0) hk
  · refine ⟨k.toNat, ?_, Int.toNat_of_nonneg hk0⟩
    show f (k.toNat : ℤ) ≠ 0
    rw [Int.toNat_of_nonneg hk0]
    exact hk

/-- An exponent of total order zero is trivial. -/
theorem superExponent_eq_of_order_lt_one {A B : Type*} (ν : (A →₀ ℕ) × Finset B)
    (h : ν.1.sum (fun _ n => n) + ν.2.card < 1) : ν = (0, ∅) := by
  obtain ⟨e, s⟩ := ν
  have he : e = 0 := (Finsupp.degree_eq_zero_iff e).mp
    (by have : e.degree = e.sum (fun _ n => n) := rfl
        have h' : e.sum (fun _ n => n) + s.card < 1 := h
        omega)
  have hs : s = ∅ := Finset.card_eq_zero.mp
    (by have h' : e.sum (fun _ n => n) + s.card < 1 := h
        omega)
  rw [he, hs]

/-- The finite sum attached to a natural exponent only sees finitely many exponents, when it is a
combination of finitely many polynomials. -/
theorem polynomial_combination_support_finite {B V : Type*} [AddCommGroup V] [Module ℂ V]
    (c : B → ℂ) (hc : (Function.support c).Finite)
    (p : B → ℕ → V) (hp : ∀ m, (Function.support (p m)).Finite) :
    (Function.support fun k : ℕ => ∑ᶠ m, c m • p m k).Finite := by
  refine (hc.biUnion fun m _ => hp m).subset fun k hk => ?_
  obtain ⟨m, hm⟩ := TauCeti.exists_ne_zero_of_finsum_ne_zero hk
  exact Set.mem_iUnion₂.mpr ⟨m, left_ne_zero_of_smul hm, right_ne_zero_of_smul hm⟩

end HodgeAtoms
