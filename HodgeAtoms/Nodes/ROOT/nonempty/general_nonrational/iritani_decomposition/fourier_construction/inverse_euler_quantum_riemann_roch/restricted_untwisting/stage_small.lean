module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.poly_order
import HodgeAtoms.Nodes.«def».qrr_admissible_completion.polynomial_filtration_private.helpers_1

public section

namespace HodgeAtoms.QRR

variable {Γ J : Type} [AddCommMonoid Γ] (ω : Γ → ℝ) (degx : J → ℤ) (pos : J → ℕ)

/-- The elements of the stage `P / I_(n+1)` that vanish in the first stage `P / I_1`. -/
noncomputable def stageSmall (n : ℕ) : AddSubgroup (Stage ω degx pos n) :=
  (Submodule.toAddSubgroup (filtration ω degx pos 0)).map
    (Ideal.Quotient.mk (filtration ω degx pos n)).toAddMonoidHom

theorem mem_stageSmall_iff (n : ℕ) (x : Stage ω degx pos n) : x ∈ stageSmall ω degx pos n ↔
    ∃ p ∈ filtration ω degx pos 0, Ideal.Quotient.mk (filtration ω degx pos n) p = x := Iff.rfl

theorem stageSmall_mul (n : ℕ) (x y : Stage ω degx pos n) (hx : x ∈ stageSmall ω degx pos n) :
    x * y ∈ stageSmall ω degx pos n := by
  rw [mem_stageSmall_iff] at *
  obtain ⟨p, hp, rfl⟩ := hx
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective y
  exact ⟨p * q, Ideal.mul_mem_right q _ hp, map_mul _ p q⟩

theorem stageSmall_smul (n : ℕ) (c : ℂ) (x : Stage ω degx pos n)
    (hx : x ∈ stageSmall ω degx pos n) : c • x ∈ stageSmall ω degx pos n := by
  rw [Algebra.smul_def, Algebra.commutes]
  exact stageSmall_mul ω degx pos n _ _ hx

theorem stageLambda_mem_stageSmall (n k : ℕ) (hk : k ≠ 0) :
    stageLambda (Γ := Γ) ω degx pos n k ∈ stageSmall ω degx pos n := by
  rw [mem_stageSmall_iff]
  refine ⟨polyMonomial Γ degx k 0, ?_, rfl⟩
  have e : polyMonomial Γ degx k 0 = polyMonomial Γ degx (0 + 1) 0 * polyMonomial Γ degx (k - 1) 0 := by
    rw [polyMonomial_mul, add_zero, show 0 + 1 + (k - 1) = k by omega]
  rw [e]
  have h : polyMonomial Γ degx (0 + 1) 0 ∈
      TwoSidedIdeal.span (filtrationGenerators ω degx pos (0 + 1)) :=
    TwoSidedIdeal.subset_span (Or.inl rfl)
  exact (TwoSidedIdeal.span (filtrationGenerators ω degx pos (0 + 1))).mul_mem_right _ _ h

variable {ω} in
/-- Long products of small elements vanish. -/
theorem stageSmall_prod (hω : ∀ d e, ω (d + e) = ω d + ω e) (hω0 : ∀ d, 0 ≤ ω d) (n : ℕ)
    (l : List (Stage ω degx pos n)) (hl : 3 * (n + 1) ≤ l.length)
    (h : ∀ x ∈ l, x ∈ stageSmall ω degx pos n) : l.prod = 0 := by
  have key : ∀ l : List (Stage ω degx pos n), (∀ x ∈ l, x ∈ stageSmall ω degx pos n) →
      ∃ p ∈ polyOrder ω degx (l.length : ℝ),
        Ideal.Quotient.mk (filtration ω degx pos n) p = l.prod := by
    intro l
    induction l with
    | nil =>
      intro _
      refine ⟨1, ?_, by rw [map_one, List.prod_nil]⟩
      rw [List.length_nil, Nat.cast_zero]
      exact mem_polyOrder_zero degx hω hω0 1
    | cons x l ih =>
      intro hx
      obtain ⟨p, hp, hpl⟩ := ih fun y hy => hx y (List.mem_cons_of_mem _ hy)
      obtain ⟨q, hq, hqx⟩ := (mem_stageSmall_iff ω degx pos n x).mp (hx x List.mem_cons_self)
      refine ⟨q * p, ?_, by rw [map_mul, hpl, hqx, List.prod_cons]⟩
      have h1 := polyOrder_mul ω degx hω (filtration_zero_le_polyOrder degx pos hω hω0 q hq) hp
      rw [List.length_cons, Nat.cast_add, Nat.cast_one, add_comm]
      exact h1
  obtain ⟨p, hp, hpl⟩ := key l h
  rw [← hpl, Ideal.Quotient.eq_zero_iff_mem]
  refine polyOrder_le_filtration degx pos n p (polyOrder_anti ω degx ?_ hp)
  exact_mod_cast hl

/-- A compatible family that vanishes in the first stage has small members. -/
theorem stageSmall_of_transition (x : ∀ n, Stage ω degx pos n)
    (hx : ∀ n, stageTransition ω degx pos n (x (n + 1)) = x n) (h0 : x 0 = 0) (n : ℕ) :
    x n ∈ stageSmall ω degx pos n := by
  have key : ∀ (n : ℕ) (p : Poly Γ degx), Ideal.Quotient.mk (filtration ω degx pos n) p = x n →
      Ideal.Quotient.mk (filtration ω degx pos 0) p = x 0 := by
    intro n
    induction n with
    | zero => exact fun p h => h
    | succ n ih =>
      intro p h
      refine ih p ?_
      rw [← hx n, ← h]
      rfl
  obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (x n)
  rw [mem_stageSmall_iff]
  exact ⟨p, Ideal.Quotient.eq_zero_iff_mem.mp ((key n p hp).trans h0), hp⟩

end HodgeAtoms.QRR
