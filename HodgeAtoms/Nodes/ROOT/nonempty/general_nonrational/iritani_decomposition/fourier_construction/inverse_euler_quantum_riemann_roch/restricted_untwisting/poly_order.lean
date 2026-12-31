module

public import HodgeAtoms.Nodes.«def».qrr_admissible_completion.coefficient_ring_public.poly_algebraMap_mem
public import HodgeAtoms.Nodes.«def».qrr_normalized_twist.qrr_operator_public.stageLambda
import HodgeAtoms.Nodes.«def».qrr_admissible_completion.polynomial_filtration_private.helpers_1
import HodgeAtoms.Nodes.«def».qrr_normalized_twist.qrr_operator_private.helpers_0
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness.api
import HodgeAtoms.Nodes.«def».qrr_admissible_completion.polynomial_filtration_public.polyVar.api
import Mathlib.Algebra.Algebra.Operations
import Mathlib.Tactic.Linarith

public section

open scoped TensorProduct

namespace HodgeAtoms.QRR

variable {Γ J : Type} [AddCommMonoid Γ] (ω : Γ → ℝ) (degx : J → ℤ) (pos : J → ℕ)

/-- The span of the monomials `λ⁻ᵃ Q^d x_(j_1) ⋯ x_(j_m)` with `a + ω d + m ≥ k`. -/
noncomputable def polyOrder (k : ℝ) : Submodule ℂ (Poly Γ degx) :=
  Submodule.span ℂ {p | ∃ (a : ℕ) (d : Γ) (ℓ : List J), k ≤ a + ω d + ℓ.length ∧
    p = polyMonomial Γ degx a d * (ℓ.map (polyVar Γ degx)).prod}

theorem polyOrder_def (k : ℝ) : polyOrder ω degx k =
    Submodule.span ℂ {p | ∃ (a : ℕ) (d : Γ) (ℓ : List J), k ≤ a + ω d + ℓ.length ∧
      p = polyMonomial Γ degx a d * (ℓ.map (polyVar Γ degx)).prod} := by rfl

theorem polyOrder_mul (hω : ∀ d e, ω (d + e) = ω d + ω e) {j k : ℝ} {x y : Poly Γ degx}
    (hx : x ∈ polyOrder ω degx j) (hy : y ∈ polyOrder ω degx k) :
    x * y ∈ polyOrder ω degx (j + k) := by
  have h := Submodule.mul_mem_mul hx hy
  rw [polyOrder_def, polyOrder_def, Submodule.span_mul_span] at h
  rw [polyOrder_def]
  refine Submodule.span_mono ?_ h
  rintro _ ⟨_, ⟨a, d, ℓ, h1, rfl⟩, _, ⟨b, e, ℓ', h2, rfl⟩, rfl⟩
  refine ⟨a + b, d + e, ℓ ++ ℓ', ?_, ?_⟩
  · rw [hω, List.length_append]
    push_cast
    linarith
  · have hc := polyMonomial_comm degx b e (ℓ.map (polyVar Γ degx)).prod
    calc polyMonomial Γ degx a d * (ℓ.map (polyVar Γ degx)).prod *
          (polyMonomial Γ degx b e * (ℓ'.map (polyVar Γ degx)).prod) =
        polyMonomial Γ degx a d * ((ℓ.map (polyVar Γ degx)).prod * polyMonomial Γ degx b e) *
          (ℓ'.map (polyVar Γ degx)).prod := by simp only [mul_assoc]
      _ = polyMonomial Γ degx a d * polyMonomial Γ degx b e *
          ((ℓ.map (polyVar Γ degx)).prod * (ℓ'.map (polyVar Γ degx)).prod) := by
        rw [← hc]
        simp only [mul_assoc]
      _ = _ := by rw [polyMonomial_mul, List.map_append, List.prod_append]

theorem polyOrder_anti {j k : ℝ} (h : j ≤ k) : polyOrder ω degx k ≤ polyOrder ω degx j := by
  rw [polyOrder_def, polyOrder_def]
  refine Submodule.span_mono ?_
  rintro _ ⟨a, d, ℓ, h1, rfl⟩
  exact ⟨a, d, ℓ, le_trans h h1, rfl⟩

theorem polyMonomial_zero_zero : polyMonomial Γ degx 0 0 = 1 := by rfl

/-- A subalgebra containing the monomials `λ⁻ᵃ Q^d` and the variables is everything. -/
theorem poly_mem_subalgebra (S : Subalgebra ℂ (Poly Γ degx))
    (h1 : ∀ a d, polyMonomial Γ degx a d ∈ S) (h2 : ∀ j, polyVar Γ degx j ∈ S)
    (x : Poly Γ degx) : x ∈ S := by
  let S' : Subalgebra ℂ (AddMonoidAlgebra ℂ (ℕ × Γ) ⊗[ℂ] BulkSuperPolynomialAlgebra ℂ degx) := S
  let il : AddMonoidAlgebra ℂ (ℕ × Γ) →ₐ[ℂ]
      AddMonoidAlgebra ℂ (ℕ × Γ) ⊗[ℂ] BulkSuperPolynomialAlgebra ℂ degx :=
    Algebra.TensorProduct.includeLeft
  let ir : BulkSuperPolynomialAlgebra ℂ degx →ₐ[ℂ]
      AddMonoidAlgebra ℂ (ℕ × Γ) ⊗[ℂ] BulkSuperPolynomialAlgebra ℂ degx :=
    Algebra.TensorProduct.includeRight
  let el : MvPolynomial {j : J // Even (degx j)} ℂ →ₐ[ℂ] BulkSuperPolynomialAlgebra ℂ degx :=
    Algebra.TensorProduct.includeLeft
  let er : ExteriorAlgebra ℂ ({j : J // Odd (degx j)} →₀ ℂ) →ₐ[ℂ]
      BulkSuperPolynomialAlgebra ℂ degx := Algebra.TensorProduct.includeRight
  have hl : ∀ f, il f ∈ S' := by
    intro f
    induction f using AddMonoidAlgebra.induction_linear with
    | zero => rw [map_zero]; exact S'.zero_mem
    | add x y hx hy => rw [map_add]; exact S'.add_mem hx hy
    | single m r =>
      have h : (AddMonoidAlgebra.single m r : AddMonoidAlgebra ℂ (ℕ × Γ)) =
          r • AddMonoidAlgebra.single m (1 : ℂ) := by
        rw [AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
      rw [h, map_smul]
      exact S'.smul_mem (h1 m.1 m.2) r
  have hv : ∀ j, ir (bulkGenerator ℂ degx j) ∈ S' := by
    intro j
    have h := h2 j
    rw [polyVar_eq] at h
    exact h
  have hm : ∀ g, ir (el g) ∈ S' := by
    intro g
    induction g using MvPolynomial.induction_on with
    | C a =>
      rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, AlgHom.commutes]
      exact S'.algebraMap_mem a
    | add p q hp hq => rw [map_add, map_add]; exact S'.add_mem hp hq
    | mul_X p i hp =>
      rw [map_mul, map_mul]
      refine S'.mul_mem hp ?_
      have h := hv i.1
      rw [bulkGenerator_def, dif_pos i.2] at h
      exact h
  have ho : ∀ g, ir (er g) ∈ S' := by
    intro g
    induction g using ExteriorAlgebra.induction with
    | algebraMap r =>
      rw [AlgHom.commutes, AlgHom.commutes]
      exact S'.algebraMap_mem r
    | ι m =>
      induction m using Finsupp.induction_linear with
      | zero => rw [map_zero, map_zero, map_zero]; exact S'.zero_mem
      | add x y hx hy => rw [map_add, map_add, map_add]; exact S'.add_mem hx hy
      | single j r =>
        rw [← Finsupp.smul_single_one, map_smul, map_smul, map_smul]
        refine S'.smul_mem ?_ r
        have h := hv j.1
        rw [bulkGenerator_def, dif_neg (Int.not_even_iff_odd.mpr j.2)] at h
        exact h
    | mul a b ha hb => rw [map_mul, map_mul]; exact S'.mul_mem ha hb
    | add a b ha hb => rw [map_add, map_add]; exact S'.add_mem ha hb
  have key : ∀ y : AddMonoidAlgebra ℂ (ℕ × Γ) ⊗[ℂ] BulkSuperPolynomialAlgebra ℂ degx, y ∈ S' := by
    intro y
    induction y using TensorProduct.induction_on with
    | zero => exact S'.zero_mem
    | add a b ha hb => exact S'.add_mem ha hb
    | tmul f b =>
      induction b using TensorProduct.induction_on with
      | zero => rw [TensorProduct.tmul_zero]; exact S'.zero_mem
      | add a b ha hb => rw [TensorProduct.tmul_add]; exact S'.add_mem ha hb
      | tmul g h =>
        have e : f ⊗ₜ[ℂ] (g ⊗ₜ[ℂ] h) = il f * ir (el g) * ir (er h) := by
          simp only [il, ir, el, er, Algebra.TensorProduct.includeLeft_apply,
            Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
            mul_one]
        rw [e]
        exact S'.mul_mem (S'.mul_mem (hl f) (hm g)) (ho h)
  exact key x

variable {ω} (hω : ∀ d e, ω (d + e) = ω d + ω e) (hω0 : ∀ d, 0 ≤ ω d)

include hω hω0 in
theorem mem_polyOrder_zero (x : Poly Γ degx) : x ∈ polyOrder ω degx 0 := by
  have hgen : ∀ a d (ℓ : List J), polyMonomial Γ degx a d * (ℓ.map (polyVar Γ degx)).prod ∈
      polyOrder ω degx 0 := fun a d ℓ => by
    rw [polyOrder_def]
    refine Submodule.subset_span ⟨a, d, ℓ, ?_, rfl⟩
    have := hω0 d
    positivity
  have h1 : (1 : Poly Γ degx) ∈ polyOrder ω degx 0 := by
    have h := hgen 0 0 []
    rwa [polyMonomial_zero_zero, List.map_nil, List.prod_nil, mul_one] at h
  refine poly_mem_subalgebra degx ((polyOrder ω degx 0).toSubalgebra h1 fun x y hx hy => ?_)
    (fun a d => ?_) (fun j => ?_) x
  · have h := polyOrder_mul ω degx hω hx hy
    rwa [add_zero] at h
  · have h := hgen a d []
    rw [List.map_nil, List.prod_nil, mul_one] at h
    exact h
  · have h := hgen 0 0 [j]
    rw [polyMonomial_zero_zero, one_mul, List.map_singleton, List.prod_singleton] at h
    exact h

include hω hω0 in
/-- The first ideal of the filtration consists of elements of order at least `1`. -/
theorem filtration_zero_le_polyOrder (x : Poly Γ degx) (hx : x ∈ filtration ω degx pos 0) :
    x ∈ polyOrder ω degx 1 := by
  have hx' : x ∈ TwoSidedIdeal.span (filtrationGenerators ω degx pos (0 + 1)) := hx
  refine TwoSidedIdeal.span_induction (p := fun x _ => x ∈ polyOrder ω degx 1) (fun y hy => ?_)
    (zero_mem _) (fun x y _ _ hx hy => add_mem hx hy) (fun x _ hx => neg_mem hx)
    (fun a x _ hx => ?_) (fun b x _ hx => ?_) hx'
  · have h00 := hω0 0
    rw [polyOrder_def]
    rcases hy with rfl | ⟨d, hd, rfl⟩ | ⟨ℓ, hℓ, -, rfl⟩ | ⟨j, -, rfl⟩
    · refine Submodule.subset_span ⟨0 + 1, 0, [], ?_, ?_⟩
      · rw [List.length_nil]
        push_cast
        linarith
      · rw [List.map_nil, List.prod_nil, mul_one]
    · refine Submodule.subset_span ⟨0, d, [], ?_, ?_⟩
      · rw [List.length_nil]
        push_cast at hd ⊢
        linarith
      · rw [List.map_nil, List.prod_nil, mul_one]
    · refine Submodule.subset_span ⟨0, 0, ℓ, ?_, ?_⟩
      · have h : (1 : ℝ) ≤ ℓ.length := by exact_mod_cast hℓ
        push_cast
        linarith
      · rw [polyMonomial_zero_zero, one_mul]
    · refine Submodule.subset_span ⟨0, 0, [j], ?_, ?_⟩
      · rw [List.length_singleton]
        push_cast
        linarith
      · rw [polyMonomial_zero_zero, one_mul, List.map_singleton, List.prod_singleton]
  · have h := polyOrder_mul ω degx hω (mem_polyOrder_zero degx hω hω0 a) hx
    rwa [zero_add] at h
  · have h := polyOrder_mul ω degx hω hx (mem_polyOrder_zero degx hω hω0 b)
    rwa [add_zero] at h

/-- Elements of large order lie in the ideals of the filtration. -/
theorem polyOrder_le_filtration (n : ℕ) (x : Poly Γ degx)
    (hx : x ∈ polyOrder ω degx (3 * ((n : ℝ) + 1))) : x ∈ filtration ω degx pos n := by
  have hle : polyOrder ω degx (3 * ((n : ℝ) + 1)) ≤
      (filtration ω degx pos n).restrictScalars ℂ := by
    rw [polyOrder_def, Submodule.span_le]
    rintro _ ⟨a, d, ℓ, h, rfl⟩
    let I := TwoSidedIdeal.span (filtrationGenerators ω degx pos (n + 1))
    have hsub : ∀ p ∈ filtrationGenerators ω degx pos (n + 1), p ∈ I :=
      fun p hp => TwoSidedIdeal.subset_span hp
    change _ ∈ I
    by_cases ha : n + 1 ≤ a
    · have e : polyMonomial Γ degx a d =
          polyMonomial Γ degx (n + 1) 0 * polyMonomial Γ degx (a - (n + 1)) d := by
        rw [polyMonomial_mul, zero_add, Nat.add_sub_cancel' ha]
      rw [e, mul_assoc]
      exact I.mul_mem_right _ _ (hsub _ (Or.inl rfl))
    by_cases hd : ((n + 1 : ℕ) : ℝ) ≤ ω d
    · have e : polyMonomial Γ degx a d = polyMonomial Γ degx 0 d * polyMonomial Γ degx a 0 := by
        rw [polyMonomial_mul, zero_add, add_zero]
      rw [e, mul_assoc]
      exact I.mul_mem_right _ _ (hsub _ (Or.inr (Or.inl ⟨d, hd, rfl⟩)))
    have hℓ : n + 1 ≤ ℓ.length := by
      have h1 : (a : ℝ) < n + 1 := by exact_mod_cast not_le.mp ha
      have h2 : ω d < n + 1 := by
        have := not_le.mp hd
        push_cast at this
        exact this
      have h3 : ((n + 1 : ℕ) : ℝ) ≤ ℓ.length := by
        push_cast
        linarith
      exact_mod_cast h3
    refine I.mul_mem_left _ _ ?_
    by_cases hp : ∀ j ∈ ℓ, pos j < n + 1
    · exact hsub _ (Or.inr (Or.inr (Or.inl ⟨ℓ, hℓ, hp, rfl⟩)))
    · push Not at hp
      obtain ⟨j, hj, hjn⟩ := hp
      obtain ⟨u, v, rfl⟩ := List.append_of_mem hj
      rw [List.map_append, List.prod_append, List.map_cons, List.prod_cons]
      exact I.mul_mem_left _ _ (I.mul_mem_right _ _ (hsub _ (Or.inr (Or.inr (Or.inr ⟨j, hjn, rfl⟩)))))
  exact hle hx

end HodgeAtoms.QRR
