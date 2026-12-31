module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_operators
public import Mathlib.RingTheory.GradedAlgebra.Basic
public import Mathlib.Data.ZMod.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_operators.commutation

public section

namespace HodgeAtoms

/-- The sign of a sum in the integers modulo two. -/
theorem neg_one_pow_natCast_add_val (n : ℕ) (p : ZMod 2) :
    (-1 : ℤ) ^ (p + (n : ZMod 2)).val = (-1) ^ n * (-1) ^ p.val := by
  rw [← pow_add]
  refine neg_one_pow_congr ?_
  have h : p + (n : ZMod 2) = ((p.val + n : ℕ) : ZMod 2) := by
    rw [Nat.cast_add, ZMod.natCast_zmod_val]
  rw [h, ZMod.val_natCast, Nat.even_iff, Nat.even_iff]
  omega

/-- If a linear map acts on every piece of a decomposition modulo two by the sign of the piece, then
an element on which it acts by the sign of `q` lies in the piece `q`. -/
theorem mem_of_parity_apply {A : Type*} [Ring A] [Algebra ℂ A] (𝒜 : ZMod 2 → Submodule ℂ A)
    [GradedAlgebra 𝒜] (π : A →ₗ[ℂ] A)
    (hπ : ∀ (q : ZMod 2) (x : A), x ∈ 𝒜 q → π x = (-1 : ℤ) ^ q.val • x) (q : ZMod 2) (y : A)
    (hy : π y = (-1 : ℤ) ^ q.val • y) : y ∈ 𝒜 q := by
  have hsplit : ∃ a ∈ 𝒜 q, ∃ b ∈ 𝒜 (q + 1), y = a + b := by
    clear hy
    refine DirectSum.Decomposition.inductionOn 𝒜
      (motive := fun y => ∃ a ∈ 𝒜 q, ∃ b ∈ 𝒜 (q + 1), y = a + b) ?_ (fun {p} m => ?_)
      (fun y z hy hz => ?_) y
    · exact ⟨0, zero_mem _, 0, zero_mem _, (add_zero 0).symm⟩
    · have h2 : ∀ p q : ZMod 2, p = q ∨ p = q + 1 := by decide
      rcases h2 p q with h | h
      · exact ⟨m, h ▸ m.2, 0, zero_mem _, (add_zero _).symm⟩
      · exact ⟨0, zero_mem _, m, h ▸ m.2, (zero_add _).symm⟩
    · obtain ⟨a, ha, b, hb, rfl⟩ := hy
      obtain ⟨a', ha', b', hb', rfl⟩ := hz
      exact ⟨a + a', add_mem ha ha', b + b', add_mem hb hb', by abel⟩
  obtain ⟨a, ha, b, hb, rfl⟩ := hsplit
  have hs : ∀ q : ZMod 2, (-1 : ℤ) ^ (q + 1).val = -(-1) ^ q.val := by decide
  rw [map_add, hπ q a ha, hπ (q + 1) b hb, hs, smul_add, add_right_inj, neg_smul] at hy
  have hb0 : b + b = 0 := by
    rcases neg_one_pow_eq_or ℤ q.val with h | h
    · rw [h, one_smul] at hy
      nth_rewrite 1 [← hy]
      exact neg_add_cancel b
    · rw [h, neg_smul, one_smul, neg_neg] at hy
      nth_rewrite 1 [hy]
      exact neg_add_cancel b
  have hb1 : (2 : ℂ) • b = 0 := by rw [two_smul, hb0]
  rw [(smul_eq_zero.mp hb1).resolve_left two_ne_zero, add_zero]
  exact ha

/-- If a linear map acts on every piece of a decomposition modulo two by the sign of the piece, then
the components of an element are half the sum and half the difference of the element and its image. -/
theorem decompose_eq_of_parity_apply {A : Type*} [Ring A] [Algebra ℂ A]
    (𝒜 : ZMod 2 → Submodule ℂ A) [GradedAlgebra 𝒜] (π : A →ₗ[ℂ] A)
    (hπ : ∀ (q : ZMod 2) (x : A), x ∈ 𝒜 q → π x = (-1 : ℤ) ^ q.val • x) (q : ZMod 2) (y : A) :
    (DirectSum.decompose 𝒜 y q : A) = (1 / 2 : ℂ) • (y + (-1 : ℤ) ^ q.val • π y) := by
  refine DirectSum.Decomposition.inductionOn 𝒜 (motive := fun y =>
    (DirectSum.decompose 𝒜 y q : A) = (1 / 2 : ℂ) • (y + (-1 : ℤ) ^ q.val • π y)) ?_
    (fun {p} m => ?_) (fun y z hy hz => ?_) y
  · rw [DirectSum.decompose_zero, DirectSum.zero_apply, ZeroMemClass.coe_zero, map_zero, smul_zero,
      add_zero, smul_zero]
  · have hs : ∀ p q : ZMod 2, (-1 : ℤ) ^ q.val * (-1) ^ p.val = if p = q then 1 else -1 := by
      decide
    rw [hπ p m m.2, smul_smul, hs]
    by_cases h : p = q
    · subst h
      rw [DirectSum.decompose_coe, DirectSum.of_eq_same, if_pos rfl, one_smul, ← two_smul ℂ,
        smul_smul, one_div, inv_mul_cancel₀ two_ne_zero, one_smul]
    · rw [DirectSum.decompose_coe, DirectSum.of_eq_of_ne _ _ _ (Ne.symm h), if_neg h, neg_smul,
        one_smul, add_neg_cancel, smul_zero, ZeroMemClass.coe_zero]
  · rw [DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add, hy, hz, ← smul_add, map_add,
      smul_add ((-1 : ℤ) ^ q.val)]
    congr 1
    abel

variable {T : Type} [Ring T] [Algebra ℂ T] [τ : TopologicalSpace T]
  {C : Type} [AddCommMonoid C] {d : {k : ℕ // 0 < k} → ℕ}
  {z a : T} {Q : C → T} {b : {k : ℕ // 0 < k} → T}

/-- If the parity involution acts by the sign on a decomposition modulo two, then the bulk
derivatives shift the pieces by the degree of the coordinate. -/
theorem LaurentConeBulkOperators.bulkDerivative_mem
    (ops : LaurentConeBulkOperators T C d z a Q b) (𝒜 : ZMod 2 → Submodule ℂ T) [GradedAlgebra 𝒜]
    (hp : ∀ (q : ZMod 2) (x : T), x ∈ 𝒜 q → ops.parity x = (-1 : ℤ) ^ q.val • x)
    (k : {k : ℕ // 0 < k}) (q : ZMod 2) (x : T) (hx : x ∈ 𝒜 q) :
    ops.bulkDerivative k x ∈ 𝒜 (q + (d k : ZMod 2)) := by
  refine mem_of_parity_apply 𝒜 ops.parity.toLinearMap hp _ _ ?_
  have h := ops.commutation.2.2.2.1 k x
  rw [hp q x hx, map_zsmul] at h
  have hsq : (-1 : ℂ) ^ d k * (-1) ^ d k = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  change ops.parity (ops.bulkDerivative k x) = _
  calc ops.parity (ops.bulkDerivative k x) =
        (-1 : ℂ) ^ d k • (-1 : ℂ) ^ d k • ops.parity (ops.bulkDerivative k x) := by
          rw [smul_smul, hsq, one_smul]
    _ = _ := by
          rw [← h, neg_one_pow_natCast_add_val, mul_smul, ← Int.cast_smul_eq_zsmul ℂ ((-1) ^ d k)]
          push_cast
          rfl

/-- If the parity involution acts by the sign on a decomposition modulo two, then the curve
derivations preserve the pieces. -/
theorem LaurentConeBulkOperators.curveDerivation_mem
    (ops : LaurentConeBulkOperators T C d z a Q b) (𝒜 : ZMod 2 → Submodule ℂ T) [GradedAlgebra 𝒜]
    (hp : ∀ (q : ZMod 2) (x : T), x ∈ 𝒜 q → ops.parity x = (-1 : ℤ) ^ q.val • x)
    (χ : C →+ ℂ) (w : ℂ) (q : ZMod 2) (x : T) (hx : x ∈ 𝒜 q) :
    ops.curveDerivation χ w x ∈ 𝒜 q := by
  refine mem_of_parity_apply 𝒜 ops.parity.toLinearMap hp _ _ ?_
  change ops.parity (ops.curveDerivation χ w x) = _
  rw [← ops.commutation.2.2.2.2 χ w x, hp q x hx, map_zsmul]

/-- If the parity involution acts by the sign on a decomposition modulo two, then the substitution
`z ↦ -z` preserves the pieces. -/
theorem LaurentConeBulkOperators.reflect_mem
    (ops : LaurentConeBulkOperators T C d z a Q b) (𝒜 : ZMod 2 → Submodule ℂ T) [GradedAlgebra 𝒜]
    (hp : ∀ (q : ZMod 2) (x : T), x ∈ 𝒜 q → ops.parity x = (-1 : ℤ) ^ q.val • x)
    (q : ZMod 2) (x : T) (hx : x ∈ 𝒜 q) : ops.reflect x ∈ 𝒜 q := by
  refine mem_of_parity_apply 𝒜 ops.parity.toLinearMap hp _ _ ?_
  change ops.parity (ops.reflect x) = _
  rw [ops.commutation.1 x, hp q x hx, map_zsmul]

end HodgeAtoms
