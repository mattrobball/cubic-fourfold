module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.euler
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_operators
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.euler.api

public section
open scoped TensorProduct

namespace HodgeAtoms

/-- Euler equations for the source coordinates and the identity matrix. -/
theorem finiteSlice_source_scalar
    {A : Type} [Ring A] [Algebra ℂ A] [TopologicalSpace A]
    {C : Type} [AddCommMonoid C] {d : {k : ℕ // 0 < k} → ℕ}
    {z a : A} {Q : C → A} {b : {k : ℕ // 0 < k} → A}
    (ops : LaurentConeBulkOperators A C d z a Q b)
    (χ : C →+ ℂ) (w : ℂ) {K : Type} [Fintype K] [DecidableEq K]
    (e : K ↪ {k : ℕ // 0 < k}) (q : K → ℕ) (hd : ∀ i, d (e i) = q i) :
    (∀ i, ops.curveDerivation χ w (b (e i)) +
      ∑ j, (1 - (d (e j) : ℂ) / 2) • (b (e j) * ops.bulkDerivative (e j) (b (e i))) =
        (1 - (q i : ℂ) / 2) • b (e i)) ∧
    ∀ (k i : K), let x : A := if i = k then 1 else 0
                 ops.zEuler x + ops.curveDerivation χ w x +
                   ∑ j, (1 - (d (e j) : ℂ) / 2) • (b (e j) * ops.bulkDerivative (e j) x) =
                     (((q k : ℂ) - (q i : ℂ)) / 2) • x := by
  constructor
  · intro i
    rw [ops.curveDerivation_b, zero_add, Finset.sum_eq_single i]
    · simp [ops.bulkDerivative_b, hd]
    · intro j _ h
      simp [ops.bulkDerivative_b, h]
    · simp
  · have hz : ops.zEuler 1 = 0 := by
      simpa using (ops.zEuler_mul 1 1).symm
    have hc : ops.curveDerivation χ w 1 = 0 := by
      simpa using (ops.curveDerivation_mul χ w 1 1).symm
    have hb (j) : ops.bulkDerivative j 1 = 0 := by
      simpa using (ops.bulkDerivative_mul j 1 1).symm
    intro k i
    by_cases h : i = k <;> simp [h, hz, hc, hb]

/-- Combine the two summand formulas when column weights differ by the dimension shift. -/
theorem finiteSlice_euler_pair
    {A H V K L J Ξ : Type} [Ring A] [Algebra ℂ A]
    [AddCommGroup H] [Module ℂ H] [AddCommGroup V] [Module ℂ V]
    [Fintype K] [Fintype L] [Fintype J]
    (b : K → H) (v : L → V) (ψ : L → K → A)
    (B : J → H ⊗[ℂ] A → H ⊗[ℂ] A) (C : J → V ⊗[ℂ] A → V ⊗[ℂ] A)
    (D : Ξ → H ⊗[ℂ] A → H ⊗[ℂ] A) (E : Ξ → V ⊗[ℂ] A → V ⊗[ℂ] A)
    (Z : H ⊗[ℂ] A → H ⊗[ℂ] A) (Y : V ⊗[ℂ] A → V ⊗[ℂ] A)
    [DecidableEq K] (β : Module.Basis K ℂ H) (hb : ∀ k, β k = b k)
    (ξ : Ξ) (w : J → A) (a a' : K → A) (δ : A → A) (ha : ∀ k, a k = a' k) :
  let e := TensorProduct.comm ℂ H A
  let f := TensorProduct.comm ℂ V A
  let M (x : A) := LinearMap.lTensor H (LinearMap.mulLeft ℂ x)
  let N (x : A) := LinearMap.lTensor V (LinearMap.mulLeft ℂ x)
  (∃ T : H ⊗[ℂ] A →+ H ⊗[ℂ] A, (∀ x, T x = Z x) ∧
    (∀ c x, e (T (e.symm (c • e x))) = δ c • e x + c • e (T x)) ∧
    ∀ k, let y := ∑ i, b i ⊗ₜ[ℂ] (if i = k then (1 : A) else 0)
         Z y = M (a k) y - D ξ y - ∑ j, M (w j) (B j y)) →
  (∃ U : V ⊗[ℂ] A →+ V ⊗[ℂ] A, (∀ y, U y = Y y) ∧
    (∀ c y, f (U (f.symm (c • f y))) = δ c • f y + c • f (U y)) ∧
    ∀ k, let y := ∑ i, v i ⊗ₜ[ℂ] ψ i k
         Y y = N (a' k) y - E ξ y - ∑ j, N (w j) (C j y)) →
    finiteSliceEulerColumns b v ψ B C D E Z Y := by
  intro e f M N h₁ h₂
  obtain ⟨T, ht, hdt, hs⟩ := h₁
  obtain ⟨U, hu, hdu, hv⟩ := h₂
  refine (finiteSliceEulerColumns_iff ..).mpr
    ⟨β, ξ, w, a, δ, T, U, hb, ht, hu, hdt, hdu, ?_, ?_⟩
  · intro k
    simpa [M, apply_ite (TensorProduct.tmul ℂ (b _))] using hs k
  · intro k
    rw [ha]
    exact hv k

end HodgeAtoms
