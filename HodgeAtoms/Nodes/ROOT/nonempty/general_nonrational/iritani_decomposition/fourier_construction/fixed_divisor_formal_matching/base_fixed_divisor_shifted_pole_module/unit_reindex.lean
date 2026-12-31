module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.fundamental_solution_tangent_coefficient
public import HodgeAtoms.Nodes.change.a1ac94ba142539b683c38138.equivariant_quantum_d_module_public.equivariantBulkClass
public import HodgeAtoms.Nodes.change.a1ac94ba142539b683c38138.equivariant_quantum_d_module_public.equivariantBulkOdd
public import Mathlib.LinearAlgebra.Basis.Defs
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_divisor_formal_matching.base_fixed_divisor_shifted_pole_module.bulk_reindex.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_divisor_formal_matching.base_fixed_divisor_shifted_pole_module.tangent_reindex

public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

/-- In proving a subgroup property of the full tangent family one may put
the unit first and enumerate the bulk variables by positive integers. -/
theorem geometric_tangent_mem_of_unit_first
    (Y : SmoothProjectiveComplexVariety) [MulAction ℂˣ (ComplexPoint Y.over)]
    [ContinuousSMul ℂˣ (ComplexPoint Y.over)]
    {D : Type} [AddCommMonoid D] [Finset.HasAntidiagonal D] :
    let H := BorelCohomologyRing (ComplexPoint Y.over) ℂ
    letI : Module (Polynomial ℂ) H := Module.compHom H (Polynomial.aeval (R := ℂ)
      (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
    ∀ (pairing : H ≃ₗ[Polynomial ℂ] Module.Dual (Polynomial ℂ) H)
      (cor : D → ℕ → List H → Module.Dual (Polynomial ℂ) H)
      (S : AddSubgroup (ℤ → H)),
      (∀ (L : ℕ) (b : Module.Basis (Fin (L+1)) (Polynomial ℂ) H) (k : Fin (L+1) → ℕ),
        b 0 = 1 → (∀ j q, q ≠ k j → (b j) q = 0) → ∀ p d m,
        fundamentalSolutionTangentCoefficient pairing (equivariantBulkClass Y b)
          (equivariantBulkOdd k) cor b (fun j => decide (Odd (k j))) p d m ∈ S) →
      ∀ (N : ℕ) (b : Module.Basis (Fin N) (Polynomial ℂ) H) (k : Fin N → ℕ),
        (∃ j, b j = 1) → (∀ j q, q ≠ k j → (b j) q = 0) →
        let odd := fun j => decide (k j % 2 = 1)
        let bulk := fun j : Fin N ×ₗ ℕ => ((Polynomial.X : Polynomial ℂ) ^ (ofLex j).2) •
          b (ofLex j).1
        ∀ p d m, fundamentalSolutionTangentCoefficient pairing bulk (fun j => odd (ofLex j).1)
          cor b odd p d m ∈ S := by
  intro H
  let : Module (Polynomial ℂ) H := Module.compHom H (Polynomial.aeval (R := ℂ)
    (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
  rintro pairing cor S h N b k ⟨j, hj⟩ hk
  cases N with
  | zero => exact Fin.elim0 j
  | succ L =>
    intro odd bulk p d m
    let σ := Equiv.swap (0 : Fin (L + 1)) j
    let φ := b.reindex σ.symm
    let δ := fun i => k (σ i)
    have hb (i) : b (σ i) = φ i := by simp [φ]
    have hu : φ 0 = 1 := by rw [← hb, show σ 0 = j from Equiv.swap_apply_left _ _, hj]
    have hh (i q) (hne : q ≠ δ i) : (φ i) q = 0 := by rw [← hb]; exact hk _ _ hne
    obtain ⟨e, he⟩ := equivariantBulkIndexEquiv_exists L σ
    refine fundamentalSolutionTangentCoefficient_mem_reindex e σ pairing
      (equivariantBulkClass Y φ) bulk ?_ (equivariantBulkOdd δ) (fun t => odd (ofLex t).1)
      ?_ cor φ b (fun i => decide (Odd (δ i))) odd hb ?_ S (h L φ δ hu hh) p d m
    · intro t
      unfold bulk
      rw [he]
      change Polynomial.aeval (borelLambda (ComplexPoint Y.over) ℂ)
        (Polynomial.X ^ (equivariantBulkIndex L t).2) * b (σ (equivariantBulkIndex L t).1) = _
      rw [map_pow, Polynomial.aeval_X, hb]
      rfl
    · intro t
      simp only [he, odd, equivariantBulkOdd_apply, equivariantBulkDegree, δ, Nat.odd_iff,
        Nat.add_mod, Nat.mul_mod_right, add_zero, Nat.mod_mod]
    · intro i
      simp only [odd, δ, Nat.odd_iff]

end HodgeAtoms
