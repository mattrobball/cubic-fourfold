module

public meta import HodgeAtoms.Blueprint.Attr
public import StacksFrontier.RingTheory.Fitting.Basic
public import StacksCore.LinearAlgebra.Matrix.Minor
public import TauCeti.RingTheory.FittingIdeal.Basic

/-! # The Stacks and Tau Ceti Fitting ideals agree -/

public section

namespace HodgeAtoms.Stack

/-- For a finite module `M` over a commutative ring `R` and a natural number `k`, the
Stacks Fitting ideal at `(k : ℤ)` equals Tau Ceti's `k`-th Fitting ideal. Both definitions
choose the same finite free presentation from `Module.Finite.exists_fin'`; the equality
reduces to the ideal of `(n - k)`-minors of the kernel-coordinate matrix versus the
minors ideal of the kernel. -/
@[blueprint "def.stack_layer.users.degree_substack.fittingIdeal_stacks_eq_tauCeti"]
theorem fittingIdeal_stacks_eq_tauCeti {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [Module.Finite R M] (k : ℕ) :
    Stacks.fittingIdeal (R := R) (M := M) (k : ℤ) = TauCeti.fittingIdeal R M k := by
  classical
  nontriviality R
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' R M
  let A : Matrix (Fin n) (LinearMap.ker f) R := fun i j => (j : Fin n → R) i
  have hspan : Submodule.span R (Set.range fun j : LinearMap.ker f =>
        fun i => A i j) = LinearMap.ker f :=
    le_antisymm (Submodule.span_le.2 <| Set.range_subset_iff.2 fun j => j.property)
      fun x hx => Submodule.subset_span ⟨⟨x, hx⟩, rfl⟩
  have hstacks : Stacks.fittingIdeal (R := R) (M := M) (k : ℤ) =
      Stacks.minorIdeal A (n - k) :=
    Stacks.fittingIdeal_eq_minorIdeal_of_presentation A k
      ((Submodule.quotEquivOfEq _ _ hspan).trans (f.quotKerEquivOfSurjective hf))
  have htau : TauCeti.fittingIdeal R M k =
      (LinearMap.ker f).minorsIdeal (n - k) := by
    rw [TauCeti.fittingIdeal_eq_minorsIdeal_ker hf k, Module.finrank_fin_fun]
  rw [hstacks, htau]
  apply le_antisymm
  · -- `minorIdeal A (n-k) ≤ (ker f).minorsIdeal (n-k)`: coordinate projections.
    rw [Stacks.minorIdeal, Ideal.span_le]
    rintro x ⟨r, c, rfl⟩
    have h := Submodule.det_mem_minorsIdeal (N := LinearMap.ker f) (p := n - k)
      (fun j => LinearMap.proj (r j)) (v := fun i => (c i : Fin n → R))
      (fun i => (c i).property)
    have heq : (Matrix.of fun i j =>
          (LinearMap.proj (R := R) (φ := fun _ : Fin n => R) (r j)) ((c i) : Fin n → R)) =
        (A.submatrix r c).transpose := by
      ext i j
      simp [A, Matrix.submatrix]
    simpa only [heq, Matrix.det_transpose, SetLike.mem_coe] using h
  · -- `(ker f).minorsIdeal (n-k) ≤ minorIdeal A (n-k)`: Cauchy--Binet expansion.
    rw [Submodule.minorsIdeal_le_iff]
    intro φ v hv
    let Av : Matrix (Fin n) (Fin (n - k)) R := Matrix.of fun ℓ i => v i ℓ
    let B : Matrix (Fin (n - k)) (Fin n) R :=
      Matrix.of fun j ℓ => φ j (Pi.single ℓ 1)
    have hsingle : ∀ (ℓ : Fin n) (a : R), Pi.single ℓ a = a • Pi.single ℓ (1 : R) := by
      intro ℓ a
      ext t
      by_cases h : t = ℓ <;> simp [h]
    have hBA : B * Av = Matrix.of (fun j i => φ j (v i)) := by
      ext j i
      simp only [Matrix.mul_apply, B, Av, Matrix.of_apply]
      conv_rhs => rw [← Finset.univ_sum_single (v i)]
      rw [map_sum]
      exact Finset.sum_congr rfl fun ℓ _ => by
        rw [hsingle ℓ (v i ℓ), map_smul, smul_eq_mul, mul_comm]
    have hdet : (Matrix.of fun i j => φ j (v i)).det = (B * Av).det := by
      rw [hBA, ← Matrix.det_transpose (Matrix.of fun j i => φ j (v i))]
      congr 1
    rw [hdet, Stacks.Matrix.det_mul_eq_sum_prod_mul_det_submatrix]
    exact Submodule.sum_mem _ fun r _ => Ideal.mul_mem_left _ _ <|
      Stacks.minorIdeal_det_submatrix_mem A (n - k) (by simp) (Av.submatrix r id) r
        (fun i => ⟨v i, hv i⟩) (by ext a b; simp [Av, A, Matrix.submatrix])

end HodgeAtoms.Stack
