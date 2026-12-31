module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Polynomial.Module.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.TensorProduct.Basic
import HodgeAtoms.Nodes.«def».iritani.finite_slice_normalized_series.initial
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.unit_linear_term

/-! Sums over the frame `λ^n b_i` of a module over the polynomials in `λ`. -/

public section

open scoped TensorProduct Classical

namespace HodgeAtoms

/-- A linear map on `ℂ[λ]`-valued coordinate vectors, written over the frame `λ^n b_i`. -/
theorem finsum_polynomialFrame {N : ℕ} {M : Type} [AddCommGroup M] [Module ℂ M]
    (v : Fin N →₀ Polynomial ℂ) (f : Fin N ×ₗ ℕ → M) :
    ∑ᶠ a : Fin N ×ₗ ℕ, (v a.1).coeff a.2 • f a =
      v.sum fun i p => p.sum fun n a => a • f (toLex (i, n)) := by
  rw [← finsupp_sum_polynomialFrame]
  have hw (a : Fin N ×ₗ ℕ) : ((v.sum fun i p => p.sum fun n a => Finsupp.single (toLex (i, n)) a) :
      (Fin N ×ₗ ℕ) →₀ ℂ) a = (v a.1).coeff a.2 := by
    rw [Finsupp.sum, Finsupp.finsetSum_apply, Finset.sum_eq_single a.1]
    · rw [Polynomial.sum_def, Finsupp.finsetSum_apply, Finset.sum_eq_single a.2]
      · exact Finsupp.single_eq_same
      · intro n _ hn
        exact Finsupp.single_eq_of_ne fun h => hn (congrArg (fun x : Fin N ×ₗ ℕ => x.2) h).symm
      · intro h
        rw [Polynomial.notMem_support_iff.mp h, Finsupp.single_zero]
        rfl
    · intro i _ hi
      rw [Polynomial.sum_def, Finsupp.finsetSum_apply]
      exact Finset.sum_eq_zero fun n _ => Finsupp.single_eq_of_ne
        fun h => hi (congrArg (fun x : Fin N ×ₗ ℕ => x.1) h).symm
    · intro h
      rw [Finsupp.notMem_support_iff.mp h, Polynomial.sum_zero_index]
      rfl
  refine (finsum_eq_sum_of_support_subset _ fun a ha => ?_).trans
    (Finset.sum_congr rfl fun a _ => by rw [hw a])
  refine Finset.mem_coe.mpr (Finsupp.mem_support_iff.mpr fun h => ha ?_)
  show (v a.1).coeff a.2 • f a = 0
  rw [← hw a, h, zero_smul]

/-- A vector `x α` is the sum of its coordinates over the frame `λ^n b_i`; hence so is the sum of
the tensors `κ (x α) ⊗ ev (y α)`, when the sum over `α` is taken in the second factor first. -/
@[blueprint "polynomial_frame_tensor_sum"]
theorem finsum_polynomialFrame_tmul {N : ℕ} {H V U P Idx : Type} [AddCommGroup H] [Module ℂ H]
    [Module (Polynomial ℂ) H] [IsScalarTower ℂ (Polynomial ℂ) H] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup U] [Module ℂ U] [AddCommGroup P] [Module ℂ P] [Finite Idx]
    (b : Module.Basis (Fin N) (Polynomial ℂ) H) (κ : H →ₗ[ℂ] V) (ev : P →ₗ[ℂ] U)
    (x : Idx → H) (y : Idx → P) :
    ∑ᶠ a : Fin N ×ₗ ℕ, κ ((Polynomial.X : Polynomial ℂ) ^ a.2 • b a.1) ⊗ₜ[ℂ]
        ev (∑ᶠ α, (b.repr (x α) a.1).coeff a.2 • y α) =
      ∑ᶠ α, κ (x α) ⊗ₜ[ℂ] ev (y α) := by
  cases nonempty_fintype Idx
  have h (a : Fin N ×ₗ ℕ) : κ ((Polynomial.X : Polynomial ℂ) ^ a.2 • b a.1) ⊗ₜ[ℂ]
        ev (∑ᶠ α, (b.repr (x α) a.1).coeff a.2 • y α) =
      ∑ α, (b.repr (x α) a.1).coeff a.2 •
        (κ ((Polynomial.X : Polynomial ℂ) ^ a.2 • b a.1) ⊗ₜ[ℂ] ev (y α)) := by
    rw [finsum_eq_sum_of_fintype, map_sum, TensorProduct.tmul_sum]
    exact Finset.sum_congr rfl fun α _ => by rw [ev.map_smul, TensorProduct.tmul_smul]
  refine (finsum_congr h).trans (Eq.trans ?_ (finsum_eq_sum_of_fintype _).symm)
  rw [finsum_sum_comm]
  · refine Finset.sum_congr rfl fun α _ => ?_
    refine (finsum_polynomialFrame (b.repr (x α)) fun a =>
      κ ((Polynomial.X : Polynomial ℂ) ^ a.2 • b a.1) ⊗ₜ[ℂ] ev (y α)).trans ?_
    refine Eq.trans ?_ (congrArg (fun z => κ z ⊗ₜ[ℂ] ev (y α)) (sum_repr_coeff_smul_X_pow b (x α)))
    rw [map_sum, TensorProduct.sum_tmul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_sum, TensorProduct.sum_tmul]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [κ.map_smul]
    exact TensorProduct.smul_tmul' _ _ _
  · intro α _
    refine (Set.finite_iUnion fun i : Fin N =>
      ((b.repr (x α) i).support.finite_toSet.image
        fun n => (toLex (i, n) : Fin N ×ₗ ℕ))).subset fun a ha => ?_
    refine Set.mem_iUnion.mpr ⟨a.1, a.2, Finset.mem_coe.mpr (Polynomial.mem_support_iff.mpr
      fun h0 => ha ?_), rfl⟩
    show (b.repr (x α) a.1).coeff a.2 • _ = _
    rw [h0, zero_smul]

end HodgeAtoms
