module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.TensorProduct.Free
public import Mathlib.Analysis.Complex.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.all_orders_pairing.frame_commute

public section
open scoped TensorProduct

namespace HodgeAtoms

/-- Pass from common connection coordinates on the projected Fourier frame to the
standard columns used in the finite-slice chain rule. Coefficients act on the left. -/
theorem finiteSlice_standard_columns_of_frame
    {A H V K L J : Type*} [Ring A] [Algebra ℂ A]
    [AddCommGroup H] [Module ℂ H] [AddCommGroup V] [Module ℂ V]
    [Fintype K] [Fintype L] [Fintype J]
    (b : Module.Basis K ℂ H) (v : L → V) (ψ : L → K → A)
    (D P : A → A) (T : A ⊗[ℂ] H → A ⊗[ℂ] H) (U : A ⊗[ℂ] V → A ⊗[ℂ] V)
    (hT : ∀ x y, T (x + y) = T x + T y) (hU : ∀ x y, U (x + y) = U x + U y)
    (sT : ∀ a x, T (a • x) = D a • x + P a • T x)
    (sU : ∀ a x, U (a • x) = D a • x + P a • U x)
    (a : J → K → A) (φ : J → L → A)
    (hφ : ∀ j i, φ j i = ∑ k, a j k * ψ i k)
    (hgen : ∀ y : K → A, ∃ r : J → A, ∀ k, y k = ∑ j, r j * a j k)
    (hder : ∀ j, ∃ r : J → A,
      T (∑ k, a j k ⊗ₜ[ℂ] b k) = ∑ k, (∑ i, r i * a i k) ⊗ₜ[ℂ] b k ∧
      U (∑ l, φ j l ⊗ₜ[ℂ] v l) = ∑ l, (∑ i, r i * φ i l) ⊗ₜ[ℂ] v l) :
    ∀ k, ∃ s : K → A, T ((1 : A) ⊗ₜ[ℂ] b k) = ∑ k', s k' ⊗ₜ[ℂ] b k' ∧
      U (∑ i, ψ i k ⊗ₜ[ℂ] v i) = ∑ i, (∑ k', s k' * ψ i k') ⊗ₜ[ℂ] v i := by
  classical
  let β := Algebra.TensorProduct.basis A b
  let F := β.constr ℕ fun k => ∑ i, ψ i k ⊗ₜ[ℂ] v i
  let e (j : J) := ∑ k, a j k ⊗ₜ[ℂ] b k
  have hc (k : K) : F (β k) = ∑ i, ψ i k ⊗ₜ[ℂ] v i := β.constr_basis ℕ _ k
  have ht (r : A) (k : K) : r ⊗ₜ[ℂ] b k = r • β k := by
    rw [Algebra.TensorProduct.basis_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  have hrep (y : A ⊗[ℂ] H) : y = ∑ k, (β.repr y k) ⊗ₜ[ℂ] b k := by
    simp only [ht, Module.Basis.sum_repr]
  have hmat (s : K → A) :
      F (∑ k, s k ⊗ₜ[ℂ] b k) = ∑ i, (∑ k, s k * ψ i k) ⊗ₜ[ℂ] v i := by
    simp only [ht, map_sum, map_smul, hc, Finset.smul_sum, TensorProduct.smul_tmul',
      smul_eq_mul, TensorProduct.sum_tmul]
    rw [Finset.sum_comm]
  have he (j : J) : F (e j) = ∑ l, φ j l ⊗ₜ[ℂ] v l := by
    simp only [e, hmat, hφ]
  have hs (r : J → A) :
      (∑ k, (∑ j, r j * a j k) ⊗ₜ[ℂ] b k) = ∑ j, r j • e j := by
    simp only [e, TensorProduct.sum_tmul, Finset.smul_sum, TensorProduct.smul_tmul', smul_eq_mul]
    rw [Finset.sum_comm]
  have hspan : Submodule.span A (Set.range e) = ⊤ := by
    apply top_unique
    intro y _
    obtain ⟨r, hr⟩ := hgen (β.repr y)
    rw [hrep y]
    simp only [hr, hs]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  choose c h1 h2 using hder
  have hcs (j : J) : T (e j) = ∑ i, c j i • e i := (h1 j).trans (hs _)
  have hct (j : J) : U (F (e j)) = ∑ i, c j i • F (e i) := by
    simp only [he, h2, TensorProduct.sum_tmul, Finset.smul_sum, TensorProduct.smul_tmul', smul_eq_mul]
    rw [Finset.sum_comm]
  intro k
  have h := linearMap_commutes_of_frame F D P T U hT hU sT sU e hspan c hcs hct (β k)
  refine ⟨β.repr (T (β k)), ?_, ?_⟩
  · rw [ht, one_smul]
    exact hrep _
  · rw [← hc, ← h, ← hmat, ← hrep]

end HodgeAtoms
