module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.a1ac94ba142539b683c38138.connection_coefficients
import all HodgeAtoms.Nodes.change.a1ac94ba142539b683c38138.connection_coefficients
import HodgeAtoms.Nodes.change.descendant_bulk_coefficient.words.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.unitarity_bulk_step

public section

namespace HodgeAtoms.EquivariantConnection

open scoped Classical in
/-- Acting on a constant family gives the constant polynomial of the product coefficient. -/
theorem gradedStar_constant {M : ℕ → Type} [∀ k, AddCommGroup (M k)] [DirectSum.GRing M]
    {J D : Type} [LinearOrder J] [AddMonoid D] [Finset.HasAntidiagonal D]
    {A : Type} [CommRing A] [Algebra ℚ A] [Module A (DirectSum ℕ M)]
    (B : DirectSum ℕ M ≃ₗ[A] Module.Dual A (DirectSum ℕ M))
    (o : J → Bool) (bulk : J → DirectSum ℕ M)
    (cor : D → ℕ → List (DirectSum ℕ M) → Module.Dual A (DirectSum ℕ M))
    (a c : DirectSum ℕ M) (d : D) (m : J →₀ ℕ) :
    gradedStar B o bulk cor false a (fun e n => if e = 0 ∧ n = 0 then Polynomial.C c else 0) d m =
      Polynomial.C (gradedProductCoefficient B o bulk cor false a c d m) := by
  classical
  unfold gradedStar
  split
  · rw [Finset.sum_eq_single_of_mem (0,d)
      (Finset.HasAntidiagonal.mem_antidiagonal.mpr (zero_add d))]
    · rw [Finset.sum_eq_single_of_mem (0,m)
        (Finset.HasAntidiagonal.mem_antidiagonal.mpr (zero_add m))]
      · have hs : mergeSign o 0 m = 1 := by
          unfold mergeSign
          rw [fsKap_eq_pow]
          simp
        simp only [hs, Bool.false_eq_true, if_false, pow_zero, mul_one, one_smul,
          and_self, if_true]
        rw [Polynomial.sum_C_index, Polynomial.monomial_zero_left]
        rw [gradedProductCoefficient_zero, map_zero]
      · rintro ⟨p,q⟩ hp hn
        have h : p ≠ 0 := by
          rintro rfl
          exact hn (Prod.ext rfl ((zero_add q).symm.trans
            (Finset.HasAntidiagonal.mem_antidiagonal.mp hp)))
        simp [h]
    · rintro ⟨e,f⟩ he hn
      have h : e ≠ 0 := by
        rintro rfl
        exact hn (Prod.ext rfl ((zero_add f).symm.trans
          (Finset.HasAntidiagonal.mem_antidiagonal.mp he)))
      simp [h]
  · rename_i h
    have hr : ∃ j ∈ m.support, o j = true ∧ 1 < m j := by
      by_contra hh
      apply h
      rw [TauCeti.oddSquarefree_iff]
      intro j hj
      by_contra! hj'
      exact hh ⟨j, Finsupp.mem_support_iff.mpr (by omega), by
        simpa [parity_apply] using hj, hj'⟩
    simp only [gradedProductCoefficient, descendantBulkCoefficient_of_repeated o m _ hr,
      smul_zero, Finset.sum_const_zero, map_zero]

end HodgeAtoms.EquivariantConnection
