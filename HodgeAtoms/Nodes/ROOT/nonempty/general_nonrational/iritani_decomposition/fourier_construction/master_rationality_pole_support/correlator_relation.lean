module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.api
import HodgeAtoms.Nodes.change.descendant_bulk_coefficient.words.api
import Mathlib.Algebra.Module.Pi

public section

namespace HodgeAtoms

/-- A relation among descendants with possibly different last insertions survives
bulk extraction and pairing. The shifts may repeat, as in a polynomial in several
commuting Chern operators. -/
theorem genusZeroFundamentalSolution_correlator_relation
    {A H D I ι : Type*} [CommRing A] [Algebra ℚ A] [AddCommGroup H] [Module A H]
    [Zero D] [LinearOrder I]
    (B : H ≃ₗ[A] Module.Dual A H) (bulk : I → H) (odd : I → Bool)
    (cor : D → ℕ → List H → Module.Dual A H) (v : H) (vOdd : Bool)
    (d : D) (m : I →₀ ℕ) (s : Finset ι) (k : ι → ℕ) (c : ι → A) (b : ι → H)
    (h : ∀ xs : List H, xs.length = m.toMultiset.toList.length + 1 →
      ∑ j ∈ s, c j * cor d (k j) xs (b j) = 0) :
    ∑ j ∈ s, c j * B (genusZeroFundamentalSolution B bulk odd cor v vOdd d m
      (k j + 1)) (b j) = 0 := by
  classical
  let ev : List I → ι → Module.Dual A H :=
    fun w j => cor d (k j) (v :: w.map bulk)
  let L : (ι → Module.Dual A H) →ₗ[ℚ] A :=
    { toFun := fun f => ∑ j ∈ s, c j * f j (b j)
      map_add' := by
        intro f g
        simp only [Pi.add_apply, LinearMap.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := by
        intro r f
        simp only [Pi.smul_apply, LinearMap.smul_apply, RingHom.id_apply,
          Finset.smul_sum, mul_smul_comm] }
  have hbulk : L (descendantBulkCoefficient odd m ev) = 0 := by
    rw [descendantBulkCoefficient_map]
    by_cases hm : ∃ i ∈ m.support, odd i = true ∧ 1 < m i
    · exact descendantBulkCoefficient_of_repeated _ _ _ hm
    rw [descendantBulkCoefficient_eq_sum_words _ _ _ hm]
    suffices hz : ∀ w ∈ m.toMultiset.toList.permutations.toFinset, L (ev w) = 0 by
      rw [Finset.sum_eq_zero (fun w hw => by rw [hz w hw, smul_zero]), smul_zero]
    intro w hw
    have hp := List.mem_permutations.mp (List.mem_toFinset.mp hw)
    exact h (v :: w.map bulk) (by rw [List.length_cons, List.length_map, hp.length_eq])
  have hproj (j : ι) : descendantBulkCoefficient odd m
      (fun w => cor d (k j) (v :: w.map bulk)) = descendantBulkCoefficient odd m ev j :=
    (descendantBulkCoefficient_map
      (LinearMap.proj j : (ι → Module.Dual A H) →ₗ[ℚ] Module.Dual A H) odd m ev).symm
  by_cases hd : d = 0 ∧ m = 0
  · simp [genusZeroFundamentalSolution_succ, hd]
  simp only [genusZeroFundamentalSolution_succ, ite_eq_right hd, map_smul,
    LinearEquiv.apply_symm_apply, LinearMap.smul_apply, smul_eq_mul, hproj]
  let a := (-1 : A) ^ (if vOdd then m.toMultiset.toList.countP odd else 0)
  calc
    _ = a * L (descendantBulkCoefficient odd m ev) := by
      change _ = a * ∑ j ∈ s, c j * (descendantBulkCoefficient odd m ev j) (b j)
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _
    _ = 0 := by rw [hbulk, mul_zero]

end HodgeAtoms
