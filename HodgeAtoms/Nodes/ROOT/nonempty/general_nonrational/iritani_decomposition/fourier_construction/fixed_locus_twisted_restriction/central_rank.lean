module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.euler_normalization.euler_twist.api
public section
namespace HodgeAtoms
open QRR LaurentPolynomial

/-- The quotient of leading character monomials maps to the rank factor
in the fixed-class correlator under the chosen character substitution. -/
theorem bigJFixed_central_rank {K : Type*} [CommRing K] [Algebra ℚ K]
    (f : K →+* LaurentPolynomial ℂ) (z : Kˣ) (hz : f z = T 1)
    {W : Finset ℤ} (hw : 0 ∉ W) (a b : W → ℕ) (l : List W)
    (hl : l.Nodup) (hall : l.toFinset = Finset.univ) :
    let v := fun α : W => algebraMap ℚ K (α.val : ℚ) * (z : K)
    ∃ r : K, (l.map fun α => v α ^ a α).prod * r = (l.map fun α => v α ^ b α).prod ∧
      f r = ∏ α : W, equivariantEulerFactor α.val ((b α : ℤ) - a α) := by
  intro v
  have hn (α : W) : α.val ≠ 0 := fun h => hw (h ▸ α.property)
  have hu (α : W) : IsUnit (v α) :=
    ((isUnit_iff_ne_zero.mpr (show (α.val : ℚ) ≠ 0 by exact_mod_cast hn α)).map
      (algebraMap ℚ K)).mul z.isUnit
  rw [← List.prod_toFinset _ hl, ← List.prod_toFinset _ hl, hall]
  have H : IsUnit (∏ α, v α ^ a α) := IsUnit.prod_univ_iff.mpr fun α => (hu α).pow _
  obtain ⟨w,he⟩ := H.exists_right_inv
  refine ⟨w * ∏ α, v α ^ b α, by rw [← mul_assoc, he, one_mul], ?_⟩
  apply (H.map f).mul_left_cancel
  rw [← map_mul, ← mul_assoc, he, one_mul, map_prod, map_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun α _ => ?_
  have hv : f (v α) = C (α.val : ℂ) * T 1 := by simp [v, hz]
  rw [map_pow, map_pow, hv, equivariantEulerFactor_def, mul_pow, mul_pow, mul_mul_mul_comm,
    ← map_pow, ← map_pow, ← map_mul, ← zpow_natCast (α.val : ℂ) (a α),
    ← zpow_add₀ (show (α.val : ℂ) ≠ 0 by exact_mod_cast hn α),
    T_pow, T_pow, ← T_add]
  simp
end HodgeAtoms
