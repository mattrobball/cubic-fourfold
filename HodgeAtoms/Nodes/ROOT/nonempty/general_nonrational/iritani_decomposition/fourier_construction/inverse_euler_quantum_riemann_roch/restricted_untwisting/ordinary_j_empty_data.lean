module

public import HodgeAtoms.Nodes.«def».qrr_normalized_twist.twist_data_public.energy
public import HodgeAtoms.Nodes.«def».qrr_normalized_twist.geometry_public.CohomologyRing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.actual_genus_zero_givental_cone
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.actual_genus_zero_givental_cone.ordinary_dual_coordinates.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.actual_genus_zero_givental_cone.ordinary_loop_pairing.api
import HodgeAtoms.Nodes.«def».qrr_normalized_twist.geometry_public.CohomologyRing.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.definitions.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.geometric_flow

public section

open AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.QRR

/-- For the empty weight set, the twist cohomology class `c(0)^ε` is `1` for any integer `ε`. -/
theorem twistCohomologyClass_empty (F : SmoothProjectiveComplexVariety) (ε : ℤ) :
    twistCohomologyClass F (Finset.notMem_empty 0)
      (fun α => absurd α.2 (Finset.notMem_empty α.1)) ε = 1 := by
  let V0 : (∅ : Finset ℤ) → FiniteLocallyFreeSheaf F.scheme :=
    fun α => absurd α.2 (Finset.notMem_empty α.1)
  have hexp : twistExponent F V0 = 0 := by
    refine Polynomial.ext_iff.mpr fun l => ?_
    rw [Polynomial.coeff_zero]
    by_cases hl : l ≤ TopologicalSpace.dim F.over.left
    · rw [twistExponent_coeff_le F V0 (Finset.notMem_empty 0) l hl]
      exact Finset.sum_eq_zero fun α _ => (Finset.notMem_empty α.1 α.2).elim
    · have h1 := twistExponent_pow_coeff_eq_zero F V0 1 l (lt_of_not_ge hl)
      simpa [pow_one] using h1
  rw [twistCohomologyClass_eq_sum F V0 (Finset.notMem_empty 0) ε, hexp, smul_zero]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro r _ hr
    rw [zero_pow hr, smul_zero]
  · intro h0
    exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ _)) h0

/-- The coordinates of the QRR dual basis vectors `dualVectors F φ a` in the basis `φ` coincide
with `ordinaryDualCoordinates` for `ordinaryPoincarePairing F`. -/
theorem dualVectors_repr_eq_ordinaryDualCoordinates (F : SmoothProjectiveComplexVariety)
    {L : ℕ} (φ : Module.Basis (Fin L) ℂ (CohomologyRing F)) (a b : Fin L) :
    φ.repr (dualVectors F φ a) b =
      ordinaryDualCoordinates (ordinaryPoincarePairing F)
        (ordinaryPoincarePairing_nondegenerate F) φ a b := by
  rw [ordinaryDualCoordinates_def]
  refine congrArg (fun v => φ.repr v b) ?_
  apply sub_eq_zero.mp
  apply (ordinaryPoincarePairing_nondegenerate F).2
  intro x
  have hsub : ∀ y : CohomologyRing F,
      ordinaryPoincarePairing F y (dualVectors F φ a) =
        ordinaryPoincarePairing F y
          (LinearMap.BilinForm.dualBasis (LinearMap.flip (ordinaryPoincarePairing F))
            (ordinaryPoincarePairing_nondegenerate F).flip φ a) := by
    intro y
    rw [← φ.sum_repr y, map_sum, LinearMap.sum_apply, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, LinearMap.smul_apply, LinearMap.smul_apply]
    congr 1
    rw [ordinaryPoincarePairing_eq_tauCeti, tauCetiPoincarePairing_dualVectors]
    have h := LinearMap.BilinForm.apply_dualBasis_left
      (B := LinearMap.flip (ordinaryPoincarePairing F))
      (ordinaryPoincarePairing_nondegenerate F).flip φ a j
    rw [LinearMap.flip_apply] at h
    exact h.symm
  rw [map_sub, hsub x, sub_self]

end HodgeAtoms.QRR
