module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.diagonal_pairing
public import HodgeAtoms.Nodes.«def».qrr_flow.koszul_split
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.correlator_perm
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.ordinary_fs_inputs_exist
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.change_coeff
import Mathlib.Tactic.Ring
public noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicTopology
open scoped DirectSum
namespace HodgeAtoms
open QRR

theorem qrrFlowGRRComplexDual (Y : SmoothProjectiveComplexVariety)
    {I : Type} [Fintype I] [DecidableEq I] (φ : Module.Basis I ℂ (CohomologyRing Y))
    (d : I → ℕ) (hφ : ∀ i, φ i ∈ DirectSum.summand ℂ (cohomologyPart Y) (d i))
    (F G : CohomologyRing Y →ₗ[ℂ] ℂ) (u : CohomologyRing Y)
    (h : ∀ v, G v = cohomologyForm Y (v * u)) :
    F u = ∑ e : I, (-1 : ℤ) ^ d e • (F (φ e) * G (dualVectors Y φ e)) := by
  have hsq : ∀ n : ℕ, ((-1 : ℂ) ^ n) * ((-1 : ℂ) ^ n) = 1 := fun n => by
    rw [← mul_pow, neg_mul_neg, one_mul, one_pow]
  have key : ∀ i j : I, cohomologyForm Y (dualVectors Y φ i * φ j)
      = (-1 : ℂ) ^ d j * (if j = i then 1 else 0) := by
    intro i j
    have h1 := QRR.cohomologyForm_mul_basis φ d hφ
      (QRR.dualVectors_mem_summand Y φ d hφ i) j
    rw [QRR.cohomologyForm_dual φ i j] at h1
    calc cohomologyForm Y (dualVectors Y φ i * φ j)
        = (-1 : ℂ) ^ d j *
            ((-1 : ℂ) ^ d j * cohomologyForm Y (dualVectors Y φ i * φ j)) := by
          rw [← mul_assoc, hsq, one_mul]
      _ = (-1 : ℂ) ^ d j * (if j = i then 1 else 0) := by rw [h1]
  have hFR : F = ∑ e : I, ((-1 : ℂ) ^ d e * F (φ e)) •
      ((cohomologyForm Y).comp (LinearMap.mulLeft ℂ (dualVectors Y φ e))) := by
    apply φ.ext
    intro j
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      LinearMap.mulLeft_apply, smul_eq_mul]
    rw [Finset.sum_eq_single j]
    · rw [key j j, ite_eq_left rfl, mul_one,
        show ((-1 : ℂ) ^ d j * F (φ j)) * ((-1 : ℂ) ^ d j)
          = (((-1 : ℂ) ^ d j) * ((-1 : ℂ) ^ d j)) * F (φ j) by ring,
        hsq, one_mul]
    · intro e _ hej
      have hje : j ≠ e := fun hh => hej hh.symm
      rw [key e j, ite_eq_right hje]
      simp
    · exact fun hj => absurd (Finset.mem_univ j) hj
  have hu := LinearMap.congr_fun hFR u
  rw [hu]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    LinearMap.mulLeft_apply, smul_eq_mul, ← h]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [zsmul_eq_mul]
  simp only [Int.cast_pow, Int.cast_neg, Int.cast_one]
  ring

end HodgeAtoms
