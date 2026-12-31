module

public import HodgeAtoms.Nodes.«def».qrr_normalized_twist.twist_data_public.energy
import HodgeAtoms.Nodes.«def».qrr_normalized_twist.geometry_public.CohomologyRing.api
import HodgeAtoms.Nodes.«def».qrr_normalized_twist.twist_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.cohomology_koszul
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.cycle_class_hodge.component_class_hodge.hodge_type_of_pairing_orthogonality
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.tau_ceti_poincare_pairing.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.dual_matrices

public section

open CategoryTheory AlgebraicGeometry AlgebraicTopology TauCeti.AlgebraicGeometry
open scoped DirectSum

namespace HodgeAtoms.QRR

variable (F : SmoothProjectiveComplexVariety)

/-- Homogeneous classes commute up to the Koszul sign. -/
theorem cohomology_mul_koszul {p q : ℕ} {a b : CohomologyRing F}
    (ha : a ∈ DirectSum.summand ℂ (cohomologyPart F) p)
    (hb : b ∈ DirectSum.summand ℂ (cohomologyPart F) q) :
    a * b = (if Odd (p : ℤ) ∧ Odd (q : ℤ) then (-1 : ℤ) else 1) • (b * a) := by
  rw [DirectSum.summand_def] at ha hb
  obtain ⟨a, rfl⟩ := ha
  obtain ⟨b, rfl⟩ := hb
  exact singularCohomology_of_mul_of_koszul (TopCat.of (ComplexPoint F.over)) ℂ a b

/-- Induction over the homogeneous classes. -/
theorem cohomology_induction {M : CohomologyRing F → Prop} (x : CohomologyRing F) (h0 : M 0)
    (hadd : ∀ x y, M x → M y → M (x + y))
    (hof : ∀ p, ∀ x ∈ DirectSum.summand ℂ (cohomologyPart F) p, M x) : M x := by
  induction x using DirectSum.induction_on with
  | zero => exact h0
  | of p x => exact hof p _ (DirectSum.of_mem_summand (M := cohomologyPart F) p x)
  | add x y hx hy => exact hadd x y hx hy

/-- Classes of even degree are central. -/
theorem cohomology_even_central {l : ℕ} {c : CohomologyRing F}
    (hc : c ∈ DirectSum.summand ℂ (cohomologyPart F) (2 * l)) (x : CohomologyRing F) :
    c * x = x * c := by
  induction x using cohomology_induction with
  | h0 => rw [mul_zero, zero_mul]
  | hadd x y hx hy => rw [mul_add, add_mul, hx, hy]
  | hof p x hx =>
    rw [cohomology_mul_koszul F hc hx, ite_eq_right fun h => ?_, one_smul]
    exact Int.not_odd_iff_even.mpr ⟨(l : ℤ), by push_cast; ring⟩ h.1

/-- The integral as a linear form on the total cohomology ring. -/
noncomputable def cohomologyForm : CohomologyRing F →ₗ[ℂ] ℂ :=
  tauCetiPoincarePairing (TopologicalSpace.dim F.over.left) F.over (1 : CohomologyRing F)

theorem cohomologyForm_mul (a b : CohomologyRing F) : cohomologyForm F (a * b) =
    tauCetiPoincarePairing (TopologicalSpace.dim F.over.left) F.over a b := by
  have h : cohomologyForm F (a * b) = tauCetiPoincarePairing (TopologicalSpace.dim F.over.left)
    F.over (1 : CohomologyRing F) (a * b) := rfl
  rw [h, tauCetiPoincarePairing_apply, tauCetiPoincarePairing_apply]
  exact congrArg _ (congrArg _ (one_mul (a * b)))

theorem cohomologyForm_eq_zero {p : ℕ} {a : CohomologyRing F}
    (ha : a ∈ DirectSum.summand ℂ (cohomologyPart F) p) (hp : Odd p) : cohomologyForm F a = 0 := by
  rw [DirectSum.summand_def] at ha
  obtain ⟨a, rfl⟩ := ha
  have h1 : (1 : CohomologyRing F) ∈ DirectSum.summand ℂ (cohomologyPart F) 0 :=
    SetLike.GradedOne.one_mem (A := DirectSum.summand ℂ (cohomologyPart F))
  rw [DirectSum.summand_def] at h1
  obtain ⟨u, hu⟩ := h1
  have h : cohomologyForm F (DirectSum.lof ℂ ℕ (cohomologyPart F) p a) =
      tauCetiPoincarePairing (TopologicalSpace.dim F.over.left) F.over (1 : CohomologyRing F)
        (DirectSum.lof ℂ ℕ (cohomologyPart F) p a) := rfl
  rw [h, ← hu]
  refine (gradedPoincarePairing_nondeg_and_deg F (TopologicalSpace.dim F.over.left)).2 0 p u a ?_
  obtain ⟨k, rfl⟩ := hp
  omega

/-- The parity involution of the total cohomology. -/
theorem exists_parity_involution : ∃ θ : CohomologyRing F →ₗ[ℂ] CohomologyRing F,
    ∀ p, ∀ x ∈ DirectSum.summand ℂ (cohomologyPart F) p, θ x = ((-1 : ℂ) ^ p) • x := by
  refine ⟨DirectSum.toModule ℂ ℕ (CohomologyRing F) fun p =>
    ((-1 : ℂ) ^ p) • DirectSum.lof ℂ ℕ (cohomologyPart F) p, fun p x hx => ?_⟩
  rw [DirectSum.summand_def] at hx
  obtain ⟨x, rfl⟩ := hx
  rw [DirectSum.toModule_lof]
  rfl

variable {F} {θ : CohomologyRing F →ₗ[ℂ] CohomologyRing F}
  (hθ : ∀ p, ∀ x ∈ DirectSum.summand ℂ (cohomologyPart F) p, θ x = ((-1 : ℂ) ^ p) • x)

include hθ in
theorem parity_mul {p : ℕ} {a : CohomologyRing F}
    (ha : a ∈ DirectSum.summand ℂ (cohomologyPart F) p) (x : CohomologyRing F) :
    θ (a * x) = ((-1 : ℂ) ^ p) • (a * θ x) := by
  induction x using cohomology_induction with
  | h0 => rw [mul_zero, map_zero, mul_zero, smul_zero]
  | hadd x y hx hy => rw [mul_add, map_add, map_add, mul_add, smul_add, hx, hy]
  | hof q x hx =>
    rw [hθ (p + q) _ (SetLike.mul_mem_graded ha hx), hθ q x hx, mul_smul_comm, smul_smul, pow_add]

include hθ in
theorem cohomologyForm_parity (x : CohomologyRing F) :
    cohomologyForm F (θ x) = cohomologyForm F x := by
  induction x using cohomology_induction with
  | h0 => rw [map_zero]
  | hadd x y hx hy => rw [map_add, map_add, map_add, hx, hy]
  | hof p x hx =>
    rw [hθ p x hx, map_smul]
    rcases Nat.even_or_odd p with h | h
    · rw [h.neg_one_pow, one_smul]
    · rw [cohomologyForm_eq_zero F hx h, smul_zero]

theorem neg_one_pow_eq_iff (p q : ℕ) : (-1 : ℂ) ^ p = (-1) ^ q ↔ (Odd p ↔ Odd q) := by
  rcases Nat.even_or_odd p with hp | hp <;> rcases Nat.even_or_odd q with hq | hq
  · simp [hp.neg_one_pow, hq.neg_one_pow, Nat.not_odd_iff_even.mpr hp, Nat.not_odd_iff_even.mpr hq]
  · simp only [hp.neg_one_pow, hq.neg_one_pow, Nat.not_odd_iff_even.mpr hp, hq, iff_true]
    norm_num
  · simp only [hp.neg_one_pow, hq.neg_one_pow, Nat.not_odd_iff_even.mpr hq, hp, iff_false]
    norm_num
  · simp [hp.neg_one_pow, hq.neg_one_pow, hp, hq]

variable {I : Type} [Fintype I] (φ : Module.Basis I ℂ (CohomologyRing F)) (deg : I → ℕ)
    (hφ : ∀ i, φ i ∈ DirectSum.summand ℂ (cohomologyPart F) (deg i))

include hθ hφ in
theorem repr_parity (x : CohomologyRing F) (b : I) :
    φ.repr (θ x) b = (-1) ^ deg b * φ.repr x b := by
  classical
  conv_lhs => rw [← φ.sum_repr x]
  rw [map_sum, map_sum, Finsupp.finsetSum_apply, Finset.sum_eq_single b]
  · rw [map_smul, hθ _ _ (hφ b), map_smul, map_smul, Finsupp.smul_apply, Finsupp.smul_apply,
      φ.repr_self, Finsupp.single_eq_same, smul_eq_mul, smul_eq_mul, mul_one, mul_comm]
  · intro i _ hi
    rw [map_smul, hθ _ _ (hφ i), map_smul, map_smul, Finsupp.smul_apply, Finsupp.smul_apply,
      φ.repr_self, Finsupp.single_eq_of_ne (Ne.symm hi), smul_zero, smul_zero]
  · exact fun h => absurd (Finset.mem_univ _) h

include hφ in
/-- A class that the parity involution multiplies by a sign has coordinates of that parity only. -/
theorem repr_ne_zero_parity (x : CohomologyRing F) (p : ℕ) (hx : θ x = ((-1 : ℂ) ^ p) • x)
    (hθ : ∀ p, ∀ x ∈ DirectSum.summand ℂ (cohomologyPart F) p, θ x = ((-1 : ℂ) ^ p) • x) (b : I)
    (hb : φ.repr x b ≠ 0) : Odd (deg b) ↔ Odd p := by
  have h := repr_parity hθ φ deg hφ x b
  rw [hx, map_smul, Finsupp.smul_apply, smul_eq_mul] at h
  exact ((neg_one_pow_eq_iff p (deg b)).mp (mul_right_cancel₀ hb h)).symm

variable [DecidableEq I]

theorem cohomologyForm_dual (i j : I) :
    cohomologyForm F (φ j * dualVectors F φ i) = if j = i then 1 else 0 := by
  rw [cohomologyForm_mul, tauCetiPoincarePairing_dualVectors]

include hθ hφ in
theorem dualVectors_parity (e : I) : θ (dualVectors F φ e) = ((-1 : ℂ) ^ deg e) • dualVectors F φ e := by
  have h1 := dual_expansion φ (dualVectors F φ) (cohomologyForm F) (cohomologyForm_dual φ)
    (θ (dualVectors F φ e))
  rw [← h1, Finset.sum_eq_single e]
  · congr 1
    have h2 := cohomologyForm_parity hθ (φ e * dualVectors F φ e)
    rw [parity_mul hθ (hφ e), map_smul, cohomologyForm_dual, ite_eq_left rfl, smul_eq_mul] at h2
    have h3 : (-1 : ℂ) ^ deg e * (-1) ^ deg e = 1 := by
      rw [← mul_pow]
      simp
    calc _ = (-1 : ℂ) ^ deg e * ((-1) ^ deg e * cohomologyForm F (φ e * θ (dualVectors F φ e))) := by
          rw [← mul_assoc, h3, one_mul]
      _ = _ := by rw [h2, mul_one]
  · intro j _ hj
    have h2 := cohomologyForm_parity hθ (φ j * dualVectors F φ e)
    rw [parity_mul hθ (hφ j), map_smul, cohomologyForm_dual, ite_eq_right hj, smul_eq_mul] at h2
    rw [(mul_eq_zero.mp h2).resolve_left (pow_ne_zero _ (by norm_num)), zero_smul]
  · exact fun h => absurd (Finset.mem_univ _) h

include hφ in
/-- Multiplication by a class of even degree preserves parity in a homogeneous basis. -/
theorem repr_even_mul_basis {l : ℕ} {c : CohomologyRing F}
    (hc : c ∈ DirectSum.summand ℂ (cohomologyPart F) (2 * l)) (a b : I)
    (h : φ.repr (c * φ b) a ≠ 0) : Odd (deg a) ↔ Odd (deg b) := by
  obtain ⟨θ, hθ⟩ := exists_parity_involution F
  refine repr_ne_zero_parity φ deg hφ (c * φ b) (deg b) ?_ hθ a h
  rw [parity_mul hθ hc, hθ _ _ (hφ b), mul_smul_comm, (even_two_mul l).neg_one_pow, one_smul]

include hφ in
theorem repr_even_mul_dual {l : ℕ} {c : CohomologyRing F}
    (hc : c ∈ DirectSum.summand ℂ (cohomologyPart F) (2 * l)) (b e : I)
    (h : φ.repr (c * dualVectors F φ e) b ≠ 0) : Odd (deg b) ↔ Odd (deg e) := by
  obtain ⟨θ, hθ⟩ := exists_parity_involution F
  refine repr_ne_zero_parity φ deg hφ (c * dualVectors F φ e) (deg e) ?_ hθ b h
  rw [parity_mul hθ hc, dualVectors_parity hθ φ deg hφ, mul_smul_comm,
    (even_two_mul l).neg_one_pow, one_smul]

include hφ in
theorem repr_one_parity (b : I) (h : φ.repr 1 b ≠ 0) : ¬ Odd (deg b) := by
  obtain ⟨θ, hθ⟩ := exists_parity_involution F
  have h1 := repr_ne_zero_parity φ deg hφ 1 0 (hθ 0 1
    (SetLike.GradedOne.one_mem (A := DirectSum.summand ℂ (cohomologyPart F)))) hθ b h
  rw [h1]
  simp

include hφ in
omit [Fintype I] [DecidableEq I] in
/-- The sign of moving a basis class past a class in the integral. -/
theorem cohomologyForm_mul_basis {p : ℕ} {y : CohomologyRing F}
    (hy : y ∈ DirectSum.summand ℂ (cohomologyPart F) p) (e : I) :
    (-1) ^ deg e * cohomologyForm F (y * φ e) = cohomologyForm F (φ e * y) := by
  rw [cohomology_mul_koszul F (hφ e) hy]
  rcases Nat.even_or_odd (deg e) with he | ho
  · rw [he.neg_one_pow, one_mul, ite_eq_right fun h => ?_, one_smul]
    exact Nat.not_odd_iff_even.mpr he ((Int.odd_coe_nat _).mp h.1)
  · rcases Nat.even_or_odd p with hp | hp
    · have h : cohomologyForm F (y * φ e) = 0 :=
        cohomologyForm_eq_zero F (SetLike.mul_mem_graded hy (hφ e)) (hp.add_odd ho)
      rw [map_zsmul, h, mul_zero, smul_zero]
    · rw [ho.neg_one_pow, ite_eq_left ⟨(Int.odd_coe_nat _).mpr ho, (Int.odd_coe_nat _).mpr hp⟩,
        map_zsmul, neg_one_smul, neg_one_mul]

end HodgeAtoms.QRR
