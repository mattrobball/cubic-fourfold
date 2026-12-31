module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_operators
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.descended_connection_formulas.cone_bulk_vanishing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.connection_intertwiner_derivatives.coordinates_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_fixed_decomposition.substitution_chain_rule.bulk_free_coordinates_dense.continuous_operations
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.laurent_graded_completion.api
import Mathlib.Tactic.NoncommRing

public section

open scoped TensorProduct

namespace HodgeAtoms

open BlowupCoefficientRings

set_option cleanup.letToHave false in
/-- The operators of a Laurent cone-and-bulk completion commute up to sign: the substitution
`z ↦ -z` commutes with the parity involution, with the bulk derivatives and with the curve
derivations, the parity involution commutes with the curve derivations, and it commutes with the
derivative in a bulk coordinate up to the sign of the parity of this coordinate. -/
theorem LaurentConeBulkOperators.commutation
    {T : Type} [Ring T] [Algebra ℂ T] [τ : TopologicalSpace T]
    {C : Type} [AddCommMonoid C] {d : {k : ℕ // 0 < k} → ℕ}
    {z a : T} {Q : C → T} {b : {k : ℕ // 0 < k} → T}
    (ops : LaurentConeBulkOperators T C d z a Q b) :
    (∀ x, ops.parity (ops.reflect x) = ops.reflect (ops.parity x)) ∧
    (∀ k x, ops.bulkDerivative k (ops.reflect x) = ops.reflect (ops.bulkDerivative k x)) ∧
    (∀ χ w x, ops.curveDerivation χ w (ops.reflect x) =
      ops.reflect (ops.curveDerivation χ w x)) ∧
    (∀ k x, ops.bulkDerivative k (ops.parity x) =
      (-1 : ℂ) ^ d k • ops.parity (ops.bulkDerivative k x)) ∧
    (∀ χ w x, ops.curveDerivation χ w (ops.parity x) =
      ops.parity (ops.curveDerivation χ w x)) := by
  classical
  obtain ⟨degA, -, laur, -, degC, wt, -, data, -, s_map, cfun, hc_eq, hcoords,
    hs_s, hRef, hPar, -, hBulk, hCurve⟩ := ops.actual
  let : CommRing laur.1 := laur.2.1
  let : Algebra ℂ laur.1 := laur.2.2.1
  have hcOps := degreewiseCompletionContinuousOperations data.quotData hcoords.1 hcoords.2.1
  have : ContinuousAdd T := hcOps.1
  have : ContinuousConstSMul ℂ T := hcOps.2
  have hsub : ∀ {f g : T → T}, Continuous f → Continuous g → Continuous fun x => f x - g x := by
    intro f g hf hg
    refine (hf.add (hg.const_smul (-1 : ℂ))).congr fun x => ?_
    change f x + (-1 : ℂ) • g x = f x - g x
    rw [neg_one_smul, sub_eq_add_neg]
  have hext : ∀ f g : laur.1, (∀ j k, cfun j k f = cfun j k g) → f = g := by
    intro f g h
    refine sub_eq_zero.mp (LaurentCompletionPresentation.eq_zero_of_coefficient
      (LaurentGradedCompletionData.presentation laur) (f - g) fun j k => ?_)
    have hc := h j k
    rw [hc_eq] at hc
    rw [map_sub, sub_eq_zero]
    exact hc
  have hkill := fun (P : T →ₗ[ℂ] T) (hP : Continuous P) (α β : T → T)
      (hmul : ∀ x y, P (x * y) = P x * α y + β x * P y) (hs : ∀ f : laur.1, P (s_map f) = 0)
      (hQ : ∀ c, P (Q c) = 0) (hb : ∀ k, P (b k) = 0) (x : T) =>
    (LinearMap.congr_fun (laurentConeBulk_twisted_map_eq_zero degA laur degC wt data hcoords s_map
      hs_s P hP α β hmul hs hQ hb) x : P x = 0)
  have hRP : ∀ x, ops.parity (ops.reflect x) = ops.reflect (ops.parity x) := by
    refine fun x => sub_eq_zero.mp (hkill (ops.parity.toLinearMap ∘ₗ ops.reflect.toLinearMap -
      ops.reflect.toLinearMap ∘ₗ ops.parity.toLinearMap)
      (hsub (ops.parity_continuous.comp ops.reflect_continuous)
        (ops.reflect_continuous.comp ops.parity_continuous))
      (fun y => ops.parity (ops.reflect y)) (fun x => ops.reflect (ops.parity x)) ?_ ?_ ?_ ?_ x)
    · intro x y
      change ops.parity (ops.reflect (x * y)) - ops.reflect (ops.parity (x * y)) =
        (ops.parity (ops.reflect x) - ops.reflect (ops.parity x)) * _ +
          _ * (ops.parity (ops.reflect y) - ops.reflect (ops.parity y))
      simp only [map_mul]
      noncomm_ring
    · intro f
      obtain ⟨f', -, h⟩ := hRef f
      have h' : ops.reflect (s_map f) = s_map f' := h
      have hp : ∀ f, ops.parity (s_map f) = s_map f := hPar
      change ops.parity (ops.reflect (s_map f)) - ops.reflect (ops.parity (s_map f)) = 0
      rw [hp, h', hp, sub_self]
    · intro c
      change ops.parity (ops.reflect (Q c)) - ops.reflect (ops.parity (Q c)) = 0
      rw [ops.reflect_Q, ops.parity_Q, ops.reflect_Q, sub_self]
    · intro k
      change ops.parity (ops.reflect (b k)) - ops.reflect (ops.parity (b k)) = 0
      rw [ops.reflect_b, ops.parity_b, map_smul, ops.reflect_b, sub_self]
  refine ⟨hRP, fun k x => ?_, fun χ w x => ?_, fun k x => ?_, fun χ w x => ?_⟩
  · refine sub_eq_zero.mp (hkill (ops.bulkDerivative k ∘ₗ ops.reflect.toLinearMap -
      ops.reflect.toLinearMap ∘ₗ ops.bulkDerivative k)
      (hsub ((ops.bulkDerivative_continuous k).comp ops.reflect_continuous)
        (ops.reflect_continuous.comp (ops.bulkDerivative_continuous k)))
      (fun y => ops.reflect y)
      (fun x => ops.reflect (if Odd (d k) then ops.parity x else x)) ?_ ?_ ?_ ?_ x)
    · intro x y
      change ops.bulkDerivative k (ops.reflect (x * y)) - ops.reflect (ops.bulkDerivative k (x * y)) =
        (ops.bulkDerivative k (ops.reflect x) - ops.reflect (ops.bulkDerivative k x)) * _ +
          _ * (ops.bulkDerivative k (ops.reflect y) - ops.reflect (ops.bulkDerivative k y))
      rw [map_mul, ops.bulkDerivative_mul, ops.bulkDerivative_mul, map_add, map_mul, map_mul]
      split_ifs
      · rw [hRP]
        noncomm_ring
      · noncomm_ring
    · intro f
      obtain ⟨f', -, h⟩ := hRef f
      have h' : ops.reflect (s_map f) = s_map f' := h
      have hB : ∀ f, ops.bulkDerivative k (s_map f) = 0 := hBulk k
      change ops.bulkDerivative k (ops.reflect (s_map f)) -
        ops.reflect (ops.bulkDerivative k (s_map f)) = 0
      rw [h', hB, hB, map_zero, sub_self]
    · intro c
      change ops.bulkDerivative k (ops.reflect (Q c)) - ops.reflect (ops.bulkDerivative k (Q c)) = 0
      rw [ops.reflect_Q, ops.bulkDerivative_Q, map_zero, sub_self]
    · intro l
      change ops.bulkDerivative k (ops.reflect (b l)) - ops.reflect (ops.bulkDerivative k (b l)) = 0
      rw [ops.reflect_b, ops.bulkDerivative_b]
      split_ifs
      · rw [map_one, sub_self]
      · rw [map_zero, sub_self]
  · refine sub_eq_zero.mp (hkill (ops.curveDerivation χ w ∘ₗ ops.reflect.toLinearMap -
      ops.reflect.toLinearMap ∘ₗ ops.curveDerivation χ w)
      (hsub ((ops.curveDerivation_continuous χ w).comp ops.reflect_continuous)
        (ops.reflect_continuous.comp (ops.curveDerivation_continuous χ w)))
      (fun y => ops.reflect y) (fun x => ops.reflect x) ?_ ?_ ?_ ?_ x)
    · intro x y
      change ops.curveDerivation χ w (ops.reflect (x * y)) -
          ops.reflect (ops.curveDerivation χ w (x * y)) =
        (ops.curveDerivation χ w (ops.reflect x) - ops.reflect (ops.curveDerivation χ w x)) * _ +
          _ * (ops.curveDerivation χ w (ops.reflect y) - ops.reflect (ops.curveDerivation χ w y))
      rw [map_mul, ops.curveDerivation_mul, ops.curveDerivation_mul, map_add, map_mul, map_mul]
      noncomm_ring
    · intro f
      obtain ⟨f₁, h₁, e₁⟩ := hRef f
      obtain ⟨f₂, h₂, e₂⟩ := hCurve χ w f₁
      obtain ⟨f₃, h₃, e₃⟩ := hCurve χ w f
      obtain ⟨f₄, h₄, e₄⟩ := hRef f₃
      have e₁' : ops.reflect (s_map f) = s_map f₁ := e₁
      have e₂' : ops.curveDerivation χ w (s_map f₁) = s_map f₂ := e₂
      have e₃' : ops.curveDerivation χ w (s_map f) = s_map f₃ := e₃
      have e₄' : ops.reflect (s_map f₃) = s_map f₄ := e₄
      change ops.curveDerivation χ w (ops.reflect (s_map f)) -
        ops.reflect (ops.curveDerivation χ w (s_map f)) = 0
      rw [e₁', e₂', e₃', e₄', hext f₂ f₄ fun j k => by rw [h₂, h₁, h₄, h₃, mul_left_comm], sub_self]
    · intro c
      change ops.curveDerivation χ w (ops.reflect (Q c)) -
        ops.reflect (ops.curveDerivation χ w (Q c)) = 0
      rw [ops.reflect_Q, ops.curveDerivation_Q, map_smul, ops.reflect_Q, sub_self]
    · intro k
      change ops.curveDerivation χ w (ops.reflect (b k)) -
        ops.reflect (ops.curveDerivation χ w (b k)) = 0
      rw [ops.reflect_b, ops.curveDerivation_b, map_zero, sub_self]
  · have hsq : (-1 : ℂ) ^ d k * (-1 : ℂ) ^ d k = 1 := by
      rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
    refine sub_eq_zero.mp (hkill (ops.bulkDerivative k ∘ₗ ops.parity.toLinearMap -
      (-1 : ℂ) ^ d k • (ops.parity.toLinearMap ∘ₗ ops.bulkDerivative k))
      (hsub ((ops.bulkDerivative_continuous k).comp ops.parity_continuous)
        ((ops.parity_continuous.comp (ops.bulkDerivative_continuous k)).const_smul _))
      (fun y => ops.parity y)
      (fun x => ops.parity (if Odd (d k) then ops.parity x else x)) ?_ ?_ ?_ ?_ x)
    · intro x y
      change ops.bulkDerivative k (ops.parity (x * y)) -
          (-1 : ℂ) ^ d k • ops.parity (ops.bulkDerivative k (x * y)) =
        (ops.bulkDerivative k (ops.parity x) - (-1 : ℂ) ^ d k • ops.parity (ops.bulkDerivative k x)) *
            _ +
          _ * (ops.bulkDerivative k (ops.parity y) -
            (-1 : ℂ) ^ d k • ops.parity (ops.bulkDerivative k y))
      rw [map_mul, ops.bulkDerivative_mul, ops.bulkDerivative_mul, map_add, map_mul, map_mul,
        smul_add, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm]
      split_ifs <;> abel
    · intro f
      have hp : ∀ f, ops.parity (s_map f) = s_map f := hPar
      have hB : ∀ f, ops.bulkDerivative k (s_map f) = 0 := hBulk k
      change ops.bulkDerivative k (ops.parity (s_map f)) -
        (-1 : ℂ) ^ d k • ops.parity (ops.bulkDerivative k (s_map f)) = 0
      rw [hp, hB, map_zero, smul_zero, sub_self]
    · intro c
      change ops.bulkDerivative k (ops.parity (Q c)) -
        (-1 : ℂ) ^ d k • ops.parity (ops.bulkDerivative k (Q c)) = 0
      rw [ops.parity_Q, ops.bulkDerivative_Q, map_zero, smul_zero, sub_self]
    · intro l
      change ops.bulkDerivative k (ops.parity (b l)) -
        (-1 : ℂ) ^ d k • ops.parity (ops.bulkDerivative k (b l)) = 0
      rw [ops.parity_b, map_smul, ops.bulkDerivative_b]
      split_ifs with h
      · rw [map_one, h, sub_self]
      · rw [map_zero, smul_zero, smul_zero, sub_self]
  · refine sub_eq_zero.mp (hkill (ops.curveDerivation χ w ∘ₗ ops.parity.toLinearMap -
      ops.parity.toLinearMap ∘ₗ ops.curveDerivation χ w)
      (hsub ((ops.curveDerivation_continuous χ w).comp ops.parity_continuous)
        (ops.parity_continuous.comp (ops.curveDerivation_continuous χ w)))
      (fun y => ops.parity y) (fun x => ops.parity x) ?_ ?_ ?_ ?_ x)
    · intro x y
      change ops.curveDerivation χ w (ops.parity (x * y)) -
          ops.parity (ops.curveDerivation χ w (x * y)) =
        (ops.curveDerivation χ w (ops.parity x) - ops.parity (ops.curveDerivation χ w x)) * _ +
          _ * (ops.curveDerivation χ w (ops.parity y) - ops.parity (ops.curveDerivation χ w y))
      rw [map_mul, ops.curveDerivation_mul, ops.curveDerivation_mul, map_add, map_mul, map_mul]
      noncomm_ring
    · intro f
      obtain ⟨f', -, h⟩ := hCurve χ w f
      have h' : ops.curveDerivation χ w (s_map f) = s_map f' := h
      have hp : ∀ f, ops.parity (s_map f) = s_map f := hPar
      change ops.curveDerivation χ w (ops.parity (s_map f)) -
        ops.parity (ops.curveDerivation χ w (s_map f)) = 0
      rw [hp, h', hp, sub_self]
    · intro c
      change ops.curveDerivation χ w (ops.parity (Q c)) -
        ops.parity (ops.curveDerivation χ w (Q c)) = 0
      rw [ops.parity_Q, ops.curveDerivation_Q, map_smul, ops.parity_Q, sub_self]
    · intro k
      change ops.curveDerivation χ w (ops.parity (b k)) -
        ops.parity (ops.curveDerivation χ w (b k)) = 0
      rw [ops.parity_b, map_smul, ops.curveDerivation_b, map_zero, smul_zero, sub_self]

end HodgeAtoms
