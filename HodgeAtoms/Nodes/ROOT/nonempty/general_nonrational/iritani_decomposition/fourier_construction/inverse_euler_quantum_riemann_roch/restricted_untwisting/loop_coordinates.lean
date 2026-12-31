module

public import HodgeAtoms.Nodes.«def».qrr_normalized_twist.j_function
public import HodgeAtoms.Nodes.«def».qrr_admissible_completion.loop_module_public.loopTransition
public import HodgeAtoms.Nodes.«def».qrr_normalized_twist.qrr_operator_public.loopStageMul
import HodgeAtoms.Nodes.«def».qrr_normalized_twist.j_function.api
import HodgeAtoms.Nodes.«def».qrr_normalized_twist.qrr_operator_private.helpers_1
import HodgeAtoms.Nodes.«def».qrr_normalized_twist.qrr_operator_public.stageLambda.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.definitions.api
import Mathlib.Tactic.Ring

public section

open scoped TensorProduct BigOperators

namespace HodgeAtoms.QRR

variable {Γ J : Type} [AddCommMonoid Γ] [LinearOrder J] (ω : Γ → ℝ) (degx : J → ℤ) (pos : J → ℕ)
  {H : Type} [Ring H] [Algebra ℂ H] {I : Type} (φ : Module.Basis I ℂ H)

/-- The coordinate along `φ_a z^k` of an element of a stage of the loop module. -/
noncomputable def loopCoord (n : ℕ) (k : ℤ) (a : I) :
    LoopStage ω degx pos H n →ₗ[ℂ] Stage ω degx pos n where
  toFun x := (φ.baseChange (Stage ω degx pos n)).repr (loopCoeff ω degx pos n k x) a
  map_add' x y := by rw [map_add, map_add, Finsupp.add_apply]
  map_smul' c x := by
    rw [map_smul, RingHom.id_apply, ← algebraMap_smul (Stage ω degx pos n) c, map_smul,
      Finsupp.smul_apply, algebraMap_smul]

theorem loopCoord_def (n : ℕ) (k : ℤ) (a : I) (x : LoopStage ω degx pos H n) :
    loopCoord ω degx pos φ n k a x =
      (φ.baseChange (Stage ω degx pos n)).repr (loopCoeff ω degx pos n k x) a := by rfl

theorem loopCoord_tmul (n : ℕ) (k : ℤ) (a : I) (f : LaurentSeries (Stage ω degx pos n)) (x : H) :
    loopCoord ω degx pos φ n k a (f ⊗ₜ[ℂ] x) = φ.repr x a • f.coeff k := by
  rw [loopCoord_def, loopCoeff_tmul, Module.Basis.baseChange_repr_tmul]

/-- The coordinates determine an element of a stage. -/
theorem loopCoord_ext (n : ℕ) (x y : LoopStage ω degx pos H n)
    (h : ∀ k a, loopCoord ω degx pos φ n k a x = loopCoord ω degx pos φ n k a y) : x = y := by
  have hc : ∀ (z : LoopStage ω degx pos H n) k a, loopCoord ω degx pos φ n k a z =
      ((φ.baseChange (LaurentSeries (Stage ω degx pos n))).repr z a).coeff k := by
    intro z k a
    induction z using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero, Finsupp.zero_apply, HahnSeries.coeff_zero]
    | tmul f v =>
      rw [loopCoord_tmul, Module.Basis.baseChange_repr_tmul, HahnSeries.coeff_smul]
    | add u v hu hv =>
      rw [map_add, map_add, Finsupp.add_apply, HahnSeries.coeff_add, hu, hv]
  apply (φ.baseChange (LaurentSeries (Stage ω degx pos n))).repr.injective
  ext a k
  rw [← hc, ← hc, h]

/-- The coordinates of a product with `λ⁻ᵉ zᵖ ψ`. -/
theorem loopCoord_loopStageMul [Fintype I] (n e : ℕ) (p : ℤ) (ψ : H) (k : ℤ) (a : I)
    (x : LoopStage ω degx pos H n) :
    loopCoord ω degx pos φ n k a (loopStageMul ω degx pos H n e p ψ x) =
      ∑ b, (φ.repr (ψ * φ b) a • stageLambda ω degx pos n e) *
        loopCoord ω degx pos φ n (k - p) b x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul f v =>
    rw [loopStageMul_tmul, loopCoord_tmul, HahnSeries.coeff_single_mul]
    simp only [loopCoord_tmul]
    have h : φ.repr (ψ * v) a = ∑ b, φ.repr (ψ * φ b) a * φ.repr v b := by
      conv_lhs => rw [← φ.sum_repr v]
      rw [Finset.mul_sum, map_sum, Finsupp.finsetSum_apply]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [mul_smul_comm, map_smul, Finsupp.smul_apply, smul_eq_mul, mul_comm]
    rw [h, Finset.sum_smul]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [smul_mul_smul_comm]
  | add u v hu hv =>
    rw [map_add, map_add, hu, hv, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [map_add, mul_add]

/-- The coordinates commute with the transitions of the stages. -/
theorem loopCoord_loopTransition (n : ℕ) (k : ℤ) (a : I) (x : LoopStage ω degx pos H (n + 1)) :
    loopCoord ω degx pos φ n k a (loopTransition ω degx pos H n x) =
      stageTransition ω degx pos n (loopCoord ω degx pos φ (n + 1) k a x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul f v =>
    have h : loopTransition ω degx pos H n (f ⊗ₜ[ℂ] v) = (laurentTransition ω degx pos n f) ⊗ₜ[ℂ] v :=
      TensorProduct.map_tmul _ _ _ _
    rw [h, loopCoord_tmul, loopCoord_tmul, map_smul]
    rfl
  | add u v hu hv => rw [map_add, map_add, map_add, map_add, hu, hv]

end HodgeAtoms.QRR
