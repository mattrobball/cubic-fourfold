module

public meta import HodgeAtoms.Blueprint.Attr
import TauCeti.RingTheory.GradedAlgebra.DirectSum
public import HodgeAtoms.Nodes.«def».qrr_admissible_completion.loop_module_public.loopStageDegree
import HodgeAtoms.Nodes.«def».qrr_admissible_completion.loop_module_public.loopStageDegree.api
import HodgeAtoms.Nodes.«def».qrr_admissible_completion.polynomial_filtration
public import HodgeAtoms.Nodes.«def».qrr_normalized_twist.geometry_public.CohomologyRing
import HodgeAtoms.Nodes.«def».qrr_normalized_twist.qrr_operator
import HodgeAtoms.Nodes.«def».qrr_normalized_twist.qrr_operator_private.helpers_1
import HodgeAtoms.Nodes.«def».qrr_normalized_twist.qrr_operator_private.helpers_2
public import HodgeAtoms.Nodes.«def».qrr_normalized_twist.qrr_operator_public.loopStageMul
public import HodgeAtoms.Nodes.«def».qrr_normalized_twist.qrr_operator_public.qrrStageOperator
import HodgeAtoms.Nodes.«def».qrr_normalized_twist.qrr_operator_public.qrrStageOperator.api
import HodgeAtoms.Nodes.«def».qrr_normalized_twist.qrr_operator_public.qrrTerm.api
public import Mathlib.Data.Int.Range
import Mathlib.RingTheory.GradedAlgebra.TensorProduct
import Mathlib.RingTheory.HopfAlgebra.TensorProduct
import TauCeti.Algebra.TensorProduct.BaseChange
import TauCeti.RingTheory.TensorProduct.IsDomain
import TauCeti.Topology.Algebra.Module.ModuleTopology
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.graded_cohomology_ring_public.singularCohomologyGAlgebra
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.singular_cohomology_gring

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicTopology TauCeti.AlgebraicGeometry
open scoped DirectSum TensorProduct

namespace HodgeAtoms.QRR

variable (F : SmoothProjectiveComplexVariety) {Γ J : Type} [AddCommMonoid Γ] [LinearOrder J]
  (degΓ : Γ →+ ℤ) (ω : Γ → ℝ) (degx : J → ℤ) (pos : J → ℕ)
  {ι : Type} [Fintype ι] (weight : ι → ℤ) (ch : ι → ℕ → CohomologyRing F)

theorem loopStageMul_mem (n k l : ℕ) (p : ℤ) (φ : CohomologyRing F)
    (hφ : φ ∈ DirectSum.summand ℂ (cohomologyPart F) (2 * l)) (hk : (k : ℤ) = l + p) (w : ℤ)
    (t : LoopStage ω degx pos (CohomologyRing F) n)
    (ht : t ∈ loopStageDegree degΓ ω degx pos (cohomologyPart F) n w) :
    loopStageMul ω degx pos (CohomologyRing F) n k p φ t ∈
      loopStageDegree degΓ ω degx pos (cohomologyPart F) n w := by
  rw [loopStageDegree_eq_span] at ht ⊢
  induction ht using Submodule.span_induction with
  | mem t h =>
    obtain ⟨i, ψ, f, hψ, hf, rfl⟩ := h
    refine Submodule.subset_span ⟨2 * l + i, φ * ψ, _, SetLike.mul_mem_graded hφ hψ,
      fun j => ?_, loopStageMul_tmul ω degx pos (CohomologyRing F) n k p φ f ψ⟩
    rw [HahnSeries.coeff_single_mul]
    let gr := polyGradedAlgebra degx degΓ
    have h := TauCeti.GradedAlgebra.mul_mem_quotientPiece (polyGrading degΓ degx).piece
      (filtration ω degx pos n) (stageLambda_mem ω degx pos degΓ n k) (hf (j - p))
    have e : -2 * (k : ℤ) + (w - (i : ℤ) - 2 * (j - p)) =
        w - ((2 * l + i : ℕ) : ℤ) - 2 * j := by
      push_cast
      rw [hk]
      ring
    rwa [e] at h
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | smul c a _ ha => rw [map_smul]; exact Submodule.smul_mem _ c ha

theorem qrrStageOperator_mem (hweight : ∀ α, weight α ≠ 0) (hch : ∀ α l, ch α l ∈ DirectSum.summand ℂ (cohomologyPart F) (2 * l))
    (n : ℕ) (w : ℤ)
    (t : LoopStage ω degx pos (CohomologyRing F) n) (ht : t ∈ loopStageDegree degΓ ω degx pos (cohomologyPart F) n w) :
    qrrStageOperator ω degx pos (CohomologyRing F) weight ch hweight n t ∈ loopStageDegree degΓ ω degx pos (cohomologyPart F) n w := by
  have h1 : ∀ x ∈ loopStageDegree degΓ ω degx pos (cohomologyPart F) n w,
      Algebra.lmul ℂ (LoopStage ω degx pos (CohomologyRing F) n)
        (qrrExponent ω degx pos (CohomologyRing F) weight ch n) x ∈
          loopStageDegree degΓ ω degx pos (cohomologyPart F) n w := by
    intro x hx
    simp only [lmul_qrrExponent, lmul_qrrTerm, LinearMap.sum_apply, LinearMap.smul_apply]
    refine Submodule.sum_mem _ fun k _ => Submodule.sum_mem _ fun α _ =>
      Submodule.sum_mem _ fun lm hlm => Submodule.smul_mem _ _ ?_
    refine loopStageMul_mem F degΓ ω degx pos n k lm.1 _ _ (hch α lm.1) ?_ w x hx
    have := Finset.HasAntidiagonal.mem_antidiagonal.mp hlm
    omega
  have h2 : ∀ (j : ℕ), ∀ x ∈ loopStageDegree degΓ ω degx pos (cohomologyPart F) n w,
      ((Algebra.lmul ℂ (LoopStage ω degx pos (CohomologyRing F) n)
        (qrrExponent ω degx pos (CohomologyRing F) weight ch n) :
          Module.End ℂ (LoopStage ω degx pos (CohomologyRing F) n)) ^ j) x ∈
        loopStageDegree degΓ ω degx pos (cohomologyPart F) n w := by
    intro j
    induction j with
    | zero => intro x hx; simpa using hx
    | succ j ih =>
      intro x hx
      rw [pow_succ, mul_apply_eq_comp]
      exact ih _ (h1 x hx)
  simp only [qrrStageOperator_eq_sum, LinearMap.sum_apply, LinearMap.smul_apply]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (h2 j t ht)



end HodgeAtoms.QRR
