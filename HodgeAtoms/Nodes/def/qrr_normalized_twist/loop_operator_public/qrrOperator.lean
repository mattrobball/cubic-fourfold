module

public meta import HodgeAtoms.Blueprint.Attr
import TauCeti.RingTheory.GradedAlgebra.DirectSum
public import HodgeAtoms.Nodes.«def».qrr_admissible_completion.loop_module_public.loop
import HodgeAtoms.Nodes.«def».qrr_admissible_completion.loop_module_public.loopDegree.api
public import HodgeAtoms.Nodes.«def».qrr_normalized_twist.geometry_public.CohomologyRing
import HodgeAtoms.Nodes.«def».qrr_normalized_twist.loop_operator
import HodgeAtoms.Nodes.«def».qrr_normalized_twist.qrr_operator
public import HodgeAtoms.Nodes.«def».qrr_normalized_twist.qrr_operator_public.qrrStageOperator_smul
public import Mathlib.CategoryTheory.Action.Basic
public import Mathlib.Data.Int.Range
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.graded_cohomology_ring_public.singularCohomologyGAlgebra
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.singular_cohomology_gring

public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicTopology TauCeti.AlgebraicGeometry
open scoped DirectSum TensorProduct

namespace HodgeAtoms.QRR

variable (F : SmoothProjectiveComplexVariety) {Γ J : Type} [AddCommMonoid Γ] [LinearOrder J]
  (degΓ : Γ →+ ℤ) (ω : Γ → ℝ) (degx : J → ℤ) (pos : J → ℕ)
  {ι : Type} [Fintype ι] (weight : ι → ℤ) (ch : ι → ℕ → CohomologyRing F)



theorem qrrOperator_mem (hweight : ∀ α, weight α ≠ 0) (hch : ∀ α l, ch α l ∈ DirectSum.summand ℂ (cohomologyPart F) (2 * l))

    (h : ∀ n, LoopStage ω degx pos (CohomologyRing F) n) (hh : h ∈ loop degΓ ω degx pos (cohomologyPart F)) :
    (fun n => qrrStageOperator ω degx pos (CohomologyRing F) weight ch hweight n (h n)) ∈ loop degΓ ω degx pos (cohomologyPart F) := by
  change h ∈ ⨆ w, loopDegree degΓ ω degx pos (cohomologyPart F) w at hh
  change _ ∈ ⨆ w, loopDegree degΓ ω degx pos (cohomologyPart F) w
  induction hh using Submodule.iSup_induction' with
  | mem w h hw =>
    rw [mem_loopDegree_iff] at hw
    refine Submodule.mem_iSup_of_mem w
      ((mem_loopDegree_iff degΓ ω degx pos (cohomologyPart F) _ _).mpr ⟨fun n => ?_, fun n => ?_⟩)
    · exact (loopTransition_qrrStageOperator ω degx pos (CohomologyRing F) weight ch hweight n _).trans
        (congrArg _ (hw.1 n))
    · exact qrrStageOperator_mem F degΓ ω degx pos weight ch hweight hch n w _ (hw.2 n)
  | zero =>
    simp only [Pi.zero_apply, map_zero]
    exact Submodule.zero_mem _
  | add a b _ _ ha hb =>
    simp only [Pi.add_apply, map_add]
    exact Submodule.add_mem _ ha hb

/-- The QRR operator on the loop module, multiplication by the exponential of the QRR exponent.
The weights are nonzero: the parameters `s_k = (-1)^k (k-1)! (αλ)⁻ᵏ` involve `α⁻ᵏ` and are
undefined at weight zero. -/
def qrrOperator (hweight : ∀ α, weight α ≠ 0) (hch : ∀ α l, ch α l ∈ DirectSum.summand ℂ (cohomologyPart F) (2 * l))
    :
    Module.End (coefficientRing degΓ ω degx pos) (loop degΓ ω degx pos (cohomologyPart F)) where
  toFun h := ⟨fun n => qrrStageOperator ω degx pos (CohomologyRing F) weight ch hweight n (h.1 n),
    qrrOperator_mem F degΓ ω degx pos weight ch hweight hch h.1 h.2⟩
  map_add' g h := by
    apply Subtype.ext
    funext n
    exact map_add _ _ _
  map_smul' a h := by
    apply Subtype.ext
    funext n
    exact qrrStageOperator_smul ω degx pos (CohomologyRing F) weight ch degΓ hweight n a _

end HodgeAtoms.QRR
