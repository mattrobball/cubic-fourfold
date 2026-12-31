module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».qrr_admissible_completion.coefficient_ring
public import TauCeti.Algebra.Category.ModuleCat.Tower.Basic
public import HodgeAtoms.Nodes.«def».qrr_admissible_completion.degreewise_level_alg_hom_public.degreewiseCompletionOf
public import HodgeAtoms.Nodes.«def».qrr_admissible_completion.loop_module_public.loopLimit
public import HodgeAtoms.Nodes.«def».qrr_admissible_completion.loop_module_public.loopStageDegree
import HodgeAtoms.Nodes.«def».qrr_admissible_completion.loop_module_public.loopStageDegree.api
import HodgeAtoms.Nodes.«def».qrr_admissible_completion.polynomial_filtration

@[expose] public noncomputable section

open CategoryTheory Opposite
open scoped TensorProduct DirectSum

namespace HodgeAtoms.QRR

variable {Γ J : Type} [AddCommMonoid Γ] [LinearOrder J]
  (degΓ : Γ →+ ℤ) (ω : Γ → ℝ) (degx : J → ℤ) (pos : J → ℕ)
  (H : Type) [AddCommGroup H] [Module ℂ H]
  (V : ℕ → Type) [∀ n, AddCommGroup (V n)] [∀ n, Module ℂ (V n)]











theorem mem_loopLimit_iff (h : ∀ n, LoopStage ω degx pos H n) :
    h ∈ loopLimit ω degx pos H ↔ ∀ n, loopTransition ω degx pos H n (h (n + 1)) = h n := by
  have ht : ∀ n, (loopTower ω degx pos H).transition n = loopTransition ω degx pos H n :=
    fun n => by
      rw [TauCeti.ModuleTower.transition_def]
      exact congrArg ModuleCat.Hom.hom (Functor.ofOpSequence_map_homOfLE_succ _ n)
  exact (TauCeti.ModuleTower.mem_lim _).trans
    (forall_congr' fun n => by rw [ht n]; exact Iff.rfl)



theorem loopStage_smul_tmul (n : ℕ) (a : coefficientRing degΓ ω degx pos)
    (f : LaurentSeries (Stage ω degx pos n)) (φ : H) :
    a • (f ⊗ₜ[ℂ] φ : LoopStage ω degx pos H n) =
      (stageProjection degΓ ω degx pos n a • f) ⊗ₜ[ℂ] φ :=
  rfl


theorem loopStageDegree_smul (n : ℕ) (u v : ℤ)
    (x : ((polyQuotientData degΓ ω degx pos).quotientTower u).lim)
    (t : LoopStage ω degx pos (⨁ i, V i) n) (ht : t ∈ loopStageDegree degΓ ω degx pos V n v) :
    (degreewiseCompletionOf (polyQuotientData degΓ ω degx pos) u x :
      coefficientRing degΓ ω degx pos) • t ∈ loopStageDegree degΓ ω degx pos V n (u + v) := by
  rw [loopStageDegree_eq_span] at ht ⊢
  induction ht using Submodule.span_induction with
  | mem t h =>
    obtain ⟨i, φ, f, hφ, hf, rfl⟩ := h
    refine Submodule.subset_span ⟨i, φ, _, hφ, fun k => ?_,
      loopStage_smul_tmul degΓ ω degx pos (⨁ i, V i) n _ f φ⟩
    have h := TauCeti.GradedAlgebra.mul_mem_quotientPiece
      (polyGrading degΓ degx).piece (filtration ω degx pos n)
      (stageProjection_mem degΓ ω degx pos n u x) (hf k)
    rw [show u + v - (i : ℤ) - 2 * k = u + (v - (i : ℤ) - 2 * k) by ring]
    exact h
  | zero => rw [smul_zero]; exact Submodule.zero_mem _
  | add a b _ _ ha hb => rw [smul_add]; exact Submodule.add_mem _ ha hb
  | smul c a _ ha =>
    have h : (degreewiseCompletionOf (polyQuotientData degΓ ω degx pos) u x :
      coefficientRing degΓ ω degx pos) • (c • a) =
        c • ((degreewiseCompletionOf (polyQuotientData degΓ ω degx pos) u x :
          coefficientRing degΓ ω degx pos) • a) :=
      smul_comm (stageProjection degΓ ω degx pos n
        (degreewiseCompletionOf (polyQuotientData degΓ ω degx pos) u x)) c a
    rw [h]
    exact Submodule.smul_mem _ c ha







end HodgeAtoms.QRR
