module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Category.ModuleCat.Tower.Basic
import HodgeAtoms.Nodes.Concepts.NonnegativeZCoefficientSubring.api
import HodgeAtoms.Nodes.«def».qrr_admissible_completion.loop_module
public import HodgeAtoms.Nodes.«def».qrr_admissible_completion.loop_module_public.loopStagePositive

@[expose] public noncomputable section

open CategoryTheory Opposite
open scoped TensorProduct DirectSum

namespace HodgeAtoms.QRR

variable {Γ J : Type} [AddCommMonoid Γ] [LinearOrder J]
  (degΓ : Γ →+ ℤ) (ω : Γ → ℝ) (degx : J → ℤ) (pos : J → ℕ)
  (H : Type) [AddCommGroup H] [Module ℂ H]
  (V : ℕ → Type) [∀ n, AddCommGroup (V n)] [∀ n, Module ℂ (V n)]


















theorem loopStagePositive_smul (n : ℕ) (a : coefficientRing degΓ ω degx pos)
    (t : LoopStage ω degx pos H n) (ht : t ∈ loopStagePositive ω degx pos H n) :
    a • t ∈ loopStagePositive ω degx pos H n := by
  induction ht using Submodule.span_induction with
  | mem t h =>
    obtain ⟨φ, f, hf, rfl⟩ := h
    exact Submodule.subset_span ⟨φ, _, (Nodes.Concepts.mem_nonnegativeZCoefficientSubring_iff).mpr fun k hk => by
        simp [Nodes.Concepts.mem_nonnegativeZCoefficientSubring_iff.mp hf k hk],
      loopStage_smul_tmul degΓ ω degx pos H n _ f φ⟩
  | zero => rw [smul_zero]; exact Submodule.zero_mem _
  | add a b _ _ ha hb => rw [smul_add]; exact Submodule.add_mem _ ha hb
  | smul c b _ hb =>
    have h : a • (c • b) = c • (a • b) :=
      smul_comm (stageProjection degΓ ω degx pos n a) c b
    rw [h]
    exact Submodule.smul_mem _ c hb





end HodgeAtoms.QRR
