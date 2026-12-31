module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Category.ModuleCat.Tower.Basic
import HodgeAtoms.Nodes.«def».qrr_admissible_completion.degreewise_level_alg_hom
import HodgeAtoms.Nodes.«def».qrr_admissible_completion.loop_module
import HodgeAtoms.Nodes.«def».qrr_admissible_completion.loop_module_public.laurentTransition.api
public import HodgeAtoms.Nodes.«def».qrr_admissible_completion.loop_module_public.loopDegree
import HodgeAtoms.Nodes.«def».qrr_admissible_completion.loop_module_public.loopDegree.api

@[expose] public noncomputable section

open CategoryTheory Opposite
open scoped TensorProduct DirectSum

namespace HodgeAtoms.QRR

variable {Γ J : Type} [AddCommMonoid Γ] [LinearOrder J]
  (degΓ : Γ →+ ℤ) (ω : Γ → ℝ) (degx : J → ℤ) (pos : J → ℕ)
  (H : Type) [AddCommGroup H] [Module ℂ H]
  (V : ℕ → Type) [∀ n, AddCommGroup (V n)] [∀ n, Module ℂ (V n)]

















theorem loop_smul_mem (a : coefficientRing degΓ ω degx pos)
    (h : ∀ n, LoopStage ω degx pos (⨁ i, V i) n)
    (hh : h ∈ ⨆ w, loopDegree degΓ ω degx pos V w) :
    a • h ∈ ⨆ w, loopDegree degΓ ω degx pos V w := by
  induction a using degreewiseCompletion_induction with
  | h0 => rw [zero_smul]; exact Submodule.zero_mem _
  | hadd a b ha hb => rw [add_smul]; exact Submodule.add_mem _ ha hb
  | hof u x =>
    induction hh using Submodule.iSup_induction' with
    | mem v h hv =>
      rw [mem_loopDegree_iff] at hv
      refine Submodule.mem_iSup_of_mem (u + v)
        ((mem_loopDegree_iff degΓ ω degx pos V _ _).mpr ⟨fun n => ?_, fun n => ?_⟩)
      · exact (loopTransition_smul degΓ ω degx pos (⨁ i, V i) n _ _).trans
          (congrArg _ (hv.1 n))
      · exact loopStageDegree_smul degΓ ω degx pos V n u v x _ (hv.2 n)
    | zero => rw [smul_zero]; exact Submodule.zero_mem _
    | add a b _ _ ha hb => rw [smul_add]; exact Submodule.add_mem _ ha hb






end HodgeAtoms.QRR
