module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Category.ModuleCat.Tower.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_degree_piece_public.gradedTensorDegreePiece
public import HodgeAtoms.Nodes.«def».qrr_admissible_completion.loop_module_public.LoopStage
public import HodgeAtoms.Nodes.«def».qrr_admissible_completion.loop_module_public.laurentDegree

@[expose] public noncomputable section

open CategoryTheory Opposite
open scoped TensorProduct DirectSum

namespace HodgeAtoms.QRR

variable {Γ J : Type} [AddCommMonoid Γ] [LinearOrder J]
  (degΓ : Γ →+ ℤ) (ω : Γ → ℝ) (degx : J → ℤ) (pos : J → ℕ)
  (H : Type) [AddCommGroup H] [Module ℂ H]
  (V : ℕ → Type) [∀ n, AddCommGroup (V n)] [∀ n, Module ℂ (V n)]






/-- The degree-`w` part of the stage of the loop module for `H = ⨁ i, V i`: the total degree on
`H ⊗_ℂ (P / I_(n+1))((z))`, where `z` has degree `2`. -/
def loopStageDegree (n : ℕ) (w : ℤ) : Submodule ℂ (LoopStage ω degx pos (⨁ i, V i) n) :=
  (gradedTensorDegreePiece (V := V) (laurentDegree degΓ ω degx pos n) w).comap
    (TensorProduct.comm ℂ (LaurentSeries (Stage ω degx pos n)) (⨁ i, V i)).toLinearMap

















end HodgeAtoms.QRR
