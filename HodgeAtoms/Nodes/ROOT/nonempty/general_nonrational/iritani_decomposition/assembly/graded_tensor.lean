module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_degree_piece_public.gradedTensorDegreePiece
public import Mathlib.Data.Complex.Basic
import HodgeAtoms.Nodes.change.«24dcf1cedeb63c28a74236e3».borel_bulk_bilinear
import HodgeAtoms.Nodes.change.«24dcf1cedeb63c28a74236e3».borel_bulk_bilinear_public.lof_tmul_mem_gradedTensorDegreePiece

public import Mathlib.Data.ZMod.Defs

public section

open scoped TensorProduct DirectSum

namespace HodgeAtoms

theorem gradedTensorDegreePiece_lTensor_mem
    {V : ℕ → Type} [∀ n, AddCommGroup (V n)] [∀ n, Module ℂ (V n)]
    {A : Type} [AddCommGroup A] [Module ℂ A]
    (grading : ℤ × ZMod 2 → Submodule ℂ A) (θ : A →ₗ[ℂ] A)
    (hg : ∀ w p x, x ∈ grading (w, p) → θ x ∈ grading (w, p)) :
    let piece := fun w : ℤ => ⨆ p : ZMod 2, grading (w, p)
    ∀ w x, x ∈ gradedTensorDegreePiece (V := V) piece w →
      θ.lTensor (⨁ n, V n) x ∈ gradedTensorDegreePiece (V := V) piece w := by
  intro piece w x hx
  have hpiece (d : ℤ) : piece d ≤ (piece d).comap θ := by
    refine iSup_le fun p y hy => ?_
    exact Submodule.mem_comap.mpr (Submodule.mem_iSup_of_mem p (hg d p y hy))
  let S := (gradedTensorDegreePiece (V := V) piece w).comap (θ.lTensor (⨁ n, V n))
  refine Submodule.mem_comap.mp (EquivariantLoop.gradedTensorDegreePiece_le piece w S ?_ hx)
  intro n v q hq
  exact Submodule.mem_comap.mpr
    (EquivariantLoop.lof_tmul_mem_gradedTensorDegreePiece piece n w v (θ q) (hpiece _ hq))

end HodgeAtoms
