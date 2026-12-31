module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.f3571694dd239b4fd8351573.borel_bulk_completion
import HodgeAtoms.Nodes.change.«24dcf1cedeb63c28a74236e3».borel_bulk_bilinear
public import HodgeAtoms.Nodes.change.«24dcf1cedeb63c28a74236e3».borel_bulk_bilinear_public.borelBulkBilinear
public import Mathlib.CategoryTheory.Action.Basic
import Mathlib.Topology.Compactness.Paracompact
import TauCeti.Topology.Algebra.ProperAction.Basic

@[expose] public noncomputable section

open scoped TensorProduct DirectSum

namespace HodgeAtoms.EquivariantLoop

open BlowupCoefficientRings NativeFilteredGradedModuleCompletion

section Tensor

variable {V : ℕ → Type} [∀ n, AddCommGroup (V n)] [∀ n, Module ℂ (V n)]
  {A : Type} [AddCommGroup A] [Module ℂ A] (p : ℤ → Submodule ℂ A)



variable {V₁ V₂ V₃ : ℕ → Type} [∀ n, AddCommGroup (V₁ n)] [∀ n, Module ℂ (V₁ n)]
  [∀ n, AddCommGroup (V₂ n)] [∀ n, Module ℂ (V₂ n)]
  [∀ n, AddCommGroup (V₃ n)] [∀ n, Module ℂ (V₃ n)]


end Tensor

section Bilinear

variable {Y₁ Y₂ Y₃ : Type} [TopologicalSpace Y₁] [MulAction ℂˣ Y₁] [ContinuousSMul ℂˣ Y₁]
  [TopologicalSpace Y₂] [MulAction ℂˣ Y₂] [ContinuousSMul ℂˣ Y₂]
  [TopologicalSpace Y₃] [MulAction ℂˣ Y₃] [ContinuousSMul ℂˣ Y₃]





variable
  (h : BorelCohomologyRing Y₁ ℂ →ₗ[ℂ] BorelCohomologyRing Y₂ ℂ →ₗ[ℂ] BorelCohomologyRing Y₃ ℂ)
  (c : ℤ) (hh : BorelShiftsDegree h c) (d : {a : ℕ // 0 < a} → ℕ)





/-- The extended bilinear map preserves the bulk filtration in the right variable. -/
theorem borelBulkBilinear_filtration_right (n : ℕ)
    (x : BorelCohomologyRing Y₁ ℂ ⊗[ℂ] ConeBulkSuperPoly ℂ d)
    (y : BorelCohomologyRing Y₂ ℂ ⊗[ℂ] ConeBulkSuperPoly ℂ d)
    (hy : y ∈ borelBulkFiltration Y₂ d n) :
    borelBulkBilinear h d x y ∈ borelBulkFiltration Y₃ d n := by
  have h1 : borelBulkFiltration Y₂ d n ≤ (borelBulkFiltration Y₃ d n).comap
      (borelBulkBilinear h d x) := by
    refine Submodule.map₂_le.2 fun b _ q hq => ?_
    change borelBulkBilinear h d x (b ⊗ₜ q) ∈ borelBulkFiltration Y₃ d n
    induction x using TensorProduct.inductionOn with
    | add x x' hx hx' =>
      rw [map_add, LinearMap.add_apply]; exact Submodule.add_mem _ hx hx'
    | tmul a p =>
      rw [borelBulkBilinear_tmul]
      refine Submodule.add_mem _ ?_ ?_ <;>
      exact Submodule.apply_mem_map₂ (TensorProduct.mk ℂ _ _) Submodule.mem_top
        (Ideal.mul_mem_left _ _ hq)
  exact h1 hy



end Bilinear

end HodgeAtoms.EquivariantLoop
