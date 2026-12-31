module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.«24dcf1cedeb63c28a74236e3».borel_bulk_bilinear_public.completedBorelBilinear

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







/-- The completed bilinear map shifts degrees as the original one does. -/
theorem completedBorelBilinear_mem (u v : ℤ) (x : borelBulkCompletion Y₁ d)
    (y : borelBulkCompletion Y₂ d)
    (hx : x ∈ NativeFilteredGradedModuleCompletion.piece (borelBulkDegreePiece Y₁ d)
      (borelBulkFiltration Y₁ d) (borelBulkFiltration_antitone Y₁ d) u)
    (hy : y ∈ NativeFilteredGradedModuleCompletion.piece (borelBulkDegreePiece Y₂ d)
      (borelBulkFiltration Y₂ d) (borelBulkFiltration_antitone Y₂ d) v) :
    completedBorelBilinear h c hh d x y ∈
      NativeFilteredGradedModuleCompletion.piece (borelBulkDegreePiece Y₃ d)
        (borelBulkFiltration Y₃ d) (borelBulkFiltration_antitone Y₃ d) (u + v + c) :=
  NativeFilteredGradedModuleCompletion.bilinearMap_mem_piece
    (borelBulkDegreePiece Y₁ d) (borelBulkFiltration Y₁ d) (borelBulkFiltration_antitone Y₁ d)
    (borelBulkDegreePiece Y₂ d) (borelBulkFiltration Y₂ d) (borelBulkFiltration_antitone Y₂ d)
    (borelBulkDegreePiece Y₃ d) (borelBulkFiltration Y₃ d) (borelBulkFiltration_antitone Y₃ d)
    (borelBulkBilinear h d) c (borelBulkBilinear_mem h c hh d)
    (borelBulkBilinear_filtration_left h d) (borelBulkBilinear_filtration_right h d)
    u v x y hx hy

end Bilinear

end HodgeAtoms.EquivariantLoop
