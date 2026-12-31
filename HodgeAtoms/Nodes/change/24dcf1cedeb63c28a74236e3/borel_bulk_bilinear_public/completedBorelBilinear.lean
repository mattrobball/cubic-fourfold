module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.curve_energy_and_cone_filtrations.homogeneous_module_completion.api.functoriality_public.limitProj
public import HodgeAtoms.Nodes.change.«24dcf1cedeb63c28a74236e3».borel_bulk_bilinear_public.borelBulkBilinear_filtration_left
public import HodgeAtoms.Nodes.change.«24dcf1cedeb63c28a74236e3».borel_bulk_bilinear_public.borelBulkBilinear_filtration_right
public import HodgeAtoms.Nodes.change.«24dcf1cedeb63c28a74236e3».borel_bulk_bilinear_public.borelBulkBilinear_mem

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






/-- The continuous extension to the completed coefficients `H_T^*(-; ℂ)[[b]]` of a bilinear map of
Borel cohomology groups, with the Koszul rule. -/
@[blueprint "borel_bulk_bilinear"]
def completedBorelBilinear :
    borelBulkCompletion Y₁ d →ₗ[ℂ] borelBulkCompletion Y₂ d →ₗ[ℂ] borelBulkCompletion Y₃ d :=
  NativeFilteredGradedModuleCompletion.bilinearMap
    (borelBulkDegreePiece Y₁ d) (borelBulkFiltration Y₁ d) (borelBulkFiltration_antitone Y₁ d)
    (borelBulkDegreePiece Y₂ d) (borelBulkFiltration Y₂ d) (borelBulkFiltration_antitone Y₂ d)
    (borelBulkDegreePiece Y₃ d) (borelBulkFiltration Y₃ d) (borelBulkFiltration_antitone Y₃ d)
    (borelBulkBilinear h d) c (borelBulkBilinear_mem h c hh d)
    (borelBulkBilinear_filtration_left h d) (borelBulkBilinear_filtration_right h d)


end Bilinear

end HodgeAtoms.EquivariantLoop
