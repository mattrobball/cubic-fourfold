module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.curve_energy_and_cone_filtrations.homogeneous_module_completion.api.functoriality_public.limitProj
import HodgeAtoms.Nodes.change.«24dcf1cedeb63c28a74236e3».borel_bulk_bilinear_public.lof_tmul_mem_gradedTensorDegreePiece
public import HodgeAtoms.Nodes.change.f3571694dd239b4fd8351573.borel_bulk_completion
public import Mathlib.CategoryTheory.Action.Basic
public import Mathlib.Topology.Compactness.Paracompact
public import TauCeti.Topology.Algebra.ProperAction.Basic

public noncomputable section

open scoped TensorProduct DirectSum

namespace HodgeAtoms.EquivariantLoop

open NativeFilteredGradedModuleCompletion

variable (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
  (d : {a : ℕ // 0 < a} → ℕ)
  {M : Type} [AddCommMonoid M] (degM : M →+ ℤ) (energy : M →+ ℝ)
  {ι : Type} (degι : ι → ℤ)

/-- The inclusion `H_T^*(Y; ℂ) → H_T^*(Y; ℂ)[[b]]`, `α ↦ α ⊗ 1`. -/
@[blueprint "borel_bulk_constant"]
def borelBulkConstant : BorelCohomologyRing Y ℂ →ₗ[ℂ] borelBulkCompletion Y d :=
  DirectSum.toModule ℂ ℕ _ fun k =>
    (of (borelBulkDegreePiece Y d) (borelBulkFiltration Y d) (borelBulkFiltration_antitone Y d)
        (k : ℤ)) ∘ₗ
      LinearMap.codRestrict (borelBulkDegreePiece Y d k)
        (((TensorProduct.mk ℂ (BorelCohomologyRing Y ℂ) (ConeBulkSuperPoly ℂ d)).flip 1) ∘ₗ
          DirectSum.lof ℂ ℕ (fun k : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) Y k : Type)) k)
        (fun a => by
          refine lof_tmul_mem_gradedTensorDegreePiece
            (V := fun k : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) Y k : Type)) _ k _ a _ ?_
          rw [sub_self]
          exact one_mem_coneBulkSuperGrading_zero ℂ d)




end HodgeAtoms.EquivariantLoop
