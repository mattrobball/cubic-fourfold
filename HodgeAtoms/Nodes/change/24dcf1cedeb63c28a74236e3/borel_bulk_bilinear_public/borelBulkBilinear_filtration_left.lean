module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.f3571694dd239b4fd8351573.borel_bulk_completion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.cone_bulk_super_parity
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




/-- The extended bilinear map preserves the bulk filtration in the left variable. -/
theorem borelBulkBilinear_filtration_left (n : ℕ)
    (x : BorelCohomologyRing Y₁ ℂ ⊗[ℂ] ConeBulkSuperPoly ℂ d)
    (y : BorelCohomologyRing Y₂ ℂ ⊗[ℂ] ConeBulkSuperPoly ℂ d)
    (hx : x ∈ borelBulkFiltration Y₁ d n) :
    borelBulkBilinear h d x y ∈ borelBulkFiltration Y₃ d n := by
  letI := coneBulkSuperFiltration_isTwoSided ℂ d n
  have h1 : borelBulkFiltration Y₁ d n ≤ (borelBulkFiltration Y₃ d n).comap
      ((borelBulkBilinear h d).flip y) := by
    refine Submodule.map₂_le.2 fun a _ p hp => ?_
    change borelBulkBilinear h d (a ⊗ₜ p) y ∈ borelBulkFiltration Y₃ d n
    induction y using TensorProduct.inductionOn with
    | add y y' hy hy' => rw [map_add]; exact Submodule.add_mem _ hy hy'
    | tmul b q =>
      rw [borelBulkBilinear_tmul]
      have hε := coneBulkSuperParityMap_preservesFiltration ℂ d n p hp
      refine Submodule.add_mem _ ?_ ?_
      · exact Submodule.apply_mem_map₂ (TensorProduct.mk ℂ _ _) Submodule.mem_top
          (Ideal.mul_mem_right _ _ (Submodule.smul_of_tower_mem _ _ (Ideal.add_mem _ hp hε)))
      · exact Submodule.apply_mem_map₂ (TensorProduct.mk ℂ _ _) Submodule.mem_top
          (Ideal.mul_mem_right _ _ (Submodule.smul_of_tower_mem _ _ (Submodule.sub_mem _ hp hε)))
  exact h1 hx




end Bilinear

end HodgeAtoms.EquivariantLoop
