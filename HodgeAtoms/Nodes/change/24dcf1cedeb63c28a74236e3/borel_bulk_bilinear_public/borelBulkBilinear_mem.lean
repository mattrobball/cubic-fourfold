module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.f3571694dd239b4fd8351573.borel_bulk_completion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.cone_bulk_super_parity
import HodgeAtoms.Nodes.change.«24dcf1cedeb63c28a74236e3».borel_bulk_bilinear
public import HodgeAtoms.Nodes.change.«24dcf1cedeb63c28a74236e3».borel_bulk_bilinear_public.borelBulkBilinear
import HodgeAtoms.Nodes.change.«24dcf1cedeb63c28a74236e3».borel_bulk_bilinear_public.lof_tmul_mem_gradedTensorDegreePiece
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

local notation "Hᵀ" => fun (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y]
  [ContinuousSMul ℂˣ Y] (k : ℕ) => (borelCohomology (ModuleCat.of ℂ ℂ) Y k : Type)




variable
  (h : BorelCohomologyRing Y₁ ℂ →ₗ[ℂ] BorelCohomologyRing Y₂ ℂ →ₗ[ℂ] BorelCohomologyRing Y₃ ℂ)
  (c : ℤ) (hh : BorelShiftsDegree h c) (d : {a : ℕ // 0 < a} → ℕ)



include hh in
/-- The extended bilinear map shifts the total degree as the original one does. -/
theorem borelBulkBilinear_mem (u v : ℤ)
    (x : BorelCohomologyRing Y₁ ℂ ⊗[ℂ] ConeBulkSuperPoly ℂ d)
    (y : BorelCohomologyRing Y₂ ℂ ⊗[ℂ] ConeBulkSuperPoly ℂ d)
    (hx : x ∈ borelBulkDegreePiece Y₁ d u) (hy : y ∈ borelBulkDegreePiece Y₂ d v) :
    borelBulkBilinear h d x y ∈ borelBulkDegreePiece Y₃ d (u + v + c) := by
  have key : ∀ (k l : ℕ) (a : borelCohomology (ModuleCat.of ℂ ℂ) Y₁ k)
      (b : borelCohomology (ModuleCat.of ℂ ℂ) Y₂ l) (p q : ConeBulkSuperPoly ℂ d),
      p ∈ (coneBulkSuperGrading ℂ d).piece (u - k) →
      q ∈ (coneBulkSuperGrading ℂ d).piece (v - l) →
      h (DirectSum.lof ℂ ℕ (Hᵀ Y₁) k a) (DirectSum.lof ℂ ℕ (Hᵀ Y₂) l b) ⊗ₜ[ℂ] (p * q) ∈
        borelBulkDegreePiece Y₃ d (u + v + c) := by
    intro k l a b p q hp hq
    rcases hh k l a b with h0 | ⟨n, hn, e, he⟩
    · rw [h0, TensorProduct.zero_tmul]
      exact Submodule.zero_mem _
    · rw [he]
      refine lof_tmul_mem_gradedTensorDegreePiece (V := Hᵀ Y₃) _ n _ e _ ?_
      rw [show u + v + c - (n : ℤ) = (u - k) + (v - l) by rw [hn]; ring]
      exact mul_mem_coneBulkSuperGrading_piece ℂ d (u - k) (v - l) hp hq
  have h1 : borelBulkDegreePiece Y₁ d u ≤
      (borelBulkDegreePiece Y₃ d (u + v + c)).comap ((borelBulkBilinear h d).flip y) := by
    refine gradedTensorDegreePiece_le _ _ _ fun k a p hp => ?_
    have h2 : borelBulkDegreePiece Y₂ d v ≤
        (borelBulkDegreePiece Y₃ d (u + v + c)).comap
          (borelBulkBilinear h d (DirectSum.lof ℂ ℕ (Hᵀ Y₁) k a ⊗ₜ p)) := by
      refine gradedTensorDegreePiece_le _ _ _ fun l b q hq => ?_
      have hε := coneBulkSuperParityMap_preservesGrading ℂ d _ p hp
      change borelBulkBilinear h d _ _ ∈ borelBulkDegreePiece Y₃ d (u + v + c)
      rw [borelBulkBilinear_tmul, borelDegreeSign_lof, map_smul]
      refine Submodule.add_mem _ (key k l a b _ q ?_ hq) ?_
      · exact Submodule.smul_mem _ _ (Submodule.add_mem _ hp hε)
      · rw [← TensorProduct.smul_tmul']
        exact Submodule.smul_mem _ _ (key k l a b _ q
          (Submodule.smul_mem _ _ (Submodule.sub_mem _ hp hε)) hq)
    exact h2 hy
  exact h1 hx





end Bilinear

end HodgeAtoms.EquivariantLoop
