module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.change.«24dcf1cedeb63c28a74236e3».borel_bulk_bilinear
public import HodgeAtoms.Nodes.change.«24dcf1cedeb63c28a74236e3».borel_bulk_bilinear_public.BilinearShiftsDegree
import HodgeAtoms.Nodes.change.«24dcf1cedeb63c28a74236e3».borel_bulk_bilinear_public.lof_tmul_mem_gradedTensorDegreePiece
public import HodgeAtoms.Nodes.change.f3571694dd239b4fd8351573.coefficient_filtration
public import HodgeAtoms.Nodes.change.fb337426221b6cb685b96360.bulk_coefficient_public.pairingAgainst

@[expose] public noncomputable section

open scoped TensorProduct DirectSum

namespace HodgeAtoms.FormalLoop

open EquivariantLoop



variable (V : ℕ → Type) [∀ j, AddCommGroup (V j)] [∀ j, Module ℂ (V j)]
  (d : {a : ℕ // 0 < a} → ℕ)





variable {V} {U : ℕ → Type} [∀ j, AddCommGroup (U j)] [∀ j, Module ℂ (U j)]


/-- Pairing of degree `c` against a class of degree `j` shifts degrees by `j + c`. -/
theorem pairingAgainst_mem (B : (⨁ j, V j) →ₗ[ℂ] (⨁ j, V j) →ₗ[ℂ] (⨁ j, U j)) (c : ℤ)
    (hB : BilinearShiftsDegree B c) (j : ℕ) (e : V j) (w : ℤ)
    (x : (⨁ j, V j) ⊗[ℂ] ConeBulkSuperPoly ℂ d) (hx : x ∈ coefficientDegreePiece V d w) :
    pairingAgainst d B (DirectSum.lof ℂ ℕ V j e) x ∈
      coefficientDegreePiece U d (w + (j + c)) := by
  have hle : coefficientDegreePiece V d w ≤
      (coefficientDegreePiece U d (w + (j + c))).comap
        (pairingAgainst d B (DirectSum.lof ℂ ℕ V j e)) := by
    refine gradedTensorDegreePiece_le _ _ _ fun v y s hs => ?_
    change (B (DirectSum.lof ℂ ℕ V j e) (DirectSum.lof ℂ ℕ V v y)) ⊗ₜ[ℂ] s ∈
      coefficientDegreePiece U d (w + (j + c))
    rcases hB j v e y with h0 | ⟨n, hn, u, hu⟩
    · rw [h0, TensorProduct.zero_tmul]
      exact Submodule.zero_mem _
    · rw [hu]
      refine lof_tmul_mem_gradedTensorDegreePiece _ n _ u s ?_
      rw [show w + ((j : ℤ) + c) - n = w - v by rw [hn]; ring]
      exact hs
  exact hle hx


end HodgeAtoms.FormalLoop
