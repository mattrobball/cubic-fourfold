module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.rational_hodge_structure
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.rational_hodge_structure.circle_action_public.complexWeightAction.api
public import Mathlib.LinearAlgebra.BilinearForm.TensorProduct

public section

open scoped TensorProduct

namespace HodgeAtoms

/-- Circle invariance of a rational bilinear form after pulling it back along a
piece-preserving linear equivalence and extending scalars.
Shared by `trilinear_circle_invariance` and `cup_pairing_invariance`. -/
theorem baseChangeCircleInvarianceOfPieceMap
    {H H' : Type*} [AddCommGroup H] [Module ℚ H] [FiniteDimensional ℚ H]
    [AddCommGroup H'] [Module ℚ H'] [FiniteDimensional ℚ H']
    (e : H ≃ₗ[ℚ] H') (D : RationalHodgeStructure H) (D' : RationalHodgeStructure H')
    (B : LinearMap.BilinForm ℚ H) (B' : LinearMap.BilinForm ℚ H')
    (hB : ∀ x y, B x y = B' (e x) (e y))
    (hPieces : ∀ pq, (D.piece pq).map (LinearEquiv.baseChange ℚ ℂ H H' e).toLinearMap ≤
      D'.piece pq) (s : Circle)
    (hInvariant : ∀ x y, B'.baseChange ℂ (D'.complexWeightAction s x)
      (D'.complexWeightAction s y) = B'.baseChange ℂ x y)
    (x y : ℂ ⊗[ℚ] H) :
    B.baseChange ℂ (D.complexWeightAction s x) (D.complexWeightAction s y) =
      B.baseChange ℂ x y := by
  let E := LinearEquiv.baseChange ℚ ℂ H H' e
  have hPairing (v w : ℂ ⊗[ℚ] H) :
      B.baseChange ℂ v w = B'.baseChange ℂ (E v) (E w) := by
    induction v using TensorProduct.inductionOn with
    | add v₁ v₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]
    | tmul z v =>
      induction w using TensorProduct.inductionOn with
      | add w₁ w₂ h₁ h₂ => simp only [map_add, h₁, h₂]
      | tmul t w =>
        simp only [E, LinearEquiv.baseChange_tmul, LinearMap.BilinForm.baseChange_tmul, hB]
  have hAction (v : ℂ ⊗[ℚ] H) :
      E (D.complexWeightAction s v) = D'.complexWeightAction s (E v) := by
    have hv : v ∈ ⨆ pq, D.piece pq := by
      rw [D.isInternal.submodule_iSup_eq_top]
      exact Submodule.mem_top
    refine Submodule.iSup_induction D.piece
      (motive := fun w => E (D.complexWeightAction s w) = D'.complexWeightAction s (E w))
      hv (fun pq w hw => ?_) (by simp only [map_zero])
      (fun a b ha hb => by simp only [map_add, ha, hb])
    have hw' : E w ∈ D'.piece pq := hPieces pq ⟨w, hw, rfl⟩
    rw [D.complexWeightAction_apply_of_mem s hw, map_smul, D'.complexWeightAction_apply_of_mem s hw']
  calc
    B.baseChange ℂ (D.complexWeightAction s x) (D.complexWeightAction s y) =
        B'.baseChange ℂ (E (D.complexWeightAction s x)) (E (D.complexWeightAction s y)) :=
      hPairing _ _
    _ = B'.baseChange ℂ (E x) (E y) := by
      rw [hAction x, hAction y]
      exact hInvariant (E x) (E y)
    _ = B.baseChange ℂ x y := (hPairing x y).symm

end HodgeAtoms

end
