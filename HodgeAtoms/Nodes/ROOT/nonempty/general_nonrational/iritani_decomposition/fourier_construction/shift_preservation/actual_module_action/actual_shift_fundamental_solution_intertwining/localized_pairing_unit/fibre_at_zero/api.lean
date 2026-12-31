module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.initial_hodge_invariance.mirror_maps_fixed.base_mirror_origin_fixed.borel_eval_helpers
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.initial_hodge_invariance.mirror_maps_fixed.base_mirror_origin_fixed.borel_eval_helpers

public noncomputable section

namespace HodgeAtoms

/-- The fibre inclusion of a space `F` with a `ℂˣ`-action into its `s`-th finite Borel
model, viewed as a function `F → E_s ×_T F`, equals the affine chart section over the
zero-th index applied to the zero tangent vector: both send `y` to the balanced-product
class of `((1, 0, …, 0), y)`. -/
theorem borelFibreInclusion_eq_affineSection_zero (F : Type) [TopologicalSpace F]
    [MulAction ℂˣ F] [ContinuousSMul ℂˣ F] (s : ℕ) :
    (borelFibreInclusion F s : F → ↥(borelApproximation F s)) =
      affineSection F s 0 ∘ (fun y : F => ((0 : Fin s → ℂ), y)) := by
  funext y
  rw [borelFibreInclusion_apply]
  show TauCeti.BalancedProduct.mk ℂˣ (E := Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ))
      ⟨Pi.single 0 1, _⟩ y =
    TauCeti.BalancedProduct.mk ℂˣ (E := Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ))
      ⟨(0 : Fin (s + 1)).insertNth 1 (0 : Fin s → ℂ), _⟩ y
  let v0 : Fin (s + 1) → ℂ := (0 : Fin (s + 1)).insertNth 1 (0 : Fin s → ℂ)
  have hv0 : v0 ≠ 0 := by
    intro h0
    have hz := congrFun h0 0
    simp [v0] at hz
  have hvec : (⟨v0, hv0⟩ : Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ)) =
      ⟨Pi.single 0 1, by change Pi.single 0 1 ≠ (0 : Fin (s + 1) → ℂ); simp⟩ := by
    apply Subtype.ext
    funext j
    refine Fin.cases ?_ ?_ j
    · simp [v0]
    · intro k
      simp [v0]
  rw [hvec]

end HodgeAtoms
