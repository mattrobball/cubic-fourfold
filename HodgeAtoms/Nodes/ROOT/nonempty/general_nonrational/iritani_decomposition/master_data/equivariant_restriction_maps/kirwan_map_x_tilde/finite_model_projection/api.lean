module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.finite_model_projection
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.finite_model_projection

public noncomputable section

open CategoryTheory MonoidalCategory Bundle
open scoped Manifold ContDiff

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false

/-- On a class `[v, y]`, the finite model projection returns `y`. -/
theorem finiteModelProjection_mk (F : Type u) [TopologicalSpace F] [MulAction ℂˣ F]
    [ContinuousSMul ℂˣ F] (htriv : ∀ (t : ℂˣ) (y : F), t • y = y) (n : ℕ)
    (e : Units.nonZeroSubMul ℂ (Fin (n + 1) → ℂ)) (y : F) :
    finiteModelProjection F htriv n (TauCeti.BalancedProduct.mk ℂˣ e y) = y := by
  change TauCeti.MulAction.orbitRelQuotientLift Prod.snd _
    (TauCeti.BalancedProduct.mk ℂˣ e y) = y
  rw [TauCeti.MulAction.orbitRelQuotientLift_mk]

end HodgeAtoms
