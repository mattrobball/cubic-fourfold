module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.initial_hodge_invariance.mirror_maps_fixed.base_mirror_origin_fixed.borel_eval_helpers
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.initial_hodge_invariance.mirror_maps_fixed.base_mirror_origin_fixed.borel_eval_helpers

public noncomputable section

namespace HodgeAtoms

/-- The finite Borel approximation map induced by an equivariant continuous map `F → G`
commutes with the affine chart sections: it sends `[i.insertNth 1 w, x]` to
`[i.insertNth 1 w, f x]`. -/
theorem affineSection_map_equivariant {F G : Type} [TopologicalSpace F] [MulAction ℂˣ F]
    [ContinuousSMul ℂˣ F] [TopologicalSpace G] [MulAction ℂˣ G] [ContinuousSMul ℂˣ G]
    (f : C(F, G)) (hf : ∀ (t : ℂˣ) (y : F), f (t • y) = t • f y)
    (s : ℕ) (i : Fin (s + 1)) (w : Fin s → ℂ) (x : F) :
    borelApproximationMap f hf s (affineSection F s i (w, x)) =
      affineSection G s i (w, f x) := by
  unfold affineSection
  exact borelApproximationMap_mk f hf s _ x

end HodgeAtoms
