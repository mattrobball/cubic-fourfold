module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.initial_hodge_invariance.mirror_maps_fixed.base_mirror_origin_fixed.borel_eval_helpers
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.initial_hodge_invariance.mirror_maps_fixed.base_mirror_origin_fixed.borel_eval_helpers

public noncomputable section

namespace HodgeAtoms

/-- Pointwise unfolding of the affine chart section of a finite Borel model: `affineSection Y s i p`
is the balanced-product class of the vector obtained by inserting `1` at `i` into `p.1`, paired
with `p.2`. -/
theorem affineSection_apply (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y]
    [ContinuousSMul ℂˣ Y] (s : ℕ) (i : Fin (s + 1)) (p : (Fin s → ℂ) × Y) :
    affineSection Y s i p =
      let v : Fin (s + 1) → ℂ := i.insertNth 1 p.1
      TauCeti.BalancedProduct.mk ℂˣ (E := {v : Fin (s + 1) → ℂ // v ≠ 0})
        ⟨v, by
          intro h
          have hz := congrFun h i
          simp [v] at hz⟩ p.2 := by
  unfold affineSection
  rfl

end HodgeAtoms
