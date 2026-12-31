module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.stable_map_psi_power
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.stable_map_psi_power

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

/-- The stable-map psi power is the iterated first Chern operation of the marked
cotangent module of the chosen presentation. -/
theorem stableMapPsiPower_eq (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (hM : IsDeligneMumford (stableMapDMRealization Y n β).X)
    (i : Fin n) (e : ℕ) (m : ℤ) :
    stableMapPsiPower Y n β i e m =
      firstChernChowOperationIter (stableMapDMRealization Y n β)
        ⟨hM, (stableMapDMRealization_properties Y n β).2.2.2.2.1,
          (stableMapDMRealization_properties Y n β).2.2.1⟩
        (stableMapPsiPowerCotangentModule Y n β hM
          (chosenStableMapMarkedCotangentPresentation Y n β hM) i) e m := by
  rw [stableMapPsiPower]

end HodgeAtoms.Stack
