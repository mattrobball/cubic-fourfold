module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.stable_map_psi_power.cotangent_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.first_chern_chow_operation_iter_iso_congr

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

/-- The cotangent power does not depend on the presentation: any two
presentations of the tautological curve over `M_{0,n}(Y, β)` give isomorphic
marked cotangent lines, and isomorphic invertible sheaves give the same
iterated first Chern operation. -/
@[blueprint "stable_map_psi_power_independent"]
theorem stableMapPsiPower_independent
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (hM : IsDeligneMumford (stableMapDMRealization Y n β).X)
    (hY : IsDeligneMumford (stableMapDMRealization Y n β).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (stableMapDMRealization Y n β) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (stableMapDMRealization Y n β))
    (p q : StableMapMarkedCotangentPresentation Y n β hM) (i : Fin n)
    (e : ℕ) (m : ℤ) :
    firstChernChowOperationIter (stableMapDMRealization Y n β) hY
        (stableMapPsiPowerCotangentModule Y n β hM p i) e m =
      firstChernChowOperationIter (stableMapDMRealization Y n β) hY
        (stableMapPsiPowerCotangentModule Y n β hM q i) e m := by
  obtain ⟨iso⟩ := stableMapPsiPowerCotangentModule_iso Y n β hM p q i
  exact firstChernChowOperationIter_iso_congr _ hY _ _ iso e m

end HodgeAtoms.Stack
