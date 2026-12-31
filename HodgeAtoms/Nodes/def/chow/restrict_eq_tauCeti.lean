module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.open_restriction
public import TauCeti.AlgebraicGeometry.Chow.Localization

/-!
# `HodgeAtoms`' open restriction of Chow groups is Tau Ceti's restriction

The project built its Chow groups on Tau Ceti's carrier and defined its own open restriction
`HodgeAtoms.Chow.ChowGroup.restrict` (`def.chow.open_restriction`), induced on classes by
`cyclesRestrict` along an open immersion, via `ChowGroup.lift`. Tau Ceti also provides its own
`TauCeti.AlgebraicGeometry.Chow.ChowGroup.restrict`, defined in the same way on the same carrier.
Both maps send `cycleClass γ` to `cycleClass (cyclesRestrict k j γ)`; as `cycleClass` is
surjective, they coincide.

Adapted from the proof already carried by `def.first_chern_cap_operator.restrict`.
-/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Chow

universe u

namespace HodgeAtoms.Chow.ChowGroup

/-- For a field `k`, schemes `X` and `U` locally of finite type over `k`, and an open immersion
`j : U ⟶ X` over `k`, the project's `ChowGroup.restrict` (`def.chow.open_restriction`) equals
Tau Ceti's `Chow.ChowGroup.restrict`: both are the map induced on classes by restricting
n-cycles to `U`. -/
theorem restrict_eq_tauCeti_restrict (k : Type u) [Field k] {X U : Scheme.{u}}
    [X.Over (Spec (CommRingCat.of k))] [U.Over (Spec (CommRingCat.of k))]
    [LocallyOfFiniteType (X ↘ Spec (CommRingCat.of k))]
    [LocallyOfFiniteType (U ↘ Spec (CommRingCat.of k))]
    [IsLocallyNoetherian X] [IsLocallyNoetherian U]
    (j : U ⟶ X) [IsOpenImmersion j] [j.IsOver (Spec (CommRingCat.of k))] {n : ℤ} :
    HodgeAtoms.Chow.ChowGroup.restrict k j (n := n) =
      TauCeti.AlgebraicGeometry.Chow.ChowGroup.restrict k j (n := n) := by
  classical
  apply AddMonoidHom.ext
  intro y
  obtain ⟨γ, rfl⟩ := cycleClass_surjective y
  rw [show HodgeAtoms.Chow.ChowGroup.restrict k j (n := n) (cycleClass γ) =
        cycleClass (cyclesRestrict k j γ) from ChowGroup.lift_cycleClass _ _ γ,
    TauCeti.AlgebraicGeometry.Chow.ChowGroup.restrict_cycleClass]

end HodgeAtoms.Chow.ChowGroup

end

end
