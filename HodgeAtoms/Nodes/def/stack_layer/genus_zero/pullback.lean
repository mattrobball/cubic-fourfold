module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.genus_zero
public import TauCeti.AlgebraicGeometry.Cohomology.OpenImmersion

/-!
# Genus zero is stable under base change
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Limits
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules

namespace HodgeAtoms

namespace Stack

/-- Genus zero is stable under base change: in a pullback square of schemes
`X' = X ×_S T` (with `g' : X' ⟶ X`, `π' : X' ⟶ T`, `π : X ⟶ S`, `g : T ⟶ S`), if `π` has genus
zero then so does `π'`. -/
@[blueprint "def.stack_layer.genus_zero.pullback"]
theorem GenusZero.of_isPullback {X S X' T : Scheme.{u}} {π : X ⟶ S} {π' : X' ⟶ T}
    {g' : X' ⟶ X} {g : T ⟶ S} (h : IsPullback g' π' π g) (hπ : GenusZero π) :
    GenusZero π' := by
  -- `H¹(𝒪)` is invariant under isomorphisms of schemes.
  have key : ∀ {Y Y' : Scheme.{u}} (e : Y ≅ Y'),
      Subsingleton (Cohomology (SheafOfModules.unit Y'.ringCatSheaf) 1) →
        Subsingleton (Cohomology (SheafOfModules.unit Y.ringCatSheaf) 1) := by
    intro Y Y' e hY'
    have htop : e.hom.opensRange = ⊤ := Scheme.Hom.opensRange_of_isIso e.hom
    have h1 : Subsingleton (cohomologyOn (SheafOfModules.unit Y'.ringCatSheaf) 1
        e.hom.opensRange) := by
      rw [htop]
      let i := cohomologyOnTopIso (SheafOfModules.unit Y'.ringCatSheaf) 1
      exact i.addCommGroupIsoToAddEquiv.toEquiv.subsingleton_congr.mpr hY'
    let i2 := Scheme.Modules.cohomologyOnOpensRangeIso e.hom
      (SheafOfModules.unit Y'.ringCatSheaf) 1
    have h2 : Subsingleton (Cohomology
        (Scheme.Modules.restrict (SheafOfModules.unit Y'.ringCatSheaf) e.hom) 1) :=
      i2.addCommGroupIsoToAddEquiv.toEquiv.subsingleton_congr.mp h1
    let i3 := (cohomologyFunctor Y 1).mapIso (Scheme.Modules.restrictUnitIso e.hom)
    exact i3.addCommGroupIsoToAddEquiv.toEquiv.subsingleton_congr.mp h2
  intro K _ _ s
  have hP : IsPullback (pullback.fst π' s ≫ g') (pullback.snd π' s) π (s ≫ g) :=
    (IsPullback.of_hasPullback π' s).paste_horiz h
  exact key hP.isoPullback (hπ K (s ≫ g))

end Stack

end HodgeAtoms
