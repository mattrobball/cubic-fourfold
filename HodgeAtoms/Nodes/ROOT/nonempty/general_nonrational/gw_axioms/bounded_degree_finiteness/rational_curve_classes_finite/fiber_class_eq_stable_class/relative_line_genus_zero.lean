module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.stack_layer.genus_zero
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.bounded_degree_finiteness.rational_curve_classes_finite.fiber_class_eq_stable_class.relative_line_genus_zero.relative_line_fiber_iso
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveLine.Basic

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry
  TauCeti.AlgebraicGeometry.Scheme.Modules

namespace HodgeAtoms

/-- The relative projective line over any base has genus zero: every geometric fibre is
`P^1`, whose structure-sheaf `H^1` vanishes. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_axioms.bounded_degree_finiteness.rational_curve_classes_finite.fiber_class_eq_stable_class.relative_line_genus_zero"]
theorem relativeLineGenusZero (T : Scheme.{0}) :
    Stack.GenusZero (ProjectiveSpace.toBase (Fin 2) T) := by
  have key : ∀ {Y Y' : Scheme.{0}} (e : Y ≅ Y'),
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
  rcases HodgeAtoms.relativeLineFiberIso T K s with ⟨e⟩
  exact key e ((Scheme.Modules.cohomologyBaseLinearEquivOfIso K
    (InvertibleSheaf.trivialObjIsoUnit (TauCeti.AlgebraicGeometry.projectiveLine K)) 1).toEquiv.subsingleton_congr.mp
      (TauCeti.AlgebraicGeometry.projectiveLine.subsingleton_cohomology_one_trivial K))

end HodgeAtoms
