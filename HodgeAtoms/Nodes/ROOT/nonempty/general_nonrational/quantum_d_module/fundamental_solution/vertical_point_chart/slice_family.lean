module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.vertical_point_chart.section_family
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.vertical_point_chart.families_total
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.universal_curve_public.projectionOver
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.universal_curve_public.universalPrestableCurve_2

/-!
# Marked families over a slice
-/

public noncomputable section
open CategoryTheory Opposite AlgebraicGeometry Limits TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false

variable (S : Scheme.{0}) (n : ℕ)

set_option quotPrecheck false in
local notation "Fam" => (Over.forget S).op.toPseudofunctor.comp (markedCurveFamilies.{0} n)

/-- The base scheme of a marked family over the slice. -/
abbrev sliceFamiliesBase : (Fam).CoGrothendieck ⥤ Scheme.{0} :=
  coGrothendieckPrecomp (Over.forget S) (markedCurveFamilies.{0} n) ⋙
    Pseudofunctor.CoGrothendieck.forget (markedCurveFamilies.{0} n)

/-- The total space of a marked family over the slice. -/
abbrev sliceFamiliesTotal : (Fam).CoGrothendieck ⥤ Scheme.{0}ᵒᵖ ⥤ Type :=
  coGrothendieckPrecomp (Over.forget S) (markedCurveFamilies.{0} n) ⋙ familiesTotal n

/-- The structure map of the total space over the slice. -/
abbrev sliceFamiliesTotalBase :
    sliceFamiliesTotal S n ⟶ sliceFamiliesBase S n ⋙ yoneda :=
  Functor.whiskerLeft (coGrothendieckPrecomp (Over.forget S) (markedCurveFamilies.{0} n))
    (familiesTotalBase n)

/-- The universal prestable curve over the slice, over the large groupoids of families. -/
abbrev sliceUniversalProjection :
    ((universalPrestableCurve.{0} n).over S).comp catULift.{1} ⟶ Fam :=
  liftStrongTrans.{1} ((universalPrestableCurve.{0} n).projectionOver S) ≫
    markedCurveStackLiftToFamilies n S

end HodgeAtoms.Stack
