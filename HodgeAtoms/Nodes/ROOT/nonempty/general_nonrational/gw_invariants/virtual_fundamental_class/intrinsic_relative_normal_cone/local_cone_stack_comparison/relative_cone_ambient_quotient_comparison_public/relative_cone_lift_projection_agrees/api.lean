module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_ambient_quotient_comparison_public.coneSchemeMapComp
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_ambient_quotient_comparison_public.coneSchemeMapComp

public noncomputable section

open CategoryTheory AlgebraicGeometry Bicategory
open TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- Unfolding equation for `RelativeConeLiftProjectionAgrees`. -/
@[blueprint "HodgeAtoms.Stack.relativeConeLiftProjectionAgrees_iff"]
theorem relativeConeLiftProjectionAgrees_iff
    {X S : StackInGroupoids.{0}} {p : StackInGroupoids.Hom X S}
    {T : Scheme.{0}} {t : StackInGroupoids.Hom (schemeStack T) X}
    (refined original : RelativeConeChartLift (p := p) t)
    (change : NormalSheafChartChange p coneSchemeMapComp refined.chart original.chart)
    (triangle : refined.map ≫ change.ambient.chartMap = original.map) :
    RelativeConeLiftProjectionAgrees refined original change triangle ↔
      let m {V W : Scheme.{0}} (k : V ⟶ W) :
          (schemeStack V).toSchPseudofunctor ⟶ (schemeStack W).toSchPseudofunctor :=
        HodgeAtoms.schemeStackMap k
      let f := m refined.map
      let g := m change.ambient.chartMap
      let u := original.chart.toSource
      Bicategory.whiskerRightIso (coneSchemeMapComp refined.map change.ambient.chartMap) u ≪≫
          Bicategory.associator f g u ≪≫
          Bicategory.whiskerLeftIso f change.sourceCell.symm ≪≫ refined.overSource =
        Bicategory.whiskerRightIso (eqToIso (congrArg m triangle)) u ≪≫
          original.overSource := by
  rfl

end HodgeAtoms.Stack
