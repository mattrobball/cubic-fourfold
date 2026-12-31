module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_scheme_map_etale
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data_public.DifferentialStackModules
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data_public.ordinaryModule
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data_public.site
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open PresheafOfModulesOfCommRing

universe u

namespace HodgeAtoms.Stack


variable {X Y : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X Y}
  {hX : IsDeligneMumford X} {hY : IsDeligneMumford Y}





local notation "RelativeChart" => RelativeDifferentialChart (f := f) (hX := hX) (hY := hY)

set_option backward.isDefEq.respectTransparency false in
/-- The components of the sheaf isomorphism carry the global derivation to
`ordinaryChartDerivationValue` for `c.schemeMap : V → W` (source to target),
the étale `k : U → V` from `T`'s scheme `U`, the composite `k ≫ p`, and the
inverse étale comparison, on each scheme object of the chart. -/
def RelativeDifferentialChart.Intertwines (c : RelativeChart) {M : DifferentialStackModules X}
    (d : Derivation' M.val (inducedEtaleRingedToposMorphism f hY hX).structureMap.hom)
    (e : (relativeChartRestriction c.source.object).obj M ≅ c.ordinaryModule) : Prop :=
  ∀ (T : c.site) (a : globalFunctions T.object.V.obj),
    let U := (relativeChartSiteFunctor c.source.object).obj T
    (e.hom.val.app (op T))
        (d.d (X := op U)
          ((toSheafify _ (structurePresheaf X.toSchPseudofunctor)).app (op U) a)) =
      ordinaryChartDerivationValue c.source.chart c.schemeMap T
        (schemeChartToBase_etale c.source.chart T) a





end HodgeAtoms.Stack
