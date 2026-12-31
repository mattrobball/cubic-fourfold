module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».scheme_quasicoherent
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data_public.schemeMap
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.etale_module_realization

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open PresheafOfModulesOfCommRing

universe u

namespace HodgeAtoms.Stack


variable {X Y : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X Y}
  {hX : IsDeligneMumford X} {hY : IsDeligneMumford Y}




abbrev RelativeDifferentialChart.ordinaryModule
    (c : RelativeDifferentialChart (f := f) (hX := hX) (hY := hY)) :=
  etaleModuleRealization c.source.object.V c.source.U c.source.chart.hom
    (schemeDifferentialPair c.schemeMap).1
    (HodgeAtoms.schemeDifferentialPair_isQuasicoherent c.schemeMap)







end HodgeAtoms.Stack
