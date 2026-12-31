module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data_public.RelativeDifferentialChart
import Mathlib.Algebra.Category.ModuleCat.Presheaf.OfCommRing

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open PresheafOfModulesOfCommRing

universe u

namespace HodgeAtoms.Stack


variable {X Y : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X Y}
  {hX : IsDeligneMumford X} {hY : IsDeligneMumford Y}


abbrev RelativeDifferentialChart.site
    (c : RelativeDifferentialChart (f := f) (hX := hX) (hY := hY)) :=
  InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace c.source.object.V).toSchPseudofunctor)
    (fun T : SchemeChartEtaleObjectData (ofAlgSpace c.source.object.V).toSchPseudofunctor =>
      T.object)









end HodgeAtoms.Stack
