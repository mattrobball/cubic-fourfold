module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».etale_chart_slice
import all HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».etale_chart_slice

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- On a scheme object of a chart site, scalars in the chart-realization structure ring act on a
restricted stack module through the sheafification map to the structure sheaf at its image. -/
theorem relativeChartRestriction_smul {X : StackInGroupoids.{u}}
    (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (M : SheafOfModules.{u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))
    (T : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace V.V).toSchPseudofunctor)
      (fun T : SchemeChartEtaleObjectData (ofAlgSpace V.V).toSchPseudofunctor => T.object))
    (a : ((chartRealizationStructureRingPresheaf (ofAlgSpace V.V).toSchPseudofunctor) ⋙
      forget₂ CommRingCat RingCat).obj (op T))
    (m : ↑(M.val.obj (op ((relativeChartSiteFunctor V).obj T)))) :
    a • (show ((relativeChartRestriction V).obj M).val.obj (op T) from m) =
      (show (TauCeti.SheafOfModules.ringCatSheaf
        (structureSheafCommRing X.toSchPseudofunctor)).obj.obj
          (op ((relativeChartSiteFunctor V).obj T)) from
        (((forget₂ CommRingCat RingCat).map
          ((toSheafify (etaleTopology X.toSchPseudofunctor)
            (structurePresheaf X.toSchPseudofunctor)).app
              (op ((relativeChartSiteFunctor V).obj T)))).hom a)) • m := by
  rfl

end HodgeAtoms.Stack
