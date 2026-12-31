module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_cotangent_maps_public.normalChartImmersionCotangentMap
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_cotangent_maps_public.normalChartImmersionCotangentMap

/-!
# The cotangent map of the immersion of a chart, spelled out
-/

public section

open AlgebraicGeometry CategoryTheory Limits Opposite Bicategory TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

variable {X S : StackInGroupoids.{u}} {p : StackInGroupoids.Hom X S}
  (hS : IsAlgebraicStack S) (chart : RelativeConeEmbeddingChart p)
  (hU : IsDeligneMumford (schemeStack chart.U)) (hP : IsDeligneMumford (schemeStack chart.P))
  [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor (schemeStack chart.U)))))]
  (U : RelativeDmCotangentPresentation (chart.toSource.vcomp p))
  (I : RelativeDmCotangentPresentation (schemeStackMap chart.i))

set_option backward.isDefEq.respectTransparency false in
/-- The cotangent map of the immersion of a chart is the inverse identity pullback followed by the
descended cotangent map of the square over the change of base from the target to the ambient
scheme. -/
theorem normalChartImmersionCotangentMap_eq :
    normalChartImmersionCotangentMap hS chart hU hP U I =
      (dmDerivedPullbackIdentityIso (schemeStack chart.U) hU).inv.app (U.cotangentObject hU hS) ≫
        (RelativeDmCotangentDescent hU hU hS hP.isAlgebraicStack (chart.toSource.vcomp p)
          (schemeStackMap chart.i) (𝟙 _) chart.toTarget
          ((Bicategory.leftUnitor (a := (schemeStack chart.U).toSchPseudofunctor)
            (b := S.toSchPseudofunctor) (chart.toSource.vcomp p)) ≪≫ chart.overTarget.symm)
          U I).val := by
  rfl

end HodgeAtoms.Stack
