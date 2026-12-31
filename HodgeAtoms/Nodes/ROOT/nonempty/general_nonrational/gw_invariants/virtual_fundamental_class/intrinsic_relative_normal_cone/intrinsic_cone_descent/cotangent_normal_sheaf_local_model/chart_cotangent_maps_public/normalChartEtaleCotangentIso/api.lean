module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_cotangent_maps_public.normalChartEtaleCotangentIso
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_cotangent_maps_public.normalChartEtaleCotangentIso

/-!
# The cotangent isomorphism of the étale chart map, spelled out
-/

public section

open AlgebraicGeometry CategoryTheory Limits Opposite Bicategory TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The cotangent isomorphism of the étale chart map is the descended cotangent map of the square
over the identity of the target. -/
theorem normalChartEtaleCotangentIso_hom
    {X S : StackInGroupoids.{u}} {p : StackInGroupoids.Hom X S}
    (hX : IsDeligneMumford X) (hS : IsAlgebraicStack S)
    (chart : RelativeConeEmbeddingChart p) (hU : IsDeligneMumford (schemeStack chart.U))
    (A : RelativeDmCotangentPresentation p)
    (U : RelativeDmCotangentPresentation (chart.toSource.vcomp p))
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X))))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor (schemeStack chart.U)))))] :
    (normalChartEtaleCotangentIso hX hS chart hU A U).hom =
      (RelativeDmCotangentDescent hX hU hS hS p (chart.toSource.vcomp p) chart.toSource
        (𝟙 S.toSchPseudofunctor)
        (Bicategory.rightUnitor (a := (schemeStack chart.U).toSchPseudofunctor)
          (b := S.toSchPseudofunctor) (chart.toSource.vcomp p)).symm A U).val := by
  rfl

end HodgeAtoms.Stack
