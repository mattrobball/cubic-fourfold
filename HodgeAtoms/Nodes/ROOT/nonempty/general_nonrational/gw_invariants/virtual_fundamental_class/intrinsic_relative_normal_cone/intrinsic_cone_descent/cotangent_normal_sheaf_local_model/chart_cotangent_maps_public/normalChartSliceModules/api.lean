module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_cotangent_maps_public.normalChartSliceModules
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_cotangent_maps_public.normalChartSliceModules

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The normal chart module transport is pushforward along the slice chart,
with scalars changed by the inverse chart structure-sheaf isomorphism. -/
@[blueprint "normalChartSliceModules_eq_pushforward"]
theorem normalChartSliceModules_eq_pushforward
    {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    (Z : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) :
    let K := etaleTopology (ofAlgSpace Z.V).toSchPseudofunctor
    let J := (etaleTopology X.toSchPseudofunctor).over Z
    let F := sliceChartFunctor hX Z
    let R := (structureSheafCommRing X.toSchPseudofunctor).over Z
    let S := structureSheafCommRing (ofAlgSpace Z.V).toSchPseudofunctor
    letI := sliceChartDense hX Z
    let t : ringCatSheaf S ⟶
        (F.sheafPushforwardContinuous RingCat.{u + 1} K J).obj (ringCatSheaf R) :=
      (sheafCompose K (forget₂ CommRingCat RingCat.{u + 1})).map
        (normalChartSliceStructureIso hX Z).inv
    normalChartSliceModules hX Z = SheafOfModules.pushforward.{u + 1} t := by
  rfl

end HodgeAtoms.Stack
