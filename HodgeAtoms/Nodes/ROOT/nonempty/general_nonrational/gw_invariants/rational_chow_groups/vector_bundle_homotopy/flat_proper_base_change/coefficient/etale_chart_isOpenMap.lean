module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_points_topology
public import HodgeAtoms.Nodes.def.stack_layer.representable_with
public import HodgeAtoms.Nodes.def.stack_layer.holds_via_some_etale_presentation
import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.point_height_substack.etale_atlas_points_open
import Mathlib.AlgebraicGeometry.Morphisms.Etale

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Order
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- A representable étale chart induces an open map on stack points.
The same presentations exhibit it as representable with flat, locally
finitely presented projections. -/
@[blueprint "etale_chart_isOpenMap"]
theorem etaleChart_isOpenMap {𝒱 : StackInGroupoids.{u}} {U : Scheme.{u}}
    (a : StackInGroupoids.Hom (schemeStack U) 𝒱)
    (ha : IsRepresentableWith (HoldsViaSome @Etale) a) :
    IsOpenMap (StackPoints.ofScheme a) := by
  apply etaleAtlas_isOpenMap
  obtain ⟨hF, hG, hrep⟩ := ha
  refine ⟨hF, hG, fun T t => ?_⟩
  obtain ⟨R, hR⟩ := hrep T t
  refine ⟨R, ?_⟩
  obtain ⟨π, hπ⟩ := (holdsViaSome_iff_exists R.toBase).mp hR
  exact ⟨π, by haveI := hπ; exact ⟨inferInstance, inferInstance⟩⟩

end HodgeAtoms.Stack
