module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.stack_layer.representable_with
public import HodgeAtoms.Nodes.def.stack_layer.holds_via_some_etale_presentation
public import HodgeAtoms.Nodes.def.chow.stack_points_topology
import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.point_height_substack.stack_points_preimage_image_of_presentation
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom


@[expose] public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- A morphism from a scheme to a stack in groupoids, representable by algebraic spaces with flat
and locally finitely presented projections on étale presentations of its scheme pullbacks, induces
an open map on points. -/
@[blueprint "dm_etale_atlas_points_open"]
theorem etaleAtlas_isOpenMap {X : StackInGroupoids.{u}}
    {U : Scheme.{u}} (t : StackInGroupoids.Hom (schemeStack U) X)
    (_ht : IsRepresentableWith
      (HoldsViaSome (fun {V W : Scheme.{u}} (f : V ⟶ W) =>
        Flat f ∧ LocallyOfFinitePresentation f)) t) :
    IsOpenMap (StackPoints.ofScheme t) := by
  intro V hV
  rw [isOpen_iSup_iff]
  intro T
  rw [isOpen_iSup_iff]
  intro q
  rw [isOpen_coinduced]
  obtain ⟨R, hR⟩ := _ht.2.2 T q
  obtain ⟨π, hπ⟩ := (holdsViaSome_iff_exists
    (P := fun {V W : Scheme.{u}} (f : V ⟶ W) => Flat f ∧ LocallyOfFinitePresentation f)
    (q := R.toBase)).mp hR
  let g : π.U ⟶ T := yoneda.preimage (π.a ≫ R.toBase)
  let h : π.U ⟶ U := yoneda.preimage (π.a ≫ R.toSource)
  have : Flat g := hπ.1
  have : LocallyOfFinitePresentation g := hπ.2
  have : UniversallyOpen g := UniversallyOpen.of_flat g
  rw [StackPoints.preimage_image_of_presentation t q R π V]
  exact g.isOpenMap _ (hV.preimage h.continuous)

end HodgeAtoms.Stack
