module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.selectedCoarseDenseAffineOpen_properties
import HodgeAtoms.Nodes.«def».chow.closed_substack_point_generic_of_atlas_closure
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api
import HodgeAtoms.Nodes.«def».chow.stack_points_topology.api
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.closedSubstack_inherits_stack_properties
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.point_height_substack.etale_atlas_fibre_specializes
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.dm_integral_substack_generic_point_eq.stack_points_generic_eq_qs_base
import TauCeti.Topology.Sober

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

open IntegralSubstack

universe u

/-- A point of an open neighbourhood of an atlas point over the generic point
`ξ` of `W` has a field as its local ring: the étale atlas is a local
isomorphism onto the (reduced, irreducible) generic residual gerbe, so such a
point is a generic point of its component. This is a step of
`coarseGenericChartEtaleAt_of_generic`: it needs neither the coarse space nor
the chart map, only the atlas and the open immersion. -/
@[blueprint "stack_coarse_generic_stalk_isField_of_generic"]
theorem coarseGenericStalkIsField_of_generic
    {B : Scheme.{u}} [B.IsSeparated] [CompactSpace B] [IsLocallyNoetherian B]
    (X : StackOver B) (W : IntegralClosedSubstack X) (ξ : StackPoints X.X)
    (U : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack U) W.W.toStack)
    (hEtale : IsRepresentableWith (HoldsViaSome @Etale) t)
    (hSurj : IsRepresentableWith (HoldsViaSome @Surjective) t)
    (hclosure : closure {ξ} = Set.range (StackPoints.ofScheme
      (t.vcomp (ClosedSubstack.inclusionOver X W.W).left)))
    (u : U)
    (hu : StackPoints.ofScheme
      (t.vcomp (ClosedSubstack.inclusionOver X W.W).left) u = ξ) :
    ∀ (U' : Scheme.{u}) (j : U' ⟶ U) (u' : U'),
      j u' = u → IsOpenImmersion j → IsField ↥(U'.presheaf.stalk u') := by
  classical
  -- The closed substack `W`, as a stack over `B`, is Deligne--Mumford, separated and of
  -- finite type.
  have hZW := closedSubstack_inherits_stack_properties X W
  -- The image of `u` in `|W|` is the generic point of `W`.
  have hgenW : IsGenericPoint (StackPoints.ofScheme t u) Set.univ := by
    have h := ClosedSubstack.point_generic_of_atlas_closure X W.W ξ t hEtale hSurj hclosure
      ((t.app (.mk (op U))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩)) u hu
    rwa [StackPoints.ofScheme_eq_ofObj]
  -- The atlas point map `U → |W|` is continuous for the topology on `|W|`.
  have hcont : Continuous (StackPoints.ofScheme t) := by
    rw [continuous_def]
    intro s hs
    exact StackPoints.isOpen_iff_ofScheme.mp hs U t
  -- Hence `u` has no proper generization in `U`: a generization `y` of `u` maps to a
  -- generization of the generic point of `W`, hence to the same point of `|W|`, and two
  -- comparable points in one fibre of the étale atlas are equal.
  have hgenU : u ∈ genericPoints U := by
    rw [TauCeti.mem_genericPoints_iff]
    intro y hy
    have hspec : StackPoints.ofScheme t y ⤳ StackPoints.ofScheme t u := hy.map hcont
    have hgeny : IsGenericPoint (StackPoints.ofScheme t y) Set.univ := by
      rw [isGenericPoint_def]
      apply Set.Subset.antisymm (Set.subset_univ _)
      rw [← hgenW.def]
      exact closure_minimal (Set.singleton_subset_iff.mpr hspec.mem_closure) isClosed_closure
    have heq_image : StackPoints.ofScheme t y = StackPoints.ofScheme t u :=
      stackPoints_generic_eq_qs_base (W.W.toStackOver X) hZW _ _ hgeny hgenW
    exact etaleAtlas_eq_of_specializes_of_map_eq (W.W.toStackOver X) hZW t hEtale y u hy
      heq_image
  -- The atlas scheme `U` is reduced, so the stalk at a generic point of a component is a field.
  have : IsReduced U := W.etaleAtlases_reduced U t hEtale hSurj
  have hfieldU : IsField ↥(U.presheaf.stalk u) :=
    AlgebraicGeometry.isField_stalk_of_closure_mem_irreducibleComponents U u hgenU
  intro U' j u' hju hj
  have : IsOpenImmersion j := hj
  have hfieldU' : IsField ↥(U.presheaf.stalk (j u')) := by
    rw [hju]
    exact hfieldU
  exact (asIso (j.stalkMap u')).commRingCatIsoToRingEquiv.symm.isField hfieldU'

end HodgeAtoms.Stack
