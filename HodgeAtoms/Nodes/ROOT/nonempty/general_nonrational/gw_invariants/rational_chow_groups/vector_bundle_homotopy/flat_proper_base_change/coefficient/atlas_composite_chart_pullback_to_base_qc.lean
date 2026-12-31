module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_point_fiber_degree
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.has_coarse_degree
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import Mathlib.RingTheory.HopkinsLevitzki
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.substack_generic_point_image
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
public import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.composite_representation.point_trans_public.pointTrans

import HodgeAtoms.Nodes.def.stack_layer.holds_via_some_etale_presentation.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.atlas_composite_chart_pullback_scheme_quasi_compact

public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Order
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- Quasi-compact part of `atlasCompositeChartPullbackToBaseProperties`:
clause 1 of `IsProperMorphismDMStacks` gives intrinsic relative
quasi-compactness of `W x_V U_V0 -> U_V0`; with `H` affine the
composite projection is quasi-compact in the point-space sense, and an
étale presentation reads quasi-compactness of the scheme map. -/
@[blueprint "atlas_composite_chart_pullback_to_base_qc"]
theorem atlasCompositeChartPullbackToBaseQc {K : Type u} [Field K]
    {S X : StackOver (Spec (CommRingCat.of K))}
    (W : IntegralClosedSubstack S) (V : IntegralClosedSubstack X)
    (q : StackOver.Hom (W.W.toStackOver S) (V.W.toStackOver X))
    (hq : IsProperMorphismDMStacks (closedSubstack_inherits_stack_properties S W)
      (closedSubstack_inherits_stack_properties X V) q)
    (H : Scheme.{u}) (hHaff : IsAffine H)
    (aH : StackInGroupoids.Hom (schemeStack H) W.W.toStack)
    (haH : IsRepresentableWith (HoldsViaSome @Etale) aH)
    (U_V0 : Scheme.{u})
    (aV0 : StackInGroupoids.Hom (schemeStack U_V0) V.W.toStack)
    (R : SpaceRep (aH.vcomp q.left) aV0) :
    HoldsViaSome @QuasiCompact R.toBase := by
  have hV := closedSubstack_inherits_stack_properties X V
  have ha : QuasiCompact ((V.W.toStackOver X).str
      (((aH.vcomp q.left).app (.mk (op H))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (H ⟶ H)) from ⟨⟨𝟙 H⟩⟩))) := by
    have := hHaff
    infer_instance
  obtain ⟨Z, g, e, hg, he⟩ :=
    spaceRep_scheme_quasiCompact_of_separated_dm (V.W.toStackOver X) hV.1 hV.2.1 (aH.vcomp q.left) aV0 ha R
  refine (holdsViaSome_iff_exists R.toBase).mpr ⟨⟨Z, e.hom, EtaleAtlas.of_isIso e.hom⟩, ?_⟩
  exact (congrArg (fun k => QuasiCompact (yoneda.preimage k)) he).mpr
    ((congrArg (fun k => QuasiCompact k) (yoneda.preimage_map g)).mpr hg)

end HodgeAtoms.Stack
