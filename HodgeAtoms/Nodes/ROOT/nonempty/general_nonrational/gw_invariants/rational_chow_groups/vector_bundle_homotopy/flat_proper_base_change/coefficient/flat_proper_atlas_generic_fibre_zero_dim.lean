module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_point_fiber_degree
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.has_coarse_degree
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import Mathlib.RingTheory.HopkinsLevitzki
public import Mathlib.Topology.KrullDimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.flat_proper_atlas_fibre_scheme_rep
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.flat_proper_atlas_fibre_nonempty
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.flat_proper_atlas_fibre_generic_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.flat_proper_atlas_fibre_zero_dim_of_generic

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Order
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- Zero-dimensionality of the generic fibre of an atlas composite: for a
proper dense-image `q : W ⟶ V` of equal-dimensional integral closed
substacks over a field, a representable étale atlas `aU : U ⟶ W` with a
generic point `η`, and a generic field point `rV` of `V` agreeing with the
image of `η`, the scheme fibre of the composite `aU` followed by `q` over
`rV` is represented by a scheme of topological Krull dimension zero, and
that scheme is nonempty (it contains the point over `η`). Properness and
equal dimensions give relative dimension zero at the generic point; no
representability of `q` itself is used, only of the atlas. Step of
`stack_flat_proper_generic_fibre_finite`. -/
@[blueprint "flat_proper_atlas_generic_fibre_zero_dim"]
theorem flatProperAtlasGenericFibreZeroDim {K : Type u} [Field K]
    {S X : StackOver (Spec (CommRingCat.of K))}
    (W : IntegralClosedSubstack S) (V : IntegralClosedSubstack X)
    (q : StackOver.Hom (W.W.toStackOver S) (V.W.toStackOver X))
    (hW : IsDeligneMumford (W.W.toStackOver S).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (W.W.toStackOver S) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (W.W.toStackOver S))
    (hV : IsDeligneMumford (V.W.toStackOver X).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (V.W.toStackOver X) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (V.W.toStackOver X))
    (hq : IsProperMorphismDMStacks (closedSubstack_inherits_stack_properties S W)
      (closedSubstack_inherits_stack_properties X V) q)
    (hdense : @Dense (dmFiniteTypeProperStacks.points V.W.toStack)
      (dmFiniteTypeProperStacks.pointsTopology V.W.toStack)
      {y | ∃ a : StackFieldPoint W.W.toStack.toSchPseudofunctor,
        y = (show dmFiniteTypeProperStacks.points V.W.toStack from
          Quot.mk _ ⟨a.S, a.isSpecOfField, (q.left.app ⟨op a.S⟩).toFunctor.obj a.x⟩)})
    (hdim : W.dimension = V.dimension)
    (F : Type u) [Field F]
    (rV : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of F))) V.W.toStack)
    (hgen : closure {StackPoints.ofScheme rV (IsLocalRing.closedPoint F)} = Set.univ)
    (U : Scheme.{u})
    (aU : StackInGroupoids.Hom (schemeStack U) W.W.toStack)
    (haU : IsRepresentableWith (HoldsViaSome @Etale) aU)
    (η : U) (hη : η ∈ genericPoints U)
    (halign : StackPoints.ofScheme (aU.vcomp q.left) η =
      StackPoints.ofScheme rV (IsLocalRing.closedPoint F)) :
    ∃ (R : SpaceRep (aU.vcomp q.left) rV) (T : Scheme.{u})
      (e : yoneda.obj T ≅ R.space),
      topologicalKrullDim ↥T = 0 ∧ Nonempty T := by
  obtain ⟨R, T, e, _g, h, _hg, hh⟩ :=
    flatProperAtlasFibreSchemeRep V hV U (aU.vcomp q.left) F rV
  have hne : Nonempty T :=
    flatProperAtlasFibreNonempty V U (aU.vcomp q.left) F rV η halign R T e
  have hgenT :=
    flatProperAtlasFibreGenericPoint W V q hq hdense hdim F rV hgen U aU R T e h hh
  have hdim0 : topologicalKrullDim ↥T = 0 :=
    flatProperAtlasFibreZeroDimOfGeneric W V q hW hq hdim hV F rV hgen U aU haU R T e h hh hgenT hne
  exact ⟨R, T, e, hdim0, hne⟩

end HodgeAtoms.Stack
