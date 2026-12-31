module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_point_fiber_degree
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.has_coarse_degree
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.def.stack_layer.representation_source_projection
public import Mathlib.RingTheory.HopkinsLevitzki
public import Mathlib.Topology.KrullDimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.flat_proper_atlas_fibre_residue_algebraic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.scheme_topologicalKrullDim_zero_of_residue_algebraic
import StacksFrontier.AlgebraicGeometry.Spaces.DimensionZeroOverFieldSpecialization
import StacksFrontier.AlgebraicGeometry.Etale.NeighborhoodStalkFiber
import TauCeti.AlgebraicGeometry.Morphisms.LocallyQuasiFinite

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Order
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- Dimension zero from genericity of every fibre point, for a proper
equal-dimensional `q` and a generic field point of `V`: the residue field
at every point of `T` is algebraic over the residue field at its image in
`Spec F` (the finiteness step: properness and equal dimensions make the
function field of `W` finite over that of `V`), the second projection is
locally of finite type, and a nonempty scheme of finite type over a field
with algebraic residue fields everywhere has no nontrivial
specialization, hence topological Krull dimension zero. Step of
`flat_proper_atlas_generic_fibre_zero_dim`. -/
@[blueprint "flat_proper_atlas_fibre_zero_dim_of_generic"]
theorem flatProperAtlasFibreZeroDimOfGeneric {K : Type u} [Field K]
    {S X : StackOver (Spec (CommRingCat.of K))}
    (W : IntegralClosedSubstack S) (V : IntegralClosedSubstack X)
    (q : StackOver.Hom (W.W.toStackOver S) (V.W.toStackOver X))
    (hW : IsDeligneMumford (W.W.toStackOver S).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (W.W.toStackOver S) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (W.W.toStackOver S))
    (hq : IsProperMorphismDMStacks (closedSubstack_inherits_stack_properties S W)
      (closedSubstack_inherits_stack_properties X V) q)
    (hdim : W.dimension = V.dimension)
    (hV : IsDeligneMumford (V.W.toStackOver X).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (V.W.toStackOver X) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (V.W.toStackOver X))
    (F : Type u) [Field F]
    (rV : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of F))) V.W.toStack)
    (hgen : closure {StackPoints.ofScheme rV (IsLocalRing.closedPoint F)} = Set.univ)
    (U : Scheme.{u})
    (aU : StackInGroupoids.Hom (schemeStack U) W.W.toStack)
    (haU : IsRepresentableWith (HoldsViaSome @Etale) aU)
    (R : SpaceRep (aU.vcomp q.left) rV) (T : Scheme.{u})
    (e : yoneda.obj T ≅ R.space) (h : T ⟶ U)
    (hh : yoneda.map h = e.hom ≫ R.toSource)
    (hgenT : ∀ t : T, closure {StackPoints.ofScheme aU (h t)} = Set.univ)
    (hne : Nonempty T) :
    topologicalKrullDim ↥T = 0 := by
  obtain ⟨hπ, halg⟩ := flatProperAtlasFibreResidueAlgebraic W V q hW hq hdim hV
    F rV hgen U aU haU R T e h hh hgenT hne
  exact schemeTopologicalKrullDimZeroOfResidueAlgebraic
    (yoneda.preimage (e.hom ≫ R.toBase)) hπ halg hne

end HodgeAtoms.Stack
