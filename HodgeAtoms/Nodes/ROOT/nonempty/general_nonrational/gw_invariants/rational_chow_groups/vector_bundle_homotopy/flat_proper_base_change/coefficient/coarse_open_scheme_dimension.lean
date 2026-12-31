module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_point_fiber_degree
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.has_coarse_degree
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import Mathlib.Topology.KrullDimension
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.coarse_dense_affine_dimension.coarse_space_dimension
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.coarse_dense_affine_dimension.dense_open_dimension_helpers.dense_open_dimension_eq
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space_public.integral_coarse_moduli_space
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.represented_common_open_geometry
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.selectedCoarseDenseAffineOpen.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Order
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Stack.IntegralSubstack
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- Minted sub-step of `coarseOpenDimensionOverField`: an integral scheme
locally of finite type over `Spec K` that presheaf-open-immerses into the
selected coarse space of an integral closed substack `W` over `Spec K`
has the same topological Krull dimension as `W`. Route: the point map of
the presheaf open immersion is an open embedding with nonempty range in
the irreducible point space of the coarse space, whose dimension is
`W.dimension` by `selectedCoarseSpace_dimension` (and
`coarseDenseAffineDimension` for the dense affine open); a nonempty open
subspace of an irreducible locally finite type scheme over a field has
the ambient dimension (`TauCeti` open-embedding dimension lemmas). -/
@[blueprint "coarse_open_scheme_dimension"]
theorem coarseOpenSchemeDimension {K : Type u} [Field K]
    {S : StackOver (Spec (CommRingCat.of K))}
    (W : IntegralClosedSubstack S)
    (A : Scheme.{u}) (hA : IsIntegral A)
    (jA : yoneda.obj A ⟶ (selectedCoarseDenseAffineOpen S W).1.left.obj)
    (hjA : (@IsOpenImmersion).presheaf jA)
    (sA : A ⟶ Spec (CommRingCat.of K)) (hsA : LocallyOfFiniteType sA) :
    topologicalKrullDim A = W.dimension := by
  classical
  -- The selected coarse space is integral: decent with irreducible point space.
  have hInt : integralAlgebraicSpace (selectedCoarseDenseAffineOpen S W).1.left := by
    obtain ⟨M, π, V, jV, hDM, hSep, hFTW, hCoarse, -⟩ := selectedCoarseDenseAffineOpen S W
    exact integral_coarse_moduli_space S W M.left ⟨hDM, hSep, hFTW, π.left, hCoarse⟩
  haveI : IrreducibleSpace (Points (selectedCoarseDenseAffineOpen S W).1.left.obj) := hInt.2.2
  have hFT : HoldsViaSome @LocallyOfFiniteType (selectedCoarseDenseAffineOpen S W).1.hom.hom :=
    ((algebraic_space_agreement_finite_type (selectedCoarseDenseAffineOpen S W).1
      inferInstance inferInstance).mp
      (selectedCoarseDenseAffineOpen_isFiniteTypeStack_fst S W)).2
  -- The range of `jA` on points is a nonempty open of the irreducible point space, hence dense.
  have hOpen : IsOpen (Set.range (Points.map jA)) := presheafOpen_range_isOpen jA hjA
  have hne : (Set.range (Points.map jA)).Nonempty := by
    haveI := hA
    obtain ⟨x⟩ := (inferInstance : Nonempty A)
    exact ⟨Points.map jA (schemePoint A x), ⟨schemePoint A x, rfl⟩⟩
  have hDense : DenseRange (Points.map jA) := hOpen.dense hne
  have hdim := denseOpen_dimension_eq (selectedCoarseDenseAffineOpen S W).1.hom.hom hFT
    hInt.1 jA hjA hDense
  rw [hdim]
  exact selectedCoarseSpace_dimension S W

end HodgeAtoms.Stack
