module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_point_fiber_degree
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.has_coarse_degree
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import Mathlib.Topology.KrullDimension

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.coarse_open_structure_maps
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.coarse_open_scheme_dimension

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Order
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- Coarse open schemes over a field have equal dimension and structure
morphisms: integral schemes `A, B` open-immersed (as presheaves) into the
selected coarse spaces of equal-dimensional integral closed substacks
`W, V`, with a dominant `g : A ⟶ B` compatible over the coarse map `f`,
admit locally finite type structure morphisms to `Spec K` with
`g ≫ sB = sA`, and `A` and `B` have the same topological Krull dimension
(a nonempty open of an irreducible coarse space has the coarse dimension;
`selectedCoarseSpace_dimension` and `coarseDenseAffineDimension`).
Step of `genericCoarseDegreeFinite`, feeding the library lemma
`Scheme.Hom.finite_functionFieldMap_of_topologicalKrullDim_eq`
(dominant morphisms of equal dimension are generically finite). -/
@[blueprint "coarse_open_dimension_over_field"]
theorem coarseOpenDimensionOverField {K : Type u} [Field K]
    {S X : StackOver (Spec (CommRingCat.of K))}
    (W : IntegralClosedSubstack S) (V : IntegralClosedSubstack X)
    (hdim : W.dimension = V.dimension)
    (A B : Scheme.{u}) (g : A ⟶ B)
    (hA : IsIntegral A) (hB : IsIntegral B) (hdg : IsDominant g)
    (f : (selectedCoarseDenseAffineOpen S W).1 ⟶
      (selectedCoarseDenseAffineOpen X V).1)
    (jA : yoneda.obj A ⟶ (selectedCoarseDenseAffineOpen S W).1.left.obj)
    (jB : yoneda.obj B ⟶ (selectedCoarseDenseAffineOpen X V).1.left.obj)
    (hjA : (@IsOpenImmersion).presheaf jA)
    (hjB : (@IsOpenImmersion).presheaf jB)
    (hgcomm : yoneda.map g ≫ jB = jA ≫ f.left.hom) :
    ∃ (sA : A ⟶ Spec (CommRingCat.of K)) (sB : B ⟶ Spec (CommRingCat.of K)),
      LocallyOfFiniteType sA ∧ LocallyOfFiniteType sB ∧ g ≫ sB = sA ∧
      topologicalKrullDim A = topologicalKrullDim B := by
  obtain ⟨sA, sB, hsA, hsB, hgs⟩ :=
    coarseOpenStructureMaps W V A B g hA hB f jA jB hjA hjB hgcomm
  refine ⟨sA, sB, hsA, hsB, hgs, ?_⟩
  rw [coarseOpenSchemeDimension W A hA jA hjA sA hsA,
    coarseOpenSchemeDimension V B hB jB hjB sB hsB, hdim]

end HodgeAtoms.Stack
