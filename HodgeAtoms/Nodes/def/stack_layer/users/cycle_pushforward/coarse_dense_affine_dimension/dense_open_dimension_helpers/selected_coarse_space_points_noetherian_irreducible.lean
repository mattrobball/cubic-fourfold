module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Topology.NoetherianSpace
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.selectedCoarseDenseAffineOpen
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Filtered
public import Mathlib.CategoryTheory.Monoidal.Braided.Opposite
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.CategoryTheory.Monoidal.Subcategory
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.coarse_dense_affine_dimension.coarse_map_points_homeomorph
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.child1
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.closed_substack_maximal_substacks_finite.points_noetherian

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- The selected coarse moduli space of an integral closed substack over a field has an
irreducible Noetherian point space. Irreducibility is `integral_coarse_moduli_space`
applied to the selected data; Noetherianity is transport along the coarse-map
homeomorphism on points from the finite-type stack `W` over the Noetherian `Spec k`. -/
@[blueprint "def.stack_layer.users.cycle_pushforward.coarse_dense_affine_dimension.dense_open_dimension_helpers.selected_coarse_space_points_noetherian_irreducible"]
theorem selectedCoarseSpace_points_noetherian_irreducible {k : Type u} [Field k]
    (X : StackOver (Spec (CommRingCat.of k))) (W : IntegralClosedSubstack X) :
    TopologicalSpace.NoetherianSpace
        (Points (selectedCoarseDenseAffineOpen X W).1.left.obj) ∧
      IrreducibleSpace (Points (selectedCoarseDenseAffineOpen X W).1.left.obj) := by
  obtain ⟨M, π_W, _V, _j, hDM, hSep, hFT, hCoarse, _hData⟩ :=
    selectedCoarseDenseAffineOpen X W
  have hIntegral : integralAlgebraicSpace M.left :=
    integral_coarse_moduli_space X W M.left ⟨hDM, hSep, hFT, π_W.left, hCoarse⟩
  refine ⟨?_, hIntegral.2.2⟩
  -- Noetherianity: `W` over `Spec k` is of finite type, so its (stack) point space is
  -- Noetherian (`closedSubstack_points_noetherian`); the coarse map is a homeomorphism
  -- on points (`coarseMap_pointsHomeomorph_overBase`, then the points agreement for an
  -- algebraic space viewed as a stack), and Noetherianity transports along it.
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points (W.W.toStackOver X).X) :=
    dmFiniteTypeProperStacks.pointsTopology (W.W.toStackOver X).X
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points (ofAlgSpace M.left)) :=
    dmFiniteTypeProperStacks.pointsTopology (ofAlgSpace M.left)
  have hWNoeth := closedSubstack_points_noetherian (X := W.W.toStackOver X) hFT
  obtain ⟨e, _⟩ := coarseMap_pointsHomeomorph_overBase (W.W.toStackOver X)
    hDM hSep hFT M.left π_W.left hCoarse
  obtain ⟨q, _⟩ := points_space_agreement_homeomorph M.left
  exact (TopologicalSpace.noetherianSpace_iff_of_homeomorph (e.trans q.symm)).mp hWNoeth

end HodgeAtoms.Stack
