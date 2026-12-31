module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.prestable_marked_cotangent_representation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.relabel_intrinsic_cone_square_piece1a_stack
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback
import HodgeAtoms.Nodes.Concepts.prestable_marked_cotangent_representation.api
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.stage_marking_swap.line_reindex.api
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback.api

public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- If a line on the stack of marked curves represents the cotangent line at the marking `j`, then its
pullback along the renumbering of the markings by `σ` represents the cotangent line at `σ j`. -/
theorem IsPrestableMarkedCotangentRepresentation.reindex {n : ℕ}
    (hG : IsGroupoidValued (markedCurveStack.{u} n))
    (hS : (markedCurveStack.{u} n).IsStack Scheme.fppfTopology)
    (σ : Equiv.Perm (Fin n)) (j : Fin n)
    (C : StackFiniteLocallyFreeModule (⟨markedCurveStack n, hG, hS⟩ : StackInGroupoids))
    (hC : IsPrestableMarkedCotangentRepresentation j hG hS C) :
    IsPrestableMarkedCotangentRepresentation (σ j) hG hS
      (stackFiniteLocallyFree_pullback (Z := ⟨markedCurveStack n, hG, hS⟩)
        (Y := ⟨markedCurveStack n, hG, hS⟩) (markedCurveStackReindex.{u} n σ) C) := by
  rw [isPrestableMarkedCotangentRepresentation_iff (σ j) hG hS]
  refine ⟨?_, ?_⟩
  · intro x t
    rw [stackFiniteLocallyFree_pullback_pullback (markedCurveStackReindex.{u} n σ) C x]
    exact IsPrestableMarkedCotangentRepresentation.rank_eq_one j hG hS hC
      ((Pseudofunctor.CoGrothendieck.map (markedCurveStackReindex.{u} n σ)).obj x) t
  · exact reindex_lifts_exists hG hS σ j C hC

end HodgeAtoms.Stack
