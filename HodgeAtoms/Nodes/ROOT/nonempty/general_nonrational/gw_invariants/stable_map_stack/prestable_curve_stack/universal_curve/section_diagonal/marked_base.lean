module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_stack
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.diagonal_and_marked_atlas
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.universal_curve.section_diagonal.terminal_slice_equivalence
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.representability_for_artin_clauses_transport

@[expose] public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The diagonal of the marked prestable curve pseudofunctor on all schemes. -/
@[blueprint "marked_curve_stack_absolute_diagonal"]
theorem markedCurveStack_absoluteDiagonal (n : ℕ) (U : Scheme.{u})
    (a : (schemeStack U).toSchPseudofunctor.StrongTrans (markedCurveStack n)) :
    IsRepresentableWith (fun _ _ _ => True) a := by
  obtain ⟨hG, hS, hAlg, _⟩ := diagonalAndMarkedAtlas (⊤_ Scheme) n
  let e := (schPseudofunctor_terminalSliceEquivalence (markedCurveStack n) hG hS).some
  exact (representability_for_artin_clauses_transport e U a).1.mpr
    (hAlg.diagonal U (a ≫ e.hom))

end HodgeAtoms.Stack
