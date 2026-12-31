module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.shape
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.incidence_stack_components_forward.descended_degree_open_top
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.point_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.family_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.complex_fiber_class_eq_marked_map_fibre_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.pullback_stable_degree
import HodgeAtoms.Nodes.«def».concept.gw.marked_map_fibre_degree_map_comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.cycle_fiber_integral.nodal_curve_family_fiber_integral.fiber_point_reduction.point_dual_reduction.fibre_constancy
public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicTopology.Singular TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack _root_.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped Classical

namespace HodgeAtoms


set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)

open CategoryTheory.Limits IsLocalRing Opposite
/-- A connected finite type chart of stable maps with a complex
point has a common represented degree for the family and every
complex fibre. -/
theorem bigJFixed_chart_degree (Y : SmoothProjectiveComplexVariety)
    (U : Over S) [ConnectedSpace U.left] [LocallyOfFiniteType U.hom] [QuasiCompact U.hom]
    {n : ℕ} (A : MarkedMapObject Y.over.hom U.hom n) (st : A.of.obj.IsStableMap)
    (r : ComplexPoint U) :
    ∃ d : effectiveNumericalCurveClasses Y.over.hom,
      ∃ β ∈ representedStableMapHomologyClasses Y.over d,
        markedMapDescendedDegreeOpen Y.structureMap n U A β = ⊤ ∧
        ∀ s : ComplexPoint U, markedMapDescendedDegreeOpen Y.structureMap n (Over.mk (𝟙 S))
          ((markedMapPull Y.over.hom _ s).obj A) β = ⊤ := by
  let W := Over.mk (𝟙 S)
  have : LocallyOfFiniteType W.hom := inferInstanceAs (LocallyOfFiniteType (𝟙 S))
  have : QuasiCompact W.hom := inferInstanceAs (QuasiCompact (𝟙 S))
  let X := (markedMapPull Y.over.hom n r).obj A
  obtain ⟨d,β,hd,top⟩ := bigJFixed_point_degree Y n X
    (HilbertGraph.markedMapPull_isStableMap Y.over.hom _ r A st)
  let deg := fun s : ComplexPoint U => markedMapFibreDegree Y.scheme Y.structureMap n
    (((markedMapSlicePseudofunctor Y.structureMap n).map s.op.toLoc).toFunctor.obj A)
  have fibre (s : ComplexPoint U) : deg s = β := by
    have eq : deg s = deg (𝟙 W ≫ r) :=
      (complexFiberClass_eq_markedMapFibreDegree Y.scheme Y.structureMap U n A s).symm.trans
        ((complexFiberClass_eq_of_connectedComponent Y.over U n A s (𝟙 W ≫ r) (by
          rw [PreconnectedSpace.connectedComponent_eq_univ,PreconnectedSpace.connectedComponent_eq_univ])).trans
        (complexFiberClass_eq_markedMapFibreDegree Y.scheme Y.structureMap U n A _))
    exact eq.trans ((markedMapFibreDegree_map_comp Y.scheme Y.structureMap n r (𝟙 W) A).trans
      (oneNode_fibreDegree_of_descendedDegreeOpen_top Y (T := W) X β top (𝟙 W)))
  refine ⟨d,β,hd,descendedDegreeOpen_top_of_fibreDegree Y.structureMap n U A β fibre,?_⟩
  intro s
  apply descendedDegreeOpen_top_of_fibreDegree Y.structureMap n W _ β
  intro t
  exact (markedMapFibreDegree_map_comp Y.scheme Y.structureMap n s t A).symm.trans (fibre (t ≫ s))
end HodgeAtoms
