module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.marked_map_degree_locus
import all HodgeAtoms.Nodes.«def».stack_layer.users.concepts.marked_map_degree_locus
import all HodgeAtoms.Nodes.«def».concept.gw.marked_map_fibre_degree

public section

open CategoryTheory AlgebraicGeometry Opposite

namespace HodgeAtoms.Stack

/-- A point lies in the degree-`γ` locus iff some connected component through it has fibre
degree `γ` at each of its complex points. -/
@[blueprint "mem_marked_map_degree_locus_iff"]
theorem mem_markedMapDegreeLocus_iff
    (Y : Scheme.{0}) (sY : Y ⟶ Spec (.of ℂ)) (n : ℕ)
    (T : Over (Spec (.of ℂ))) (hT : LocallyOfFiniteType T.hom)
    (eta : (markedMapSlicePseudofunctor sY n).obj (LocallyDiscrete.mk (op T)))
    (gamma : AlgebraicTopology.Singular.IntegralSingularHomology 2
      (AlgebraicGeometry.ComplexPoint (Over.mk sY)))
    (t : T.left) :
    t ∈ markedMapDegreeLocus Y sY n T hT eta gamma ↔
      ∃ Z : Set T.left, (∃ t₀ : T.left, Z = connectedComponent t₀) ∧ t ∈ Z ∧
        ∀ (s : ComplexPoint T), s.underlying ∈ Z →
          markedMapFibreDegree Y sY n
            (((markedMapSlicePseudofunctor sY n).map s.op.toLoc).toFunctor.obj eta) = gamma := by
  exact Iff.rfl

end HodgeAtoms.Stack
