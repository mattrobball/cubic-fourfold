module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».concept.gw.marked_map_fibre_degree

import HodgeAtoms.Nodes.«def».concept.gw.marked_map_fibre_degree_source_curve_iso
import HodgeAtoms.Nodes.«def».concept.gw.marked_map_fibre_degree_eq_of_source_curve_iso

@[expose] public section

open AlgebraicGeometry CategoryTheory Opposite

namespace HodgeAtoms

/-- Isomorphic marked maps over the complex point have the same fibre degree. -/
@[blueprint "marked_map_fibre_degree_eq_of_iso"]
theorem markedMapFibreDegree_eq_of_iso
    (Y : Scheme.{0}) (sY : Y ⟶ Spec (.of ℂ)) (n : ℕ)
    {η η' : Stack.MarkedMapObject sY (𝟙 (Spec (.of ℂ))) n}
    (e : η ≅ η') :
    markedMapFibreDegree Y sY n η = markedMapFibreDegree Y sY n η' := by
  obtain ⟨eC, ⟨hcompat, _⟩⟩ :=
    markedMapFibreDegree_source_curve_iso (Spec (.of ℂ)) Y sY n e
  exact markedMapFibreDegree_eq_of_source_curve_iso Y sY n n eC hcompat

end HodgeAtoms
