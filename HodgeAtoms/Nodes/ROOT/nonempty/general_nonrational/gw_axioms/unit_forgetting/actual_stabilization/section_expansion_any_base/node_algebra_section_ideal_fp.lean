module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.RingTheory.Node.Basic
public import Mathlib.Algebra.Module.FinitePresentation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_uniqueness_node_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.node_section_ideal_fp

public section

open TauCeti

namespace HodgeAtoms.Stack

universe u

/-- The section ideal on the standard node is finitely presented over the node algebra. -/
theorem nodeAlgebra_sectionIdeal_finitePresentation (A : Type u) [CommRing A] (a b : A) :
    Module.FinitePresentation (NodeAlgebra A (a * b))
      ↥(Ideal.span {NodeAlgebra.coord (a * b) 0 - algebraMap A (NodeAlgebra A (a * b)) a,
        NodeAlgebra.coord (a * b) 1 - algebraMap A (NodeAlgebra A (a * b)) b}) := by
  let N := NodeAlgebra A (a * b)
  let x := NodeAlgebra.coord (a * b)
  have hgen : Algebra.adjoin A ({x 0, x 1} : Set N) = ⊤ := by
    have e : Set.range x = ({x 0, x 1} : Set N) := by
      ext z
      constructor
      · rintro ⟨i, rfl⟩
        fin_cases i <;> simp
      · rintro (rfl | hz)
        · exact ⟨0, rfl⟩
        · exact ⟨1, (Set.mem_singleton_iff.mp hz).symm⟩
    rw [← e]
    exact NodeAlgebra.adjoin_range_coord (a * b)
  obtain ⟨q, hq, hker, hx, hy⟩ := HodgeAtoms.exists_nodeSectionEquation_presentation
    (R' := A) (R'' := A) (N := N) (a * b) (x 0) (x 1)
    (NodeAlgebra.coord_zero_mul_coord_one _) hgen
    (fun Q _ _ p r h => ⟨NodeAlgebra.lift (a * b) p r h, NodeAlgebra.lift_coord_zero _ _ _ _,
      NodeAlgebra.lift_coord_one _ _ _ _⟩)
    a b (by simp) N (RingHom.id N) (algebraMap A N) (by ext; simp)
    (by intro S _ f g h; refine ⟨f, rfl, ?_⟩; simpa using h)
    (by intro S _ k k' h _; exact h)
  have h := HodgeAtoms.nodeSectionIdeal_finitePresentation a b q hq hker
  rw [hx, hy] at h
  exact h

end HodgeAtoms.Stack
