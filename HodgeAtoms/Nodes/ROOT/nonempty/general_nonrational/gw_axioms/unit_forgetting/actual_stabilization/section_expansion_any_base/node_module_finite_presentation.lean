module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Module.FinitePresentation
public import TauCeti.RingTheory.Node.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.expansion_module
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.expansion_module_node

public noncomputable section

open TauCeti

namespace HodgeAtoms.Stack

universe u

/-- For a commutative ring `A` and elements `a`, `b` of `A`, the expansion module of
`NodeAlgebra A (a * b)` for the section ideal `(x - a, y - b)` and the unit ideal is finitely
presented. -/
theorem nodeExpansionModule_finitePresentation (A : Type u) [CommRing A] (a b : A) :
    Module.FinitePresentation (NodeAlgebra A (a * b))
      (expansionModule (NodeAlgebra A (a * b))
        (Ideal.span {NodeAlgebra.coord (a * b) 0 - algebraMap A (NodeAlgebra A (a * b)) a,
                     NodeAlgebra.coord (a * b) 1 - algebraMap A (NodeAlgebra A (a * b)) b})
        ⊤) := by
  obtain ⟨e, -⟩ := nodeExpansionModule_presentation A a b
  apply e.finitePresentation_iff.mpr
  exact Module.finitePresentation_of_surjective
    (Submodule.span (NodeAlgebra A (a * b))
      {(![NodeAlgebra.coord (a * b) 1, algebraMap A (NodeAlgebra A (a * b)) b] :
          Fin 2 → NodeAlgebra A (a * b)),
       (![algebraMap A (NodeAlgebra A (a * b)) a, NodeAlgebra.coord (a * b) 0] :
          Fin 2 → NodeAlgebra A (a * b))}).mkQ
    (Submodule.mkQ_surjective _)
    (by
      rw [Submodule.ker_mkQ]
      exact Submodule.fg_span (Set.Finite.insert _ (Set.finite_singleton _)))

end HodgeAtoms.Stack
