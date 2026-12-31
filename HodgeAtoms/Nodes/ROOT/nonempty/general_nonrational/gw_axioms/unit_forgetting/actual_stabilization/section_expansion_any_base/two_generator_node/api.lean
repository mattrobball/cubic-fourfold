module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.two_generator_node
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.two_generator_node
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.expansion_module
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.expansion_module_node
import Mathlib.Tactic.FinCases
public import Mathlib.Data.Fin.VecNotation

public section

open TauCeti

namespace HodgeAtoms.Stack

universe u

/-- The two nodal chart relations present the expansion module with its dual coordinates. -/
theorem nodeExpansionModule_chartPresentation (A : Type u) [CommRing A] (a b : A) :
    ∃ e : expansionModule (NodeAlgebra A (a * b))
        (Ideal.span {NodeAlgebra.coord (a * b) 0 - algebraMap A (NodeAlgebra A (a * b)) a,
                     NodeAlgebra.coord (a * b) 1 - algebraMap A (NodeAlgebra A (a * b)) b}) ⊤
          ≃ₗ[NodeAlgebra A (a * b)]
        (Fin 2 → NodeAlgebra A (a * b)) ⧸
          nodeRelationSubmodule A a b,
      (∀ (c₀ c₁ : NodeAlgebra A (a * b)),
        ∃ α : (Ideal.span {NodeAlgebra.coord (a * b) 0 - algebraMap A (NodeAlgebra A (a * b)) a,
                           NodeAlgebra.coord (a * b) 1 - algebraMap A (NodeAlgebra A (a * b)) b} :
                  Ideal (NodeAlgebra A (a * b))) →ₗ[NodeAlgebra A (a * b)] NodeAlgebra A (a * b),
          α ⟨NodeAlgebra.coord (a * b) 0 - algebraMap A (NodeAlgebra A (a * b)) a,
              Submodule.subset_span (Set.mem_insert _ _)⟩ =
              c₀ * NodeAlgebra.coord (a * b) 0 -
                c₁ * algebraMap A (NodeAlgebra A (a * b)) a ∧
          α ⟨NodeAlgebra.coord (a * b) 1 - algebraMap A (NodeAlgebra A (a * b)) b,
              Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))⟩ =
              - c₀ * algebraMap A (NodeAlgebra A (a * b)) b +
                c₁ * NodeAlgebra.coord (a * b) 1 ∧
          e (expansionModuleE1 (NodeAlgebra A (a * b))
              (Ideal.span {NodeAlgebra.coord (a * b) 0 - algebraMap A (NodeAlgebra A (a * b)) a,
                           NodeAlgebra.coord (a * b) 1 - algebraMap A (NodeAlgebra A (a * b)) b}) ⊤
              α) =
            Submodule.Quotient.mk (![c₀, c₁] : Fin 2 → NodeAlgebra A (a * b))) := by
  have h : nodeRelationSubmodule A a b =
      Submodule.span (NodeAlgebra A (a * b))
            {(![NodeAlgebra.coord (a * b) 1, algebraMap A (NodeAlgebra A (a * b)) b] :
                Fin 2 → NodeAlgebra A (a * b)),
             (![algebraMap A (NodeAlgebra A (a * b)) a, NodeAlgebra.coord (a * b) 0] :
                Fin 2 → NodeAlgebra A (a * b))} := by
    have pair (x y : NodeAlgebra A (a * b)) :
        (fun i : Fin 2 => if i = 0 then x else y) = ![x, y] := by
      funext i
      fin_cases i <;> rfl
    unfold nodeRelationSubmodule
    rw [pair, pair]
  rw [h]
  exact nodeExpansionModule_presentation A a b

end HodgeAtoms.Stack
