module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.expansion_module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.two_generator_node
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.two_generator_node.api
import TauCeti.Data.Fin.Tuple.Basic

public section

open TauCeti

namespace HodgeAtoms.Stack

universe u

/-- In the presentation of the expansion module of the node by two generators, the image of the
inclusion of the unit ideal is minus the sum of the two generators. -/
theorem nodeExpansionModule_secondGenerator (A : Type u) [CommRing A] (a b : A)
    (I J : Ideal (NodeAlgebra A (a * b)))
    (hI : I = Ideal.span {NodeAlgebra.coord (a * b) 0 - algebraMap A (NodeAlgebra A (a * b)) a,
        NodeAlgebra.coord (a * b) 1 - algebraMap A (NodeAlgebra A (a * b)) b}) (hJ : J = ⊤) :
    ∃ c : ((Fin 2 → NodeAlgebra A (a * b)) ⧸ nodeRelationSubmodule A a b)
        ≃ₗ[NodeAlgebra A (a * b)] expansionModule (NodeAlgebra A (a * b)) I J,
      c.symm (expansionModuleE2 (NodeAlgebra A (a * b)) I J J.subtype) =
        -((nodeRelationSubmodule A a b).mkQ (Pi.single 0 1) +
          (nodeRelationSubmodule A a b).mkQ (Pi.single 1 1)) := by
  subst hI hJ
  obtain ⟨e, he⟩ := nodeExpansionModule_chartPresentation A a b
  obtain ⟨α, h0, h1, h2⟩ := he 1 1
  refine ⟨e.symm, ?_⟩
  let R := NodeAlgebra A (a * b)
  let I : Ideal R := Ideal.span {NodeAlgebra.coord (a * b) 0 - algebraMap A (NodeAlgebra A (a * b)) a,
        NodeAlgebra.coord (a * b) 1 - algebraMap A (NodeAlgebra A (a * b)) b}
  have hα : α = I.subtype := by
    apply LinearMap.ext_on_range (v := fun i : Fin 2 => if i = 0 then
        (⟨NodeAlgebra.coord (a * b) 0 - algebraMap A R a,
          Submodule.subset_span (Set.mem_insert _ _)⟩ : I) else
        ⟨NodeAlgebra.coord (a * b) 1 - algebraMap A R b,
          Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))⟩)
    · apply Submodule.map_injective_of_injective I.injective_subtype
      rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype, ← Set.range_comp]
      refine congrArg (Submodule.span R) ?_
      rw [Fin.range_fin_two]
      rfl
    · intro i
      fin_cases i
      · refine h0.trans ?_
        rw [one_mul, one_mul]
        rfl
      · refine h1.trans ?_
        rw [neg_one_mul, one_mul, neg_add_eq_sub]
        rfl
  have hs : expansionModuleE2 R I ⊤ (⊤ : Ideal R).subtype = -expansionModuleE1 R I ⊤ I.subtype := by
    rw [eq_neg_iff_add_eq_zero, add_comm]
    exact expansionModule_relation R I ⊤
  change e (expansionModuleE2 R I ⊤ (⊤ : Ideal R).subtype) = _
  subst hα
  rw [hs, map_neg]
  refine (congrArg Neg.neg h2).trans ?_
  rw [← map_add]
  refine congrArg (fun v => -(nodeRelationSubmodule A a b).mkQ v) ?_
  funext i
  fin_cases i <;> simp

end HodgeAtoms.Stack
