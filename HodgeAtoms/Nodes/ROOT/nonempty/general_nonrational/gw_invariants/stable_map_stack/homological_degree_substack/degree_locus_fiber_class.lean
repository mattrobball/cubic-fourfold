module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.marked_map_degree_locus
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.complex_fiber_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.complex_fiber_class_eq_marked_map_fibre_degree

@[expose] public section

open CategoryTheory AlgebraicGeometry Opposite

namespace HodgeAtoms

/-- On the degree-`γ` locus of a genus-zero marked map over a complex scheme locally of finite
type, the integral fiber class at every complex point is `γ`. -/
@[blueprint "degree_locus_fiber_class"]
theorem complexFiberClass_eq_of_mem_markedMapDegreeLocus
    (Y S : Over (Spec (.of ℂ))) [LocallyOfFiniteType S.hom] (n : ℕ)
    (ξ : (Stack.markedMapSlicePseudofunctor Y.hom n).obj (LocallyDiscrete.mk (op S)))
    (γ : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y))
    (s : ComplexPoint S)
    (hs : s.underlying ∈ Stack.markedMapDegreeLocus Y.left Y.hom n S inferInstance ξ γ) :
    complexFiberClass Y S n ξ s = γ := by
  obtain ⟨Z, -, hsZ, hZ⟩ := hs
  exact (complexFiberClass_eq_markedMapFibreDegree Y.left Y.hom S n ξ s).trans (hZ s hsZ)

end HodgeAtoms
