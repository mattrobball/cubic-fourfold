module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.marked_map_degree_locus
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.degree_condition_iff
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.arbitrary_base_descent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.arbitrary_base_descent_comparisons
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.complex_fiber_class_eq_marked_map_fibre_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.complex_fiber_class_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.complex_fiber_class_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.degree_locus_fiber_class
import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.arbitrary_base_stable_map_homological_degree_modelwise_assignment.api
import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.marked_map_degree_locus.api.mem_iff
import HodgeAtoms.Nodes.def.stack_layer.marked_map_slice_pseudofunctor.api

public section

open CategoryTheory AlgebraicGeometry Opposite
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option linter.style.haveILetI false

/-- A degree-`β` marked map over a scheme locally of finite type over `ℂ` has degree-`β` locus
equal to its whole base. -/
theorem markedMapDegreeLocus_eq_univ_of_prop
    (Y : Scheme.{0}) (sY : Y ⟶ Spec (.of ℂ))
    [IsIntegral Y] [ConnectedSpace Y] [Smooth sY] [IsGrothendieckProjective sY]
    (n : ℕ) (T : Over (Spec (.of ℂ))) [hT : LocallyOfFiniteType T.hom]
    (ξ : (markedMapSlicePseudofunctor sY n).obj (LocallyDiscrete.mk (op T)))
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (Over.mk sY)))
    (h : (markedMapDegreeObjectProperty sY n β).prop (LocallyDiscrete.mk (op T)) ξ) :
    markedMapDegreeLocus Y sY n T hT ξ β = Set.univ := by
  have hcond : homologicalDegreeSubstackCondition Y sY n T ξ β :=
    (homologicalDegreeSubstackCondition_iff Y sY n T ξ β).mpr h
  have hfib : ∀ s : ComplexPoint T,
      markedMapFibreDegree Y sY n
        (((markedMapSlicePseudofunctor sY n).map s.op.toLoc).toFunctor.obj ξ) = β := by
    intro s
    let U : Over (Spec (.of ℂ)) := Over.mk (𝟙 (Spec (.of ℂ)))
    let i : U ⟶ T := s
    have hU : IsAffine U.left := isAffine_Spec _
    obtain ⟨m⟩ := (arbitraryBaseDescent Y sY n T ξ β U i).1 hU
    let z : ComplexPoint U := 𝟙 U
    have hmem : z.underlying ∈ arbitraryBaseStableMapHomologicalDegreeModelwiseAssignment
        Y sY n T ξ β U i m := by
      rw [hcond U i m]
      exact Set.mem_univ _
    rw [arbitraryBaseStableMapHomologicalDegreeModelwiseAssignment_def] at hmem
    let t : ComplexPoint m.T := z ≫ m.phi
    have hdegree : t.underlying ∈ markedMapDegreeLocus Y sY n m.T m.finiteType.1 m.eta β := by
      have htu : t.underlying = m.phi.left z.underlying :=
        AlgebraicGeometry.Point.underlying_map m.phi z
      rw [htu]
      exact hmem
    letI : LocallyOfFiniteType m.T.hom := m.finiteType.1
    have hclassModel := complexFiberClass_eq_of_mem_markedMapDegreeLocus
      (Over.mk sY) m.T n m.eta β t hdegree
    have hclass : complexFiberClass (Over.mk sY) T n ξ s = β := by
      calc
        complexFiberClass (Over.mk sY) T n ξ s =
            complexFiberClass (Over.mk sY) U n
              (((markedMapSlicePseudofunctor sY n).map i.op.toLoc).toFunctor.obj ξ) z := by
          rw [markedMapSlicePseudofunctor_map_obj sY n i]
          exact (complexFiberClass_pullback (Over.mk sY) T U n i ξ z).symm
        _ = complexFiberClass (Over.mk sY) U n
              (((markedMapSlicePseudofunctor sY n).map m.phi.op.toLoc).toFunctor.obj m.eta) z :=
            (complexFiberClass_iso (Over.mk sY) U n m.theta z).symm
        _ = complexFiberClass (Over.mk sY) m.T n m.eta t := by
            rw [markedMapSlicePseudofunctor_map_obj sY n m.phi]
            exact complexFiberClass_pullback (Over.mk sY) m.T U n m.phi m.eta z
        _ = β := hclassModel
    exact (complexFiberClass_eq_markedMapFibreDegree Y sY T n ξ s).symm.trans hclass
  apply Set.eq_univ_of_forall
  intro t
  rw [mem_markedMapDegreeLocus_iff]
  exact ⟨connectedComponent t, ⟨t, rfl⟩, mem_connectedComponent, fun s _ => hfib s⟩

end HodgeAtoms.Stack
