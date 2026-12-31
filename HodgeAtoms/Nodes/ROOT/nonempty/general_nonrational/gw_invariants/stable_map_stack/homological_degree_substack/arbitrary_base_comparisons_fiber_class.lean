module
public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.arbitrary_base_descent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.complex_fiber_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.complex_fiber_class_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.complex_fiber_class_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.degree_locus_fiber_class
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.arbitrary_base_stable_map_homological_degree_modelwise_assignment
public import Hironaka.Scheme.ProjectiveBundle.Defs
@[expose] public section

open AlgebraicGeometry CategoryTheory Opposite

namespace HodgeAtoms

/-- A complex point in the glued degree locus has fiber class equal to the index. -/
@[blueprint "arbitrary_base_comparisons_fiber_class"]
theorem arbitraryBaseDescentComparisonsFiberClass
    (Y : Scheme.{0}) (sY : Y ⟶ Spec (.of ℂ))
    [IsIntegral Y] [ConnectedSpace Y] [Smooth sY] [IsGrothendieckProjective sY] (n : ℕ)
    (S : Over (Spec (.of ℂ)))
    (ξ : (Stack.markedMapSlicePseudofunctor sY n).obj (LocallyDiscrete.mk (op S)))
    (loci : AlgebraicTopology.Singular.IntegralSingularHomology 2
      (AlgebraicGeometry.ComplexPoint (Over.mk sY)) → S.left.Opens)
    (hLoc : ∀ (U : Over (Spec (.of ℂ))) (i : U ⟶ S) (hU : IsAffine U.left)
      (γ : AlgebraicTopology.Singular.IntegralSingularHomology 2
        (AlgebraicGeometry.ComplexPoint (Over.mk sY)))
      (m : Stack.FiniteTypeModelData sY n U
        (((Stack.markedMapSlicePseudofunctor sY n).map i.op.toLoc).toFunctor.obj ξ)),
      Stack.arbitraryBaseStableMapHomologicalDegreeModelwiseAssignment
          Y sY n S ξ γ U i m = i.left ⁻¹' (loci γ : Set S.left)) :
    ∀ (γ : AlgebraicTopology.Singular.IntegralSingularHomology 2
        (AlgebraicGeometry.ComplexPoint (Over.mk sY)))
      (s : AlgebraicGeometry.ComplexPoint S),
      s.underlying ∈ (loci γ : Set S.left) →
        complexFiberClass (Over.mk sY) S n ξ s = γ := by
  intro γ s hs
  let U : Over (Spec (.of ℂ)) := Over.mk (𝟙 (Spec (.of ℂ)))
  let i : U ⟶ S := s
  let hU : IsAffine U.left := AlgebraicGeometry.isAffine_Spec _
  obtain ⟨m⟩ := (arbitraryBaseDescent Y sY n S ξ γ U i).1 hU
  let z : AlgebraicGeometry.ComplexPoint U := 𝟙 U
  have hEq := hLoc U i hU γ m
  have hz : i.left z.underlying = s.underlying := by
    rfl
  have hmem : z.underlying ∈
      Stack.arbitraryBaseStableMapHomologicalDegreeModelwiseAssignment
        Y sY n S ξ γ U i m := by
    rw [hEq]
    simpa [Set.mem_preimage, hz] using hs
  let t : AlgebraicGeometry.ComplexPoint m.T := z ≫ m.phi
  have hdegree : t.underlying ∈
      Stack.markedMapDegreeLocus Y sY n m.T m.finiteType.1 m.eta γ := by
    change z.underlying ∈ m.phi.left.base ⁻¹'
      Stack.markedMapDegreeLocus Y sY n m.T m.finiteType.1 m.eta γ at hmem
    change m.phi.left.base z.underlying ∈ _
    simpa [t] using hmem
  letI : LocallyOfFiniteType m.T.hom := m.finiteType.1
  have hclassModel := complexFiberClass_eq_of_mem_markedMapDegreeLocus
    (Over.mk sY) m.T n m.eta γ t hdegree
  calc
    complexFiberClass (Over.mk sY) S n ξ s =
        complexFiberClass (Over.mk sY) U n
          (((Stack.markedMapSlicePseudofunctor sY n).map i.op.toLoc).toFunctor.obj ξ) z := by
      simpa [z, i, U, Stack.markedMapSlicePseudofunctor] using
        (complexFiberClass_pullback (Over.mk sY) S U n i ξ z).symm
    _ = complexFiberClass (Over.mk sY) U n
          (((Stack.markedMapSlicePseudofunctor sY n).map m.phi.op.toLoc).toFunctor.obj m.eta) z :=
      (complexFiberClass_iso (Over.mk sY) U n m.theta z).symm
    _ = complexFiberClass (Over.mk sY) m.T n m.eta t :=
      by
        simpa [Stack.markedMapSlicePseudofunctor] using
          (complexFiberClass_pullback (Over.mk sY) m.T U n m.phi m.eta z)
    _ = γ := hclassModel

end HodgeAtoms
