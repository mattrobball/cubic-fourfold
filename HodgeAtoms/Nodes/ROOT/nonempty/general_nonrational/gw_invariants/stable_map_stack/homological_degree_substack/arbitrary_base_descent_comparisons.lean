module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.complex_fiber_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack
public import HodgeAtoms.Nodes.«def».concept.gw.finite_type_homological_degree_open
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.arbitrary_base_comparisons_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.arbitrary_base_comparisons_finite_type
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.arbitrary_base_comparisons_constant_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.arbitrary_base_comparisons_fiber_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.arbitrary_base_comparisons_substack
public import Hironaka.Scheme.ProjectiveBundle.Defs
@[expose] public section

open AlgebraicGeometry CategoryTheory Opposite

namespace HodgeAtoms

/-- For an integral connected `Y` smooth and projective over `ℂ`, a natural number of markings,
and a genus-zero marked map `ξ` over a complex scheme `S`, compatible glued degree loci are
invariant under isomorphism, recover the finite-type degree opens, characterize constant
complex-fiber class on locally finite-type bases, and characterize the degree substack. The
indices are classes in integral `H₂(Y(ℂ), ℤ)`. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.arbitrary_base_descent_comparisons"]
theorem arbitraryBaseDescentComparisons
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
    (∀ (ξ' : (Stack.markedMapSlicePseudofunctor sY n).obj (LocallyDiscrete.mk (op S)))
      (hIso : Nonempty (ξ ≅ ξ'))
      (loci' : AlgebraicTopology.Singular.IntegralSingularHomology 2
        (AlgebraicGeometry.ComplexPoint (Over.mk sY)) → S.left.Opens)
      (hLoc' : ∀ (U : Over (Spec (.of ℂ))) (i : U ⟶ S) (hU : IsAffine U.left)
        (γ : AlgebraicTopology.Singular.IntegralSingularHomology 2
          (AlgebraicGeometry.ComplexPoint (Over.mk sY)))
        (m : Stack.FiniteTypeModelData sY n U
          (((Stack.markedMapSlicePseudofunctor sY n).map i.op.toLoc).toFunctor.obj ξ')),
        Stack.arbitraryBaseStableMapHomologicalDegreeModelwiseAssignment
            Y sY n S ξ' γ U i m = i.left ⁻¹' (loci' γ : Set S.left)),
      loci = loci') ∧
    (∀ [LocallyOfFiniteType S.hom] [QuasiCompact S.hom]
      (γ : AlgebraicTopology.Singular.IntegralSingularHomology 2
        (AlgebraicGeometry.ComplexPoint (Over.mk sY))),
      loci γ = finiteTypeHomologicalDegreeOpen Y sY n S ξ γ) ∧
    (∀ [LocallyOfFiniteType S.hom]
      (β : AlgebraicTopology.Singular.IntegralSingularHomology 2
        (AlgebraicGeometry.ComplexPoint (Over.mk sY))),
      (loci β = ⊤) ↔
        ∀ s : AlgebraicGeometry.ComplexPoint S,
          complexFiberClass (Over.mk sY) S n ξ s = β) ∧
    (∀ (γ : AlgebraicTopology.Singular.IntegralSingularHomology 2
        (AlgebraicGeometry.ComplexPoint (Over.mk sY)))
      (s : AlgebraicGeometry.ComplexPoint S),
      s.underlying ∈ (loci γ : Set S.left) →
        complexFiberClass (Over.mk sY) S n ξ s = γ) ∧
    (∀ (β : AlgebraicTopology.Singular.IntegralSingularHomology 2
        (AlgebraicGeometry.ComplexPoint (Over.mk sY))),
      Stack.homologicalDegreeSubstackCondition Y sY n S ξ β ↔ loci β = ⊤) := by
  exact ⟨arbitraryBaseDescentComparisonsIso Y sY n S ξ loci hLoc,
    arbitraryBaseDescentComparisonsFiniteType Y sY n S ξ loci hLoc,
    arbitraryBaseDescentComparisonsConstantClass Y sY n S ξ loci hLoc,
    arbitraryBaseDescentComparisonsFiberClass Y sY n S ξ loci hLoc,
    arbitraryBaseDescentComparisonsSubstack Y sY n S ξ loci hLoc⟩

end HodgeAtoms
