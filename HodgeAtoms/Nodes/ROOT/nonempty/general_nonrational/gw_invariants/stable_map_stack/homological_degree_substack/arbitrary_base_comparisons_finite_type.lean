module
public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.arbitrary_base_descent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.finite_type_model_assignment_eq_degree_open_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.opens_eq_of_affine_open_pullbacks
public import HodgeAtoms.Nodes.«def».concept.gw.finite_type_homological_degree_open
public import Hironaka.Scheme.ProjectiveBundle.Defs
public import HodgeAtoms.Nodes.def.stack_layer.users.concepts.arbitrary_base_stable_map_homological_degree_modelwise_assignment
@[expose] public section

open AlgebraicGeometry CategoryTheory Opposite

namespace HodgeAtoms

/-- On a finite-type base the glued degree loci recover the finite-type degree opens. -/
@[blueprint "arbitrary_base_comparisons_finite_type"]
theorem arbitraryBaseDescentComparisonsFiniteType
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
    ∀ [LocallyOfFiniteType S.hom] [QuasiCompact S.hom]
      (γ : AlgebraicTopology.Singular.IntegralSingularHomology 2
        (AlgebraicGeometry.ComplexPoint (Over.mk sY))),
      loci γ = finiteTypeHomologicalDegreeOpen Y sY n S ξ γ := by
  intro hS hqc γ
  apply opens_eq_of_affine_open_pullbacks S.left (loci γ)
    (finiteTypeHomologicalDegreeOpen Y sY n S ξ γ)
  intro U i hU hOpen
  let V : Over (Spec (.of ℂ)) := Over.mk (i ≫ S.hom)
  let j : V ⟶ S := Over.homMk i
  have hV : IsAffine V.left := by
    change IsAffine U
    exact hU
  letI : IsAffine V.left := hV
  letI : IsOpenImmersion j.left := by
    change IsOpenImmersion i
    exact hOpen
  obtain ⟨m⟩ := (arbitraryBaseDescent Y sY n S ξ γ V j).1 hV
  calc
    i ⁻¹' (loci γ : Set S.left) =
        Stack.arbitraryBaseStableMapHomologicalDegreeModelwiseAssignment
          Y sY n S ξ γ V j m := by
            change j.left ⁻¹' (loci γ : Set S.left) = _
            exact (hLoc V j hV γ m).symm
    _ = i ⁻¹' (finiteTypeHomologicalDegreeOpen Y sY n S ξ γ : Set S.left) :=
      finiteTypeModelAssignment_eq_degreeOpenPullback Y sY n S ξ V j γ m

end HodgeAtoms
