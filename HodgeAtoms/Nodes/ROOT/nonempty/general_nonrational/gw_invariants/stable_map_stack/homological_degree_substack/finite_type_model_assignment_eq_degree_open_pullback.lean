module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».concept.gw.finite_type_homological_degree_open
public import Hironaka.Scheme.ProjectiveBundle.Defs
public import HodgeAtoms.Nodes.def.stack_layer.users.concepts.arbitrary_base_stable_map_homological_degree_modelwise_assignment
import HodgeAtoms.Nodes.«def».concept.gw.finite_type_degree_locus_base_change
import HodgeAtoms.Nodes.«def».concept.gw.finite_type_degree_locus_iso
import HodgeAtoms.Nodes.«def».concept.gw.finite_type_homological_degree_open.api.coe
import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.arbitrary_base_stable_map_homological_degree_modelwise_assignment.api
@[expose] public section

open AlgebraicGeometry CategoryTheory Opposite

namespace HodgeAtoms

/-- A finite-type model over an affine open has the degree locus induced from the finite-type
open on the whole quasi-compact locally finite-type base. -/
@[blueprint "finite_type_model_assignment_eq_degree_open_pullback"]
theorem finiteTypeModelAssignment_eq_degreeOpenPullback
    (Y : Scheme.{0}) (sY : Y ⟶ Spec (.of ℂ))
    (n : ℕ)
    (S : Over (Spec (.of ℂ))) [LocallyOfFiniteType S.hom] [QuasiCompact S.hom]
    (ξ : (Stack.markedMapSlicePseudofunctor sY n).obj (LocallyDiscrete.mk (op S)))
    (U : Over (Spec (.of ℂ))) (i : U ⟶ S) [IsAffine U.left] [IsOpenImmersion i.left]
    (γ : AlgebraicTopology.Singular.IntegralSingularHomology 2
      (AlgebraicGeometry.ComplexPoint (Over.mk sY)))
    (m : Stack.FiniteTypeModelData sY n U
      (((Stack.markedMapSlicePseudofunctor sY n).map i.op.toLoc).toFunctor.obj ξ)) :
    Stack.arbitraryBaseStableMapHomologicalDegreeModelwiseAssignment
        Y sY n S ξ γ U i m =
      i.left ⁻¹' (finiteTypeHomologicalDegreeOpen Y sY n S ξ γ : Set S.left) := by
  have : LocallyOfFiniteType U.hom := by
    rw [← Over.w i]
    infer_instance
  have : LocallyOfFiniteType m.T.hom := m.finiteType.1
  have : QuasiCompact m.T.hom := m.finiteType.2
  have heq := finiteTypeHomologicalDegreeOpen_eq_of_iso Y sY n U m.theta γ
  rw [(finiteTypeHomologicalDegreeOpen_pullback Y sY n m.T U m.phi m.eta γ).1,
      (finiteTypeHomologicalDegreeOpen_pullback Y sY n S U i ξ γ).1] at heq
  rw [Stack.arbitraryBaseStableMapHomologicalDegreeModelwiseAssignment_def,
      ← coe_finiteTypeHomologicalDegreeOpen Y sY n m.T m.eta γ]
  exact congrArg (fun V : U.left.Opens => (V : Set U.left)) heq

end HodgeAtoms
