module

public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.arbitrary_base_stable_map_homological_degree_modelwise_assignment
import all HodgeAtoms.Nodes.«def».stack_layer.users.concepts.arbitrary_base_stable_map_homological_degree_modelwise_assignment

public section

open CategoryTheory AlgebraicGeometry Opposite

namespace HodgeAtoms.Stack

/-- The modelwise assignment takes the inverse image of the degree locus along the
classifying morphism of the model. -/
theorem arbitraryBaseStableMapHomologicalDegreeModelwiseAssignment_def
    (Y : Scheme.{0}) (sY : Y ⟶ Spec (.of ℂ)) (n : ℕ)
    (S : Over (Spec (.of ℂ)))
    (ξ : (markedMapSlicePseudofunctor sY n).obj (LocallyDiscrete.mk (op S)))
    (γ : AlgebraicTopology.Singular.IntegralSingularHomology 2
      (AlgebraicGeometry.ComplexPoint (Over.mk sY)))
    (U : Over (Spec (.of ℂ))) (i : U ⟶ S)
    (m : FiniteTypeModelData sY n U
      (((markedMapSlicePseudofunctor sY n).map i.op.toLoc).toFunctor.obj ξ)) :
    arbitraryBaseStableMapHomologicalDegreeModelwiseAssignment Y sY n S ξ γ U i m =
      m.phi.left ⁻¹' markedMapDegreeLocus Y sY n m.T m.finiteType.1 m.eta γ := by
  rfl

end HodgeAtoms.Stack
