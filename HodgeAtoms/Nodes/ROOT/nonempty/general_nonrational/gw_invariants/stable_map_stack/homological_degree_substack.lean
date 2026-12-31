module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.arbitrary_base_stable_map_homological_degree_modelwise_assignment

@[expose] public section

open CategoryTheory AlgebraicGeometry Opposite

namespace HodgeAtoms.Stack

/-- An auxiliary degree-`gamma` predicate on an object of the marked-map slice over an arbitrary
complex base with a natural number of markings. Every finite-type model of every base change
has its modelwise degree locus equal to the whole base. The complex base and universe zero come
from the singular homology of the target’s complex points. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack"]
def homologicalDegreeSubstackCondition
    (Y : Scheme.{0}) (sY : Y ⟶ Spec (.of ℂ)) (n : ℕ)
    (S : Over (Spec (.of ℂ)))
    (xi : (markedMapSlicePseudofunctor sY n).obj (LocallyDiscrete.mk (op S)))
    (gamma : AlgebraicTopology.Singular.IntegralSingularHomology 2
      (ComplexPoint (Over.mk sY))) : Prop :=
  ∀ (U : Over (Spec (.of ℂ))) (i : U ⟶ S)
    (m : FiniteTypeModelData sY n U
      (((markedMapSlicePseudofunctor sY n).map i.op.toLoc).toFunctor.obj xi)),
    arbitraryBaseStableMapHomologicalDegreeModelwiseAssignment
      Y sY n S xi gamma U i m = Set.univ

end HodgeAtoms.Stack
