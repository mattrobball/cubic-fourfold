module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».concept.gw.finite_type_homological_degree_open
import all HodgeAtoms.Nodes.«def».concept.gw.finite_type_homological_degree_open

public section

open AlgebraicGeometry CategoryTheory Opposite

namespace HodgeAtoms

/-- The underlying set of the degree-`γ` open is the degree-`γ` locus. -/
@[blueprint "coe_finite_type_homological_degree_open"]
theorem coe_finiteTypeHomologicalDegreeOpen
    (Y : Scheme.{0}) (sY : Y ⟶ Spec (.of ℂ)) (n : ℕ)
    (S : Over (Spec (.of ℂ))) [LocallyOfFiniteType S.hom]
    (ξ : (Stack.markedMapSlicePseudofunctor sY n).obj (LocallyDiscrete.mk (op S)))
    (γ : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (Over.mk sY))) :
    (finiteTypeHomologicalDegreeOpen Y sY n S ξ γ : Set S.left) =
      Stack.markedMapDegreeLocus Y sY n S inferInstance ξ γ := by
  rfl

end HodgeAtoms
