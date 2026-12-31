module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.gw_stable_map_finite_type_model
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.marked_map_degree_locus

/-! # The modelwise degree-γ assignment for genus-zero marked maps over a complex scheme -/

@[expose] public section

open CategoryTheory AlgebraicGeometry Opposite

namespace HodgeAtoms.Stack

noncomputable section

/-- For a complex scheme `Y`, `n ≥ 0`, a complex scheme `S`, an object `ξ` over `S` of the
pseudofunctor of genus-zero `n`-marked maps to `Y`, and `γ` in `H₂(Y(ℂ), ℤ)`: the pre-descent
modelwise assignment sends a morphism `i : U ⟶ S` of complex schemes together with a finite-type
model `(T, η, φ, θ)` of `i^* ξ` to `U_γ := φ⁻¹(T_γ(η))`, where `T_γ(η)` is the degree-`γ` locus
of `η`. -/
@[blueprint "def.stack_layer.users.concepts.arbitrary_base_stable_map_homological_degree_modelwise_assignment"]
def arbitraryBaseStableMapHomologicalDegreeModelwiseAssignment
    (Y : Scheme.{0}) (sY : Y ⟶ Spec (.of ℂ)) (n : ℕ)
    (S : Over (Spec (.of ℂ)))
    (xi : (markedMapSlicePseudofunctor sY n).obj (LocallyDiscrete.mk (op S)))
    (gamma : AlgebraicTopology.Singular.IntegralSingularHomology 2
      (AlgebraicGeometry.ComplexPoint (Over.mk sY)))
    (U : Over (Spec (.of ℂ)))
    (i : U ⟶ S)
    (m : FiniteTypeModelData sY n U
      (((markedMapSlicePseudofunctor sY n).map i.op.toLoc).toFunctor.obj xi)) :
    Set U.left :=
  m.phi.left.base ⁻¹' (markedMapDegreeLocus Y sY n m.T m.finiteType.1 m.eta gamma)

end

end HodgeAtoms.Stack
