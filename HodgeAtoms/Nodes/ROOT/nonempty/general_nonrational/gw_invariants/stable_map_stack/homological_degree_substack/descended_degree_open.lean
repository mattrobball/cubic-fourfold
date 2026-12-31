module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».concept.gw.finite_type_homological_degree_open
public import Mathlib.AlgebraicGeometry.AffineScheme
public import HodgeAtoms.Nodes.def.stack_layer.users.concepts.gw_stable_map_finite_type_model

@[expose] public section

open CategoryTheory AlgebraicGeometry Opposite

namespace HodgeAtoms.Stack

/-- The degree open on an arbitrary complex base is obtained by taking the union of
the modelwise degree opens on affine charts. -/
@[blueprint "marked_map_descended_degree_open"]
noncomputable def markedMapDescendedDegreeOpen
    {Y : Scheme.{0}} (sY : Y ⟶ Spec (.of ℂ)) (n : ℕ)
    (S : Over (Spec (.of ℂ)))
    (ξ : (markedMapSlicePseudofunctor sY n).obj (LocallyDiscrete.mk (op S)))
    (γ : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (Over.mk sY))) :
    S.left.Opens :=
  ⨆ (U : S.left.Opens) (_ : IsAffineOpen U),
    let U₀ := Over.mk (U.ι ≫ S.hom)
    let i : U₀ ⟶ S := Over.homMk U.ι rfl
    ⨆ (m : FiniteTypeModelData sY n U₀
        (((markedMapSlicePseudofunctor sY n).map i.op.toLoc).toFunctor.obj ξ)),
      letI := m.finiteType.1
      U.ι ''ᵁ (m.phi.left ⁻¹ᵁ finiteTypeHomologicalDegreeOpen Y sY n m.T m.eta γ)

end HodgeAtoms.Stack
