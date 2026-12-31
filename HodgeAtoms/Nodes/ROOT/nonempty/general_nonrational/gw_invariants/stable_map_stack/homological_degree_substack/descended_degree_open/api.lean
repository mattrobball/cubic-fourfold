module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.descended_degree_open
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.descended_degree_open

public section

open CategoryTheory AlgebraicGeometry Opposite

namespace HodgeAtoms.Stack

/-- The descended degree open is the union of the images of the model opens on affine charts. -/
theorem markedMapDescendedDegreeOpen_def
    {Y : Scheme.{0}} (sY : Y ⟶ Spec (.of ℂ)) (n : ℕ)
    (S : Over (Spec (.of ℂ)))
    (ξ : (markedMapSlicePseudofunctor sY n).obj (LocallyDiscrete.mk (op S)))
    (γ : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (Over.mk sY))) :
    markedMapDescendedDegreeOpen sY n S ξ γ =
      ⨆ (U : S.left.Opens) (_ : IsAffineOpen U),
        let U₀ := Over.mk (U.ι ≫ S.hom)
        let i : U₀ ⟶ S := Over.homMk U.ι rfl
        ⨆ (m : FiniteTypeModelData sY n U₀
            (((markedMapSlicePseudofunctor sY n).map i.op.toLoc).toFunctor.obj ξ)),
          letI := m.finiteType.1
          U.ι ''ᵁ (m.phi.left ⁻¹ᵁ finiteTypeHomologicalDegreeOpen Y sY n m.T m.eta γ) := by
  rfl

end HodgeAtoms.Stack
