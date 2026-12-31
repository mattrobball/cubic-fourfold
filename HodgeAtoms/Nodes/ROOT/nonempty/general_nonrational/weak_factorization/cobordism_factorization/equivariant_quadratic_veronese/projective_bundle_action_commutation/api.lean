module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.equivariant_quadratic_veronese.projective_bundle_action_commutation
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.equivariant_quadratic_veronese.projective_bundle_action_commutation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.induced_projective_bundle_action_general

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
  CartesianMonoidalCategory
open scoped MonObj

namespace HodgeAtoms

/-- `ProjectiveBundleActionCommutation` holds exactly when the lifted action
on `P(E)` followed by `f` equals the pullback of `f` along the projection
`q : G ×_S X → X` followed by the lifted action on `P(F)`. -/
theorem ProjectiveBundleActionCommutation_iff {S : Scheme} {G : Over S} [GrpObj G]
    {X : Scheme} (p : X ⟶ S) [ModObj G (Over.mk p)] (E F : X.Modules)
    [E.IsQuasicoherent] [F.IsQuasicoherent]
    (L : CoherentLinearizationGeneral (G := G) p E)
    (M : CoherentLinearizationGeneral (G := G) p F)
    (f : E.projectiveBundle ⟶ F.projectiveBundle)
    (h : f ≫ F.projectiveBundleπ = E.projectiveBundleπ) :
    ProjectiveBundleActionCommutation p E F L M f h ↔
      inducedProjectiveBundleActionGeneral p E L ≫ f =
        pullback.map E.projectiveBundleπ ((Over.forget S).map (snd G (Over.mk p)))
          F.projectiveBundleπ ((Over.forget S).map (snd G (Over.mk p))) f (𝟙 _) (𝟙 _)
          (by simpa using h.symm) (by simp) ≫
          inducedProjectiveBundleActionGeneral p F M := by
  exact Iff.rfl

end HodgeAtoms
