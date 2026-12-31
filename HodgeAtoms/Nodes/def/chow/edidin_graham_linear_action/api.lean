module

public import HodgeAtoms.Nodes.«def».chow.edidin_graham_linear_action
import all HodgeAtoms.Nodes.«def».chow.edidin_graham_linear_action

public section

open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

namespace HodgeAtoms.Stack

universe u

/-- The action is linear exactly when each test point of the group acts on affine coordinates
by a linear map over the global sections of the test scheme. -/
theorem EdidinGrahamLinearAction.iff_exists_linearMap
    {S : Scheme.{u}} {G : Over S} [GrpObj G] {dimension : ℕ}
    {action : ModObj (M := G) (Over.mk ((AffineSpace (ULift (Fin dimension)) S) ↘ S))} :
    EdidinGrahamLinearAction S G dimension action ↔
      ∀ (X : Over S) (g : X ⟶ G),
        letI := action
        ∃ L : (ULift.{u} (Fin dimension) → Γ(X.left, ⊤)) →ₗ[Γ(X.left, ⊤)]
            (ULift.{u} (Fin dimension) → Γ(X.left, ⊤)),
          ∀ v : X ⟶ Over.mk ((AffineSpace (ULift (Fin dimension)) S) ↘ S),
            let coords (w : X ⟶ Over.mk ((AffineSpace (ULift (Fin dimension)) S) ↘ S)) :=
              AffineSpace.homOverEquiv S ⟨w.left, ⟨w.w⟩⟩
            L (coords v) = coords (lift g v ≫
              γ[G, Over.mk ((AffineSpace (ULift (Fin dimension)) S) ↘ S)]) := by
  rfl

end HodgeAtoms.Stack
