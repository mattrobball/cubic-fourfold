module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.CategoryTheory.Monoidal.Mod

public noncomputable section

open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

namespace HodgeAtoms.Stack

universe u

/-- For every test scheme over the base, every group element acts linearly on the coordinate
sections of the affine representation. -/
def EdidinGrahamLinearAction
    (S : Scheme) (G : Over S) [GrpObj G] (dimension : ℕ)
    (action : ModObj (M := G) (Over.mk ((AffineSpace (ULift (Fin dimension)) S) ↘ S))) : Prop :=
  ∀ (X : Over S) (g : X ⟶ G),
    letI := action
    ∃ L : (ULift.{u} (Fin dimension) → Γ(X.left, ⊤)) →ₗ[Γ(X.left, ⊤)]
        (ULift.{u} (Fin dimension) → Γ(X.left, ⊤)),
      ∀ v : X ⟶ Over.mk ((AffineSpace (ULift (Fin dimension)) S) ↘ S),
        let coords (w : X ⟶ Over.mk ((AffineSpace (ULift (Fin dimension)) S) ↘ S)) :=
          AffineSpace.homOverEquiv S ⟨w.left, ⟨w.w⟩⟩
        L (coords v) = coords (lift g v ≫
          γ[G, Over.mk ((AffineSpace (ULift (Fin dimension)) S) ↘ S)])

end HodgeAtoms.Stack
