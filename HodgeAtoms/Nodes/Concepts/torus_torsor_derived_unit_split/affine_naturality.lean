module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
import StacksFrontier.AlgebraicGeometry.Morphisms.Flat.FaithfullyFlatSections

public section

open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.Obj

namespace HodgeAtoms.Stack

universe u

/-- Compare descended projectors on global functions after the faithfully
flat pullback on the source of a change of charts. -/
theorem affineTorsorRetraction_naturality {U V W X : Scheme.{u}}
    (π : W ⟶ U) (π' : X ⟶ V) [Flat π] [Surjective π]
    (f : W ⟶ X) (k : U ⟶ V) (h : f ≫ π' = π ≫ k)
    (ρ : Γ(W, ⊤) →+ Γ(U, ⊤)) (ρ' : Γ(X, ⊤) →+ Γ(V, ⊤))
    (w : Γ(W, ⊤) → Γ(W, ⊤)) (w' : Γ(X, ⊤) → Γ(X, ⊤))
    (hw : ∀ a, π.appTop.hom (ρ a) = w a)
    (hw' : ∀ a, π'.appTop.hom (ρ' a) = w' a)
    (hn : ∀ a, f.appTop.hom (w' a) = w (f.appTop.hom a)) (a : Γ(X, ⊤)) :
    k.appTop.hom (ρ' a) = ρ (f.appTop.hom a) := by
  apply Stacks.AlgebraicGeometry.Scheme.Hom.appTop_injective_of_flat_of_surjective π
  have hs : k.appTop ≫ π.appTop = π'.appTop ≫ f.appTop := by
    rw [← Scheme.Hom.comp_appTop, ← Scheme.Hom.comp_appTop, h]
  exact (congrArg (fun p : Γ(V, ⊤) ⟶ Γ(W, ⊤) => p.hom (ρ' a)) hs).trans
    ((congrArg f.appTop.hom (hw' a)).trans ((hn a).trans (hw _).symm))

end HodgeAtoms.Stack
