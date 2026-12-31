module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import StacksFrontier.AlgebraicGeometry.Smooth.InfinitesimalLifting
public import StacksFrontier.AlgebraicGeometry.Morphisms.Smooth.AtPoint

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- If a morphism `q` is a base change of a locally finite type morphism `g` out of a locally
Noetherian scheme `Z`, and every compatible lifting problem for `g` over a small extension of
Artinian local rings has a solution over `Z`, then `q` is smooth. -/
theorem smooth_of_isPullback_of_lifts_small_extension
    {X Y S Z : Scheme.{u}} {p : X ⟶ Y} {q : X ⟶ S} {g : Y ⟶ Z} {i : S ⟶ Z}
    (hsq : IsPullback p q g i)
    [IsLocallyNoetherian Z] [LocallyOfFiniteType g]
    (hlift : ∀ ⦃B' B : CommRingCat.{u}⦄ (φ : B' ⟶ B),
      Stacks.InfinitesimalLifting.IsSmallExtension φ →
      ∀ (α : Spec B ⟶ Y) (β : Spec B' ⟶ Z),
        α ≫ g = Spec.map φ ≫ β →
        ∃ γ : Spec B' ⟶ Y, Spec.map φ ≫ γ = α ∧ γ ≫ g = β) :
    Smooth q := by
  have hg : Smooth g := by
    refine Stacks.InfinitesimalLifting.smooth_of_forall_smoothAt g (fun x => ?_)
    have hsmall : Stacks.InfinitesimalLifting.LiftsAgainstSmallExtension g x := by
      intro B' B φ hφ _ α β hcomm _
      exact hlift φ hφ α β hcomm
    exact ((Stacks.InfinitesimalLifting.infinitesimal_lifting_criterion_for_smoothness
      g x).out 3 1).mp hsmall
  exact MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @Smooth) hsq hg

end HodgeAtoms.Stack
