module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
import StacksFrontier.AlgebraicGeometry.PseudoCoherent.PushforwardClosedImmersion

public section

open CategoryTheory CategoryTheory.Limits

universe u₁ v₁ w₁ u₂ v₂ w₂ w₃

namespace HodgeAtoms

/-- Deriving an exact functor into one localization of the target, then transporting along the
derived identity into a second localization of the same category, agrees with deriving the functor
directly into that second localization. The two `HasDerivedCategory` arguments on `C₂` are passed
explicitly, so the comparison stays meaningful when those localizations differ only by the chosen
derived category. -/
@[blueprint "map_derived_category_right_unitor_transport"]
noncomputable def mapDerivedCategoryRightUnitorTransport
    {C₁ : Type u₁} [Category.{v₁} C₁] [Abelian C₁] [h₁ : HasDerivedCategory.{w₁} C₁]
    {C₂ : Type u₂} [Category.{v₂} C₂] [Abelian C₂]
    (h₂ : HasDerivedCategory.{w₂} C₂) (h₃ : HasDerivedCategory.{w₃} C₂)
    (F : C₁ ⥤ C₂) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F] :
    @Functor.mapDerivedCategory C₁ _ _ h₁ C₂ _ _ h₂ F _ _ _ ⋙
      @Functor.mapDerivedCategory C₂ _ _ h₂ C₂ _ _ h₃ (𝟭 C₂) _ _ _ ≅
      @Functor.mapDerivedCategory C₁ _ _ h₁ C₂ _ _ h₃ F _ _ _ :=
  @Stacks.CategoryTheory.Functor.mapDerivedCategoryCompIsoOfCompIso
    C₁ _ _ h₁ C₂ _ _ h₂ C₂ _ _ h₃
    F _ _ _ (𝟭 C₂) _ _ _ F _ _ _
    (Functor.rightUnitor F)

end HodgeAtoms
