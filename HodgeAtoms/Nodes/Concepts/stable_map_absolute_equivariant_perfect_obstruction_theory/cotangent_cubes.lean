module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.virtual_class_equivalence_transport.relative_theory_base_change_helpers

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

local notation "St" Z:max => StackInGroupoids.toSchPseudofunctor Z

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
attribute [local irreducible] instCategoryDerivedCategory

/-- Two comparison cubes for the same square intertwine its base-changed
cotangent arrows when the projection and action maps agree after descent. -/
theorem relativeDmCotangentDescent_intertwine
    {M₁ M₂ B₁ B₂ C₁ C₂ U₁ U₂ : StackInGroupoids.{0}}
    (hM₁ : IsDeligneMumford M₁) (hM₂ : IsDeligneMumford M₂)
    (hU₁ : IsDeligneMumford U₁) (hU₂ : IsDeligneMumford U₂)
    (hB₁ : IsAlgebraicStack B₁) (hB₂ : IsAlgebraicStack B₂)
    (hC₁ : IsAlgebraicStack C₁) (hC₂ : IsAlgebraicStack C₂)
    (p₁ : St M₁ ⟶ St B₁) (p₂ : St M₂ ⟶ St B₂)
    (q₁ : St C₁ ⟶ St B₁) (q₂ : St C₂ ⟶ St B₂)
    (π₁ : St U₁ ⟶ St M₁) (ρ₁ : St U₁ ⟶ St C₁) (π₂ : St U₂ ⟶ St M₂) (ρ₂ : St U₂ ⟶ St C₂)
    (e₁ : π₁ ≫ p₁ ≅ ρ₁ ≫ q₁) (e₂ : π₂ ≫ p₂ ≅ ρ₂ ≫ q₂)
    (τ₀ : St M₂ ⟶ St M₁) (i₀ : St B₂ ⟶ St B₁) (iC₀ : St C₂ ⟶ St C₁) (θ₀ : St U₂ ⟶ St U₁)
    (c₀ : τ₀ ≫ p₁ ≅ p₂ ≫ i₀) (eC₀ : iC₀ ≫ q₁ ≅ q₂ ≫ i₀)
    (cell₀ : θ₀ ≫ π₁ ≅ π₂ ≫ τ₀) (eρ₀ : θ₀ ≫ ρ₁ ≅ ρ₂ ≫ iC₀)
    (hpt₀ : ∀ T x,
      (p₁.app T).toFunctor.map ((cell₀.hom.as.app T).toNatTrans.app x) ≫
          (c₀.hom.as.app T).toNatTrans.app ((π₂.app T).toFunctor.obj x) ≫
          (i₀.app T).toFunctor.map ((e₂.hom.as.app T).toNatTrans.app x) =
        (e₁.hom.as.app T).toNatTrans.app ((θ₀.app T).toFunctor.obj x) ≫
          (q₁.app T).toFunctor.map ((eρ₀.hom.as.app T).toNatTrans.app x) ≫
          (eC₀.hom.as.app T).toNatTrans.app ((ρ₂.app T).toFunctor.obj x))
    (τ₁ : St M₂ ⟶ St M₁) (i₁ : St B₂ ⟶ St B₁) (iC₁ : St C₂ ⟶ St C₁) (θ₁ : St U₂ ⟶ St U₁)
    (c₁ : τ₁ ≫ p₁ ≅ p₂ ≫ i₁) (eC₁ : iC₁ ≫ q₁ ≅ q₂ ≫ i₁)
    (cell₁ : θ₁ ≫ π₁ ≅ π₂ ≫ τ₁) (eρ₁ : θ₁ ≫ ρ₁ ≅ ρ₂ ≫ iC₁)
    (hpt₁ : ∀ T x,
      (p₁.app T).toFunctor.map ((cell₁.hom.as.app T).toNatTrans.app x) ≫
          (c₁.hom.as.app T).toNatTrans.app ((π₂.app T).toFunctor.obj x) ≫
          (i₁.app T).toFunctor.map ((e₂.hom.as.app T).toNatTrans.app x) =
        (e₁.hom.as.app T).toNatTrans.app ((θ₁.app T).toFunctor.obj x) ≫
          (q₁.app T).toFunctor.map ((eρ₁.hom.as.app T).toNatTrans.app x) ≫
          (eC₁.hom.as.app T).toNatTrans.app ((ρ₂.app T).toFunctor.obj x))
    (P₁ : RelativeDmCotangentPresentation p₁) (P₂ : RelativeDmCotangentPresentation p₂)
    (R₁ : RelativeDmCotangentPresentation ρ₁) (R₂ : RelativeDmCotangentPresentation ρ₂)
    (m : (dmStackDerivedPullback τ₀ hM₁ hM₂).obj (P₁.cotangentObject hM₁ hB₁) ≅
      (dmStackDerivedPullback τ₁ hM₁ hM₂).obj (P₁.cotangentObject hM₁ hB₁))
    (l : (dmStackDerivedPullback θ₀ hU₁ hU₂).obj (R₁.cotangentObject hU₁ hC₁) ≅
      (dmStackDerivedPullback θ₁ hU₁ hU₂).obj (R₁.cotangentObject hU₁ hC₁))
    (hm : m.hom ≫ (RelativeDmCotangentDescent hM₁ hM₂ hB₁ hB₂ p₁ p₂ τ₁ i₁ c₁ P₁ P₂).val =
      (RelativeDmCotangentDescent hM₁ hM₂ hB₁ hB₂ p₁ p₂ τ₀ i₀ c₀ P₁ P₂).val)
    (hl : l.hom ≫ (RelativeDmCotangentDescent hU₁ hU₂ hC₁ hC₂ ρ₁ ρ₂ θ₁ iC₁ eρ₁ R₁ R₂).val =
      (RelativeDmCotangentDescent hU₁ hU₂ hC₁ hC₂ ρ₁ ρ₂ θ₀ iC₀ eρ₀ R₁ R₂).val)
    [Mono (RelativeDmCotangentDescent hU₁ hU₂ hC₁ hC₂ ρ₁ ρ₂ θ₁ iC₁ eρ₁ R₁ R₂).val] :
    (dmStackDerivedPullback π₂ hM₂ hU₂).map m.hom ≫
      (((dmDerivedPullbackCompIso τ₁ π₂ hM₁ hM₂ hU₂).symm ≪≫
          (dmEtaleDerivedTwoMorphism hM₁ hU₂ cell₁).symm ≪≫
            dmDerivedPullbackCompIso π₁ θ₁ hM₁ hU₁ hU₂).hom.app (P₁.cotangentObject hM₁ hB₁) ≫
        (dmStackDerivedPullback θ₁ hU₁ hU₂).map
          (RelativeDmCotangentDescent hM₁ hU₁ hB₁ hC₁ p₁ ρ₁ π₁ q₁ e₁ P₁ R₁).val) =
      (((dmDerivedPullbackCompIso τ₀ π₂ hM₁ hM₂ hU₂).symm ≪≫
          (dmEtaleDerivedTwoMorphism hM₁ hU₂ cell₀).symm ≪≫
            dmDerivedPullbackCompIso π₁ θ₀ hM₁ hU₁ hU₂).hom.app (P₁.cotangentObject hM₁ hB₁) ≫
        (dmStackDerivedPullback θ₀ hU₁ hU₂).map
          (RelativeDmCotangentDescent hM₁ hU₁ hB₁ hC₁ p₁ ρ₁ π₁ q₁ e₁ P₁ R₁).val) ≫ l.hom := by
  have H₀ := relativeDmCotangentDescent_cube_pullback hM₁ hM₂ hU₁ hU₂ hB₁ hB₂ hC₁ hC₂
    p₁ p₂ q₁ q₂ π₁ ρ₁ π₂ ρ₂ e₁ e₂ τ₀ i₀ iC₀ θ₀ c₀ eC₀ cell₀ eρ₀ hpt₀ P₁ P₂ R₁ R₂
  have H₁ := relativeDmCotangentDescent_cube_pullback hM₁ hM₂ hU₁ hU₂ hB₁ hB₂ hC₁ hC₂
    p₁ p₂ q₁ q₂ π₁ ρ₁ π₂ ρ₂ e₁ e₂ τ₁ i₁ iC₁ θ₁ c₁ eC₁ cell₁ eρ₁ hpt₁ P₁ P₂ R₁ R₂
  apply (cancel_mono (RelativeDmCotangentDescent hU₁ hU₂ hC₁ hC₂ ρ₁ ρ₂ θ₁ iC₁ eρ₁ R₁ R₂).val).mp
  rw [Category.assoc, ← H₁, Category.assoc _ l.hom, hl, ← H₀, ← Category.assoc, ← Functor.map_comp, hm]

end HodgeAtoms.Stack
