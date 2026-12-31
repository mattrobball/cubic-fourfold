module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_obstruction_theory
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.roof_square.cotangent
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence

public import Mathlib.CategoryTheory.Triangulated.Functor
public section

open CategoryTheory Limits Pretriangulated AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
local notation "St" => StackInGroupoids.toSchPseudofunctor

/-- A gluing square over a map of prestable bases induces a comparison
on shifted source cotangents. Both the relative boundary and the absolute
cotangent square use the given descent morphisms. -/
theorem bigJFixed_source_restriction
    {B₁ B₂ : Scheme.{0}} {X₁ X₂ C₁ C₂ : StackInGroupoids.{0}}
    (hX₁ : IsDeligneMumford X₁) (hX₂ : IsDeligneMumford X₂)
    (hC₁ : IsAlgebraicStack C₁) (hC₂ : IsAlgebraicStack C₂)
    (hB₁ : IsAlgebraicStack (schemeStack B₁)) (hB₂ : IsAlgebraicStack (schemeStack B₂))
    (g₁ : St X₁ ⟶ St C₁) (g₂ : St X₂ ⟶ St C₂)
    (h₁ : St C₁ ⟶ St (schemeStack B₁)) (h₂ : St C₂ ⟶ St (schemeStack B₂))
    (τ : St X₂ ⟶ St X₁) (i : St C₂ ⟶ St C₁) (j : St (schemeStack B₂) ⟶ St (schemeStack B₁))
    (hi : i ≫ h₁ ≅ h₂ ≫ j)
    (e : τ ≫ g₁ ≅ g₂ ≫ i) (t : τ ≫ (g₁ ≫ h₁) ≅ (g₂ ≫ h₂) ≫ j)
    (F₁ : RelativeDmCotangentPresentation (g₁ ≫ h₁))
    (F₂ : RelativeDmCotangentPresentation (g₂ ≫ h₂))
    (G₁ : RelativeDmCotangentPresentation g₁) (G₂ : RelativeDmCotangentPresentation g₂)
    (T₁ : StackCotangentTransitivityForComposite g₁ h₁ hX₁ hC₁ hB₁ G₁ F₁)
    (T₂ : StackCotangentTransitivityForComposite g₂ h₂ hX₂ hC₂ hB₂ G₂ F₂)
    [Functor.CommShift (dmStackDerivedPullback τ hX₁ hX₂) ℤ]
    [Functor.IsTriangulated (dmStackDerivedPullback τ hX₁ hX₂)] :
    let F := dmStackDerivedPullback τ hX₁ hX₂
    let v := (RelativeDmCotangentDescent hX₁ hX₂ hC₁ hC₂ g₁ g₂ τ i e G₁ G₂).val
    let w := (RelativeDmCotangentDescent hX₁ hX₂ hB₁ hB₂ _ _ τ j t F₁ F₂).val
    ∃ r : F.obj (T₁.pullback⟦(1 : ℤ)⟧) ⟶ T₂.pullback⟦(1 : ℤ)⟧,
      F.map T₁.transitivity ≫ r = v ≫ T₂.transitivity ∧
      F.map T₁.middle ≫ (F.commShiftIso 1).hom.app _ ≫ w⟦(1 : ℤ)⟧' = r ≫ T₂.middle := by
  intro F v w
  let a := relativeDmCotangentChangeBaseMap h₁ _ T₁.chartComparison hX₁ hC₁ hB₁
  let b := relativeDmCotangentChangeBaseMap h₂ _ T₂.chartComparison hX₂ hC₂ hB₂
  have hv : F.map a ≫ v = w ≫ b :=
    relativeDmCotangentChangeBaseMap_baseChange_square hX₁ hX₂ hC₁ hC₂ hB₁ hB₂
      _ _ g₁ g₂ h₁ h₂ _ _ τ i j hi e t F₁ F₂ G₁ G₂ T₁.chartComparison T₂.chartComparison
  let z := (F.commShiftIso 1).hom.app _ ≫ w⟦(1 : ℤ)⟧'
  have hz : (F.map T₁.boundary ≫ (F.commShiftIso 1).hom.app _) ≫ v⟦(1 : ℤ)⟧' =
      z ≫ T₂.boundary := by
    rw [T₁.boundary_eq, T₂.boundary_eq]
    change (F.map (-a⟦(1 : ℤ)⟧') ≫ _) ≫ _ = (_ ≫ w⟦(1 : ℤ)⟧') ≫ (-b⟦(1 : ℤ)⟧')
    have nat : F.map (a⟦(1 : ℤ)⟧') ≫ (F.commShiftIso 1).hom.app _ =
        (F.commShiftIso 1).hom.app _ ≫ (F.map a)⟦(1 : ℤ)⟧' := by          simpa only [Functor.comp_map] using (F.commShiftIso 1).hom.naturality a
    rw [F.map_neg, Preadditive.neg_comp, Preadditive.neg_comp, Preadditive.comp_neg, nat,
      Category.assoc, ← Functor.map_comp, hv, Functor.map_comp, Category.assoc]
  exact complete_distinguished_triangle_morphism₂ _ _ (F.map_distinguished _ T₁.distinguished)
    T₂.distinguished v z hz

end HodgeAtoms.Stack
