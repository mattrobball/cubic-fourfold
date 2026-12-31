module

public import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_cone_in_moving_bundle.pointed_torsor_translation
import all HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_cone_in_moving_bundle.pointed_torsor_translation

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open CartesianMonoidalCategory MonoidalCategory
open scoped MonObj

namespace HodgeAtoms.Stack

universe u

/-- Unfolding lemma for `sectionTranslate`: translating a section by `g` is
`lift g s ≫ γ[G.X, q.E]` for the action of `q`. -/
theorem sectionTranslate_eq {S : Scheme.{u}} (G : Grp (Over S))
    {U : Over S} (q : QuotientStackObj G.X (Over.mk (𝟙 S)) U)
    (g : U ⟶ G.X) (s : U ⟶ q.E) :
    letI := q.act
    sectionTranslate G q g s = lift g s ≫ γ[G.X, q.E] := by
  letI := q.act
  rfl

/-- Unfolding lemma for `pointedTorsorHomOfSections`: its underlying map is
`e₁.inv ≫ e₂.hom` for the two pointed trivializations. -/
theorem pointedTorsorHomOfSections_u {S : Scheme.{u}} (G : Grp (Over S))
    {U : Over S} (q₁ q₂ : QuotientStackObj G.X (Over.mk (𝟙 S)) U)
    (s₁ : U ⟶ q₁.E) (hs₁ : s₁ ≫ q₁.π = 𝟙 U)
    (s₂ : U ⟶ q₂.E) (hs₂ : s₂ ≫ q₂.π = 𝟙 U) :
    (pointedTorsorHomOfSections G q₁ q₂ s₁ hs₁ s₂ hs₂).u =
      (pointedTorsorTrivialization G q₁ s₁ hs₁).inv ≫
        (pointedTorsorTrivialization G q₂ s₂ hs₂).hom := by
  rfl

/-- Unfolding lemma for `pointedTorsorTranslation`: it is
`pointedTorsorHomOfSections` for the translated section. -/
theorem pointedTorsorTranslation_eq {S : Scheme.{u}} (G : Grp (Over S))
    {U : Over S} (q : QuotientStackObj G.X (Over.mk (𝟙 S)) U)
    (s : U ⟶ q.E) (hs : s ≫ q.π = 𝟙 U) (g : U ⟶ G.X) :
    pointedTorsorTranslation G q s hs g =
      pointedTorsorHomOfSections G q q s hs (sectionTranslate G q g s)
        (sectionTranslate_over G q g s hs) := by
  rfl

end HodgeAtoms.Stack
