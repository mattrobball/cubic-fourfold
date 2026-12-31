module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.additive_quotient_pushforward
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.additive_quotient_pushforward_public.existsAdditiveQuotientPushforward

public section

open CategoryTheory

universe u v w

namespace HodgeAtoms.Stack

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
  [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
  [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]

/-- The additive quotient pushforward of an arrow-category morphism. -/
noncomputable def additiveQuotientPushforward {d e : Arrow (Sheaf J AddCommGrpCat.{w})}
    (sq : d ⟶ e) : (PicardStackDiagram.ofArrow J d).Hom (PicardStackDiagram.ofArrow J e)
      (quotientPicardRestriction J d) (quotientPicardRestriction J e) :=
  Classical.choose (existsAdditiveQuotientPushforward J sq)

theorem additiveQuotientPushforward_spec {d e : Arrow (Sheaf J AddCommGrpCat.{w})}
    (sq : d ⟶ e) : IsAdditiveQuotientPushforward J sq (additiveQuotientPushforward J sq) :=
  Classical.choose_spec (existsAdditiveQuotientPushforward J sq)

/-- The additive quotient pushforward predicate determines the morphism uniquely. -/
theorem additiveQuotientPushforward_unique {d e : Arrow (Sheaf J AddCommGrpCat.{w})}
    {sq : d ⟶ e}
    {g₁ g₂ : (PicardStackDiagram.ofArrow J d).Hom (PicardStackDiagram.ofArrow J e)
      (quotientPicardRestriction J d) (quotientPicardRestriction J e)}
    (h₁ : IsAdditiveQuotientPushforward J sq g₁)
    (h₂ : IsAdditiveQuotientPushforward J sq g₂) : g₁ = g₂ := by
  obtain ⟨t₁, b₁, n₁⟩ := g₁
  obtain ⟨t₂, b₂, n₂⟩ := g₂
  obtain ⟨ht₁, hb₁⟩ := h₁
  obtain ⟨ht₂, hb₂⟩ := h₂
  have ht : t₁ = t₂ := ht₁.trans ht₂.symm
  subst ht
  congr 1
  funext U
  exact eq_of_heq ((hb₁ U).trans (hb₂ U).symm)

end HodgeAtoms.Stack
