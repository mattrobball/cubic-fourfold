module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.scalar_picard_localization
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_map_assignment
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.additive_quotient_pushforward
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.additive_quotient_pushforward.choice
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.picard_restriction_of_roofs.isIsomorphic_laws

@[expose] public noncomputable section

universe u v w ux vx ud vd

open CategoryTheory Opposite

namespace HodgeAtoms.Stack

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
variable [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
  [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]

/-- In a derived Picard assignment the chain maps are the additive quotient
pushforwards, hence they do not depend on the assignment. -/
theorem IsDerivedPicardAssignment.chain_eq {X : Type ux} {D : Type ud}
    [Category.{vx} X] [Category.{vd} D]
    {trunc : X ⥤ Arrow (Sheaf J AddCommGrpCat.{w})} {Q : X ⥤ D}
    {H : X → PicardStackDiagram Cᵒᵖ} {h : ∀ K, (H K).Transition}
    {map₁ : PicardStackDiagram.LocalizedMaps H h Q.obj}
    {chain₁ : ∀ {K L}, (K ⟶ L) → (H K).Hom (H L) (h K) (h L)}
    {map₂ : PicardStackDiagram.LocalizedMaps H h Q.obj}
    {chain₂ : ∀ {K L}, (K ⟶ L) → (H K).Hom (H L) (h K) (h L)}
    (h₁ : IsDerivedPicardAssignment J trunc Q H h (@map₁) (@chain₁))
    (h₂ : IsDerivedPicardAssignment J trunc Q H h (@map₂) (@chain₂))
    {K L : X} (g : K ⟶ L) :
    chain₁ g = chain₂ g := by
  obtain ⟨m₁, hm₁, heq₁⟩ := h₁.2.1 g
  obtain ⟨m₂, hm₂, heq₂⟩ := h₂.2.1 g
  have e₁ : m₁ = additiveQuotientPushforward J (trunc.map g) :=
    additiveQuotientPushforward_unique J hm₁ (additiveQuotientPushforward_spec J _)
  have e₂ : m₂ = additiveQuotientPushforward J (trunc.map g) :=
    additiveQuotientPushforward_unique J hm₂ (additiveQuotientPushforward_spec J _)
  exact eq_of_heq (heq₁.trans ((heq_of_eq e₁).trans ((heq_of_eq e₂).symm.trans heq₂.symm)))

/-- Two derived Picard assignments agree on localized maps up to isomorphism,
provided every morphism between values of `Q` has a roof in `X` whose left leg
becomes invertible under `Q` (as holds when `Q` is a localization functor). -/
theorem IsDerivedPicardAssignment.maps_isIsomorphic {X : Type ux} {D : Type ud}
    [Category.{vx} X] [Category.{vd} D]
    {trunc : X ⥤ Arrow (Sheaf J AddCommGrpCat.{w})} {Q : X ⥤ D}
    {H : X → PicardStackDiagram Cᵒᵖ} {h : ∀ K, (H K).Transition}
    {map₁ : PicardStackDiagram.LocalizedMaps H h Q.obj}
    {chain₁ : ∀ {K L}, (K ⟶ L) → (H K).Hom (H L) (h K) (h L)}
    {map₂ : PicardStackDiagram.LocalizedMaps H h Q.obj}
    {chain₂ : ∀ {K L}, (K ⟶ L) → (H K).Hom (H L) (h K) (h L)}
    (h₁ : IsDerivedPicardAssignment J trunc Q H h (@map₁) (@chain₁))
    (h₂ : IsDerivedPicardAssignment J trunc Q H h (@map₂) (@chain₂))
    (hρ : ∀ {K L : X} (f : Q.obj K ⟶ Q.obj L),
      ∃ (P : X) (α : P ⟶ K) (ψ : P ⟶ L), IsIso (Q.map α) ∧ Q.map α ≫ f = Q.map ψ)
    {K L : X} (f : Q.obj K ⟶ Q.obj L) :
    (@map₁ K L f).IsIsomorphic (@map₂ K L f) := by
  obtain ⟨P, α, ψ, hα, hfac⟩ := hρ f
  obtain ⟨inv, hcomp₁, hcomp₂⟩ := h₁.2.2.2.2.2.2.1 α hα
  have r₁ : (@map₁ K L f).IsIsomorphic (PicardStackMorphism.comp inv (chain₁ ψ)) :=
    h₁.2.2.2.2.2.2.2 α ψ f hα hfac inv hcomp₂ hcomp₁
  have r₂ : (@map₂ K L f).IsIsomorphic (PicardStackMorphism.comp inv (chain₂ ψ)) :=
    h₂.2.2.2.2.2.2.2 α ψ f hα hfac inv
      (by
        show (PicardStackMorphism.comp inv (chain₂ α)).IsIsomorphic PicardStackMorphism.id
        rw [← IsDerivedPicardAssignment.chain_eq J h₁ h₂ α]
        exact hcomp₂)
      (by
        show (PicardStackMorphism.comp (chain₂ α) inv).IsIsomorphic PicardStackMorphism.id
        rw [← IsDerivedPicardAssignment.chain_eq J h₁ h₂ α]
        exact hcomp₁)
  rw [IsDerivedPicardAssignment.chain_eq J h₁ h₂ ψ] at r₁
  exact r₁.trans r₂.symm

end HodgeAtoms.Stack
