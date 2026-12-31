module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.additive_quotient_pushforward
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.quotient_picard_pushforward_functor_laws
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.picard_restriction_of_roofs.isIsomorphic_laws
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.additive_quotient_pushforward.choice
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_diagram_public.IsEquivalence

public section

open CategoryTheory

namespace HodgeAtoms.Stack

universe u v w ux vx

/-- An arrow isomorphism induces an equivalence by additive quotient pushforward. -/
theorem additiveQuotientPushforward_iso_isEquivalence
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
    [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
    [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]
    {d e : Arrow (Sheaf J AddCommGrpCat.{w})} (iso : d ≅ e) :
    PicardStackDiagram.IsEquivalence (additiveQuotientPushforward J iso.hom) := by
  obtain ⟨push_id, push_comp⟩ := quotientPicardPushforward_functorLaws J
    (additiveQuotientPushforward J) (additiveQuotientPushforward_spec J)
  refine ⟨additiveQuotientPushforward J iso.inv, ?_, ?_⟩
  · have h := (push_comp iso.hom iso.inv).symm
    rw [iso.hom_inv_id] at h
    exact h.trans (push_id d)
  · have h := (push_comp iso.inv iso.hom).symm
    rw [iso.inv_hom_id] at h
    exact h.trans (push_id e)

/-- Pushforward along the vertical isomorphisms of a commuting arrow square
intertwines the two horizontal additive quotient pushforwards. -/
theorem additiveQuotientPushforward_iso_square
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
    [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
    [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]
    {d₁ d₂ e₁ e₂ : Arrow (Sheaf J AddCommGrpCat.{w})}
    (f : d₁ ⟶ d₂) (g : e₁ ⟶ e₂) (iso₁ : d₁ ≅ e₁) (iso₂ : d₂ ≅ e₂)
    (h : f ≫ iso₂.hom = iso₁.hom ≫ g)
    (p : (PicardStackDiagram.ofArrow J d₁).Hom (PicardStackDiagram.ofArrow J d₂)
      (quotientPicardRestriction J d₁) (quotientPicardRestriction J d₂))
    (q : (PicardStackDiagram.ofArrow J e₁).Hom (PicardStackDiagram.ofArrow J e₂)
      (quotientPicardRestriction J e₁) (quotientPicardRestriction J e₂))
    (hp : IsAdditiveQuotientPushforward J f p) (hq : IsAdditiveQuotientPushforward J g q) :
    (p.comp (additiveQuotientPushforward J iso₂.hom)).IsIsomorphic
      ((additiveQuotientPushforward J iso₁.hom).comp q) := by
  obtain ⟨_, push_comp⟩ := quotientPicardPushforward_functorLaws J
    (additiveQuotientPushforward J) (additiveQuotientPushforward_spec J)
  have hp' := additiveQuotientPushforward_unique J hp (additiveQuotientPushforward_spec J f)
  have hq' := additiveQuotientPushforward_unique J hq (additiveQuotientPushforward_spec J g)
  rw [hp', hq']
  have hl := (push_comp f iso₂.hom).symm
  rw [h] at hl
  exact hl.trans (push_comp iso₁.hom g)

/-- The pushforwards of the components of a natural family of arrow isomorphisms
are equivalences and intertwine additive quotient pushforwards. -/
theorem truncationIso_picardComparison_spec
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
    [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
    [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]
    {X : Type ux} [Category.{vx} X]
    (d₁ d₂ : X → Arrow (Sheaf J AddCommGrpCat.{w}))
    (f₁ : ∀ {K L : X}, (K ⟶ L) → (d₁ K ⟶ d₁ L))
    (f₂ : ∀ {K L : X}, (K ⟶ L) → (d₂ K ⟶ d₂ L))
    (e : ∀ K : X, d₁ K ≅ d₂ K)
    (hnat : ∀ {K L : X} (g : K ⟶ L), f₁ g ≫ (e L).hom = (e K).hom ≫ f₂ g)
    (p₁ : ∀ {K L : X}, (K ⟶ L) →
      (PicardStackDiagram.ofArrow J (d₁ K)).Hom (PicardStackDiagram.ofArrow J (d₁ L))
        (quotientPicardRestriction J (d₁ K)) (quotientPicardRestriction J (d₁ L)))
    (p₂ : ∀ {K L : X}, (K ⟶ L) →
      (PicardStackDiagram.ofArrow J (d₂ K)).Hom (PicardStackDiagram.ofArrow J (d₂ L))
        (quotientPicardRestriction J (d₂ K)) (quotientPicardRestriction J (d₂ L)))
    (hp₁ : ∀ {K L : X} (g : K ⟶ L), IsAdditiveQuotientPushforward J (f₁ g) (p₁ g))
    (hp₂ : ∀ {K L : X} (g : K ⟶ L), IsAdditiveQuotientPushforward J (f₂ g) (p₂ g)) :
    let τ := fun K => additiveQuotientPushforward J (e K).hom
    (∀ K, PicardStackDiagram.IsEquivalence (τ K)) ∧
      (∀ {K L : X} (g : K ⟶ L), ((p₁ g).comp (τ L)).IsIsomorphic ((τ K).comp (p₂ g))) := by
  refine ⟨fun K => additiveQuotientPushforward_iso_isEquivalence J (e K), fun {K L} g => ?_⟩
  exact additiveQuotientPushforward_iso_square J (f₁ g) (f₂ g) (e K) (e L)
    (hnat g) (p₁ g) (p₂ g) (hp₁ g) (hp₂ g)

/-- Package the specified pushforward with its equivalence and naturality laws. -/
theorem truncationIso_picardComparison_witness
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
    [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
    [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]
    {X : Type ux} [Category.{vx} X]
    (d₁ d₂ : X → Arrow (Sheaf J AddCommGrpCat.{w}))
    (f₁ : ∀ {K L : X}, (K ⟶ L) → (d₁ K ⟶ d₁ L))
    (f₂ : ∀ {K L : X}, (K ⟶ L) → (d₂ K ⟶ d₂ L))
    (e : ∀ K : X, d₁ K ≅ d₂ K)
    (hnat : ∀ {K L : X} (g : K ⟶ L), f₁ g ≫ (e L).hom = (e K).hom ≫ f₂ g)
    (p₁ : ∀ {K L : X}, (K ⟶ L) →
      (PicardStackDiagram.ofArrow J (d₁ K)).Hom (PicardStackDiagram.ofArrow J (d₁ L))
        (quotientPicardRestriction J (d₁ K)) (quotientPicardRestriction J (d₁ L)))
    (p₂ : ∀ {K L : X}, (K ⟶ L) →
      (PicardStackDiagram.ofArrow J (d₂ K)).Hom (PicardStackDiagram.ofArrow J (d₂ L))
        (quotientPicardRestriction J (d₂ K)) (quotientPicardRestriction J (d₂ L)))
    (hp₁ : ∀ {K L : X} (g : K ⟶ L), IsAdditiveQuotientPushforward J (f₁ g) (p₁ g))
    (hp₂ : ∀ {K L : X} (g : K ⟶ L), IsAdditiveQuotientPushforward J (f₂ g) (p₂ g)) :
    ∃ τ : ∀ K : X,
        (PicardStackDiagram.ofArrow J (d₁ K)).Hom (PicardStackDiagram.ofArrow J (d₂ K))
          (quotientPicardRestriction J (d₁ K)) (quotientPicardRestriction J (d₂ K)),
      (τ = fun K => additiveQuotientPushforward J (e K).hom) ∧
      (∀ K, PicardStackDiagram.IsEquivalence (τ K)) ∧
      (∀ {K L : X} (g : K ⟶ L), ((p₁ g).comp (τ L)).IsIsomorphic ((τ K).comp (p₂ g))) :=
  ⟨fun K => additiveQuotientPushforward J (e K).hom, rfl,
    truncationIso_picardComparison_spec J d₁ d₂ @f₁ @f₂ e @hnat @p₁ @p₂ @hp₁ @hp₂⟩

/-- A natural family of arrow isomorphisms induces a natural family of additive
equivalences between quotient Picard stack diagrams intertwining their additive
quotient pushforwards. -/
@[blueprint "truncation_iso_picard_comparison"]
theorem truncationIso_picardComparison
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
    [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
    [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]
    {X : Type ux} [Category.{vx} X]
    (d₁ d₂ : X → Arrow (Sheaf J AddCommGrpCat.{w}))
    (f₁ : ∀ {K L : X}, (K ⟶ L) → (d₁ K ⟶ d₁ L))
    (f₂ : ∀ {K L : X}, (K ⟶ L) → (d₂ K ⟶ d₂ L))
    (e : ∀ K : X, d₁ K ≅ d₂ K)
    (hnat : ∀ {K L : X} (g : K ⟶ L), f₁ g ≫ (e L).hom = (e K).hom ≫ f₂ g)
    (p₁ : ∀ {K L : X}, (K ⟶ L) →
      (PicardStackDiagram.ofArrow J (d₁ K)).Hom (PicardStackDiagram.ofArrow J (d₁ L))
        (quotientPicardRestriction J (d₁ K)) (quotientPicardRestriction J (d₁ L)))
    (p₂ : ∀ {K L : X}, (K ⟶ L) →
      (PicardStackDiagram.ofArrow J (d₂ K)).Hom (PicardStackDiagram.ofArrow J (d₂ L))
        (quotientPicardRestriction J (d₂ K)) (quotientPicardRestriction J (d₂ L)))
    (hp₁ : ∀ {K L : X} (g : K ⟶ L), IsAdditiveQuotientPushforward J (f₁ g) (p₁ g))
    (hp₂ : ∀ {K L : X} (g : K ⟶ L), IsAdditiveQuotientPushforward J (f₂ g) (p₂ g)) :
    ∃ τ : ∀ K : X,
        (PicardStackDiagram.ofArrow J (d₁ K)).Hom (PicardStackDiagram.ofArrow J (d₂ K))
          (quotientPicardRestriction J (d₁ K)) (quotientPicardRestriction J (d₂ K)),
      (∀ K, PicardStackDiagram.IsEquivalence (τ K)) ∧
      (∀ {K L : X} (g : K ⟶ L), ((p₁ g).comp (τ L)).IsIsomorphic ((τ K).comp (p₂ g))) := by
  refine ⟨fun K => additiveQuotientPushforward J (e K).hom, ?_⟩
  exact truncationIso_picardComparison_spec J d₁ d₂ @f₁ @f₂ e @hnat @p₁ @p₂ @hp₁ @hp₂


end HodgeAtoms.Stack
