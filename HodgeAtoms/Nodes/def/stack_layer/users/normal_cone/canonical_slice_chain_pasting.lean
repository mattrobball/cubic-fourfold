module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_slice_choose_data.slice_chain_comparison
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.picard_restriction_of_roofs.isIsomorphic_laws
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.quotient_picard_pushforward_functor_laws

public section

open CategoryTheory Opposite

namespace HodgeAtoms.Stack

universe u v w ux vx uxu vxu u' v'

/-- Pasting three adjacent squares of additive morphisms of Picard stack
diagrams, by pasting the first two squares and then the third. -/
theorem picardStackMorphism_paste_three_squares {B : Type*} [Category* B]
    {P₁ P₂ Q₁ Q₂ L₁ L₂ M₁ M₂ : Pseudofunctor (LocallyDiscrete B) Cat.{v', u'}}
    {MP₁ : ∀ X, MonoidalCategory (P₁.obj X)} {MP₂ : ∀ X, MonoidalCategory (P₂.obj X)}
    {MQ₁ : ∀ X, MonoidalCategory (Q₁.obj X)} {MQ₂ : ∀ X, MonoidalCategory (Q₂.obj X)}
    {ML₁ : ∀ X, MonoidalCategory (L₁.obj X)} {ML₂ : ∀ X, MonoidalCategory (L₂.obj X)}
    {MM₁ : ∀ X, MonoidalCategory (M₁.obj X)} {MM₂ : ∀ X, MonoidalCategory (M₂.obj X)}
    {SP₁ : ∀ X, letI := MP₁ X; SymmetricCategory (P₁.obj X)}
    {SP₂ : ∀ X, letI := MP₂ X; SymmetricCategory (P₂.obj X)}
    {SQ₁ : ∀ X, letI := MQ₁ X; SymmetricCategory (Q₁.obj X)}
    {SQ₂ : ∀ X, letI := MQ₂ X; SymmetricCategory (Q₂.obj X)}
    {SL₁ : ∀ X, letI := ML₁ X; SymmetricCategory (L₁.obj X)}
    {SL₂ : ∀ X, letI := ML₂ X; SymmetricCategory (L₂.obj X)}
    {SM₁ : ∀ X, letI := MM₁ X; SymmetricCategory (M₁.obj X)}
    {SM₂ : ∀ X, letI := MM₂ X; SymmetricCategory (M₂.obj X)}
    {RP₁ : ∀ {X Y} (f : X ⟶ Y), letI := MP₁ X; letI := MP₁ Y; (P₁.map f).toFunctor.Monoidal}
    {RP₂ : ∀ {X Y} (f : X ⟶ Y), letI := MP₂ X; letI := MP₂ Y; (P₂.map f).toFunctor.Monoidal}
    {RQ₁ : ∀ {X Y} (f : X ⟶ Y), letI := MQ₁ X; letI := MQ₁ Y; (Q₁.map f).toFunctor.Monoidal}
    {RQ₂ : ∀ {X Y} (f : X ⟶ Y), letI := MQ₂ X; letI := MQ₂ Y; (Q₂.map f).toFunctor.Monoidal}
    {RL₁ : ∀ {X Y} (f : X ⟶ Y), letI := ML₁ X; letI := ML₁ Y; (L₁.map f).toFunctor.Monoidal}
    {RL₂ : ∀ {X Y} (f : X ⟶ Y), letI := ML₂ X; letI := ML₂ Y; (L₂.map f).toFunctor.Monoidal}
    {RM₁ : ∀ {X Y} (f : X ⟶ Y), letI := MM₁ X; letI := MM₁ Y; (M₁.map f).toFunctor.Monoidal}
    {RM₂ : ∀ {X Y} (f : X ⟶ Y), letI := MM₂ X; letI := MM₂ Y; (M₂.map f).toFunctor.Monoidal}
    (f : PicardStackMorphism P₁ P₂ MP₁ MP₂ SP₁ SP₂ RP₁ RP₂)
    (g : PicardStackMorphism Q₁ Q₂ MQ₁ MQ₂ SQ₁ SQ₂ RQ₁ RQ₂)
    (h : PicardStackMorphism L₁ L₂ ML₁ ML₂ SL₁ SL₂ RL₁ RL₂)
    (k : PicardStackMorphism M₁ M₂ MM₁ MM₂ SM₁ SM₂ RM₁ RM₂)
    (a₁ : PicardStackMorphism P₁ Q₁ MP₁ MQ₁ SP₁ SQ₁ RP₁ RQ₁)
    (a₂ : PicardStackMorphism P₂ Q₂ MP₂ MQ₂ SP₂ SQ₂ RP₂ RQ₂)
    (b₁ : PicardStackMorphism Q₁ L₁ MQ₁ ML₁ SQ₁ SL₁ RQ₁ RL₁)
    (b₂ : PicardStackMorphism Q₂ L₂ MQ₂ ML₂ SQ₂ SL₂ RQ₂ RL₂)
    (c₁ : PicardStackMorphism L₁ M₁ ML₁ MM₁ SL₁ SM₁ RL₁ RM₁)
    (c₂ : PicardStackMorphism L₂ M₂ ML₂ MM₂ SL₂ SM₂ RL₂ RM₂)
    (h₁ : (f.comp a₂).IsIsomorphic (a₁.comp g))
    (h₂ : (g.comp b₂).IsIsomorphic (b₁.comp h))
    (h₃ : (h.comp c₂).IsIsomorphic (c₁.comp k)) :
    (f.comp (a₂.comp (b₂.comp c₂))).IsIsomorphic
      (((a₁.comp b₁).comp c₁).comp k) := by
  have h12 := picardStackMorphism_paste_squares f g h a₁ a₂ b₁ b₂ h₁ h₂
  have h123 := picardStackMorphism_paste_squares f h k (a₁.comp b₁) (a₂.comp b₂)
    c₁ c₂ h12 h₃
  open PicardStackMorphism in
  exact (IsIsomorphic.comp (IsIsomorphic.refl f)
    (comp_assoc_isIsomorphic a₂ b₂ c₂).symm).trans h123

/-- Combining two additive quotient pushforwards along composable arrow maps
whose composite is a third arrow map: the composite pushforward is isomorphic
by an invertible monoidal modification to the pushforward of the composite.
The composition law is `quotientPicardPushforward_functorLaws` for the chosen
pushforward. -/
theorem additiveQuotientPushforward_comp_triangle
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
    [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
    [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]
    {d e k : Arrow (Sheaf J AddCommGrpCat.{w})}
    (s : d ⟶ e) (t : e ⟶ k) (u : d ⟶ k) (h : s ≫ t = u) :
    ((additiveQuotientPushforward J s).comp (additiveQuotientPushforward J t)).IsIsomorphic
      (additiveQuotientPushforward J u) := by
  obtain ⟨_, hcomp⟩ := quotientPicardPushforward_functorLaws J
    (additiveQuotientPushforward J) (additiveQuotientPushforward_spec J)
  have hl := (hcomp s t).symm
  rw [h] at hl
  exact hl

/-- Combining three additive quotient pushforwards along composable arrow maps
whose composite is a fourth arrow map, by applying the two-map triangle law
twice. -/
theorem additiveQuotientPushforward_comp_triangle3
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
    [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
    [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]
    {d e₁ e₂ k : Arrow (Sheaf J AddCommGrpCat.{w})}
    (s₁ : d ⟶ e₁) (s₂ : e₁ ⟶ e₂) (s₃ : e₂ ⟶ k) (u : d ⟶ k)
    (h : s₁ ≫ s₂ ≫ s₃ = u) :
    (((additiveQuotientPushforward J s₁).comp (additiveQuotientPushforward J s₂)).comp
      (additiveQuotientPushforward J s₃)).IsIsomorphic
      (additiveQuotientPushforward J u) := by
  have h₁₂ := additiveQuotientPushforward_comp_triangle J s₁ s₂ (s₁ ≫ s₂) rfl
  have h₂₃ := additiveQuotientPushforward_comp_triangle J (s₁ ≫ s₂) s₃ u h
  open PicardStackMorphism in
  exact (IsIsomorphic.comp h₁₂ (IsIsomorphic.refl _)).trans h₂₃

end HodgeAtoms.Stack
