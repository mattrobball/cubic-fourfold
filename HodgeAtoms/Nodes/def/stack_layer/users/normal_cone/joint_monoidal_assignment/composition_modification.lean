module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.fiber_compatibility
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.composition_monoidality
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.coherence
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.canonical_pushforward_compositor.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.joint_monoidal_assignment.composition_modification_underlying
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.joint_monoidal_assignment.composition_modification_monoidality

/-!
# Step of the joint monoidal assignment: the composition modification

For fibre-compatible monoidal stack-morphism data `F₁`, `F₂`, `F₃` along `d → d'`, `d' → d''` and
`d → d''`, composable chain maps have a fibrewise invertible monoidal modification from the
transformation of the composite to the composite of the transformations, with the canonical slice
components `c`.
-/
@[expose] public noncomputable section

universe w v u

open CategoryTheory Opposite MonoidalCategory

namespace HodgeAtoms.Stack

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
  [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]

/-- For fibre-compatible data `F₁` (from `[B/A]` to `[B'/A']`), `F₂` (from `[B'/A']` to
`[B''/A'']`) and `F₃` (from `[B/A]` to `[B''/A'']`) and chain maps `φ`, `ψ`, there is a modification
from `η₃(ψ ∘ φ)` to `η₁(φ)` followed by `η₂(ψ)`, fibrewise invertible and monoidal, whose component
at `U` is the composition isomorphism `c` of `QuotientObject.pushforward_coherence` on the slice
site. -/
@[blueprint "def.stack_layer.users.normal_cone.joint_monoidal_assignment.composition_modification"]
theorem QuotientObject.MonoidalStackMorphism.exists_composition_modification
    {A B A' B' A'' B'' : Sheaf J AddCommGrpCat.{w}} {d : A ⟶ B}
    {d' : A' ⟶ B'} {d'' : A'' ⟶ B''}
    (F₁ : QuotientObject.MonoidalStackMorphism J A B A' B' d d'
      (Classical.choose (abelianQuotientStack_picardStructure J A B d))
      (Classical.choose (abelianQuotientStack_picardStructure J A' B' d'))
      (Classical.choose (Classical.choose_spec (abelianQuotientStack_picardStructure J A B d)))
      (Classical.choose (Classical.choose_spec (abelianQuotientStack_picardStructure J A' B' d'))))
    (hF₁ : QuotientObject.MonoidalStackMorphism.fiberCompatible d d' F₁)
    (F₂ : QuotientObject.MonoidalStackMorphism J A' B' A'' B'' d' d''
      (Classical.choose (abelianQuotientStack_picardStructure J A' B' d'))
      (Classical.choose (abelianQuotientStack_picardStructure J A'' B'' d''))
      (Classical.choose (Classical.choose_spec (abelianQuotientStack_picardStructure J A' B' d')))
      (Classical.choose (Classical.choose_spec (abelianQuotientStack_picardStructure J A'' B'' d''))))
    (hF₂ : QuotientObject.MonoidalStackMorphism.fiberCompatible d' d'' F₂)
    (F₃ : QuotientObject.MonoidalStackMorphism J A B A'' B'' d d''
      (Classical.choose (abelianQuotientStack_picardStructure J A B d))
      (Classical.choose (abelianQuotientStack_picardStructure J A'' B'' d''))
      (Classical.choose (Classical.choose_spec (abelianQuotientStack_picardStructure J A B d)))
      (Classical.choose (Classical.choose_spec (abelianQuotientStack_picardStructure J A'' B'' d''))))
    (hF₃ : QuotientObject.MonoidalStackMorphism.fiberCompatible d d'' F₃)
    (φ₀ : A ⟶ A') (φ₁ : B ⟶ B')
    (comm : d ≫ φ₁ = φ₀ ≫ d') (ψ₀ : A' ⟶ A'') (ψ₁ : B' ⟶ B'')
    (comm' : d' ≫ ψ₁ = ψ₀ ≫ d'') :
      ∃ Γ : Pseudofunctor.StrongTrans.Modification
        (F₃.trans (φ₀ ≫ ψ₀) (φ₁ ≫ ψ₁)
          (by rw [← Category.assoc, comm, Category.assoc, comm', Category.assoc]))
        (Pseudofunctor.StrongTrans.vcomp (F₁.trans φ₀ φ₁ comm) (F₂.trans ψ₀ ψ₁ comm')),
      QuotientObject.MonoidalStackMorphism.compositionMonoidal _ _ _ _ _ _
        F₁ F₂ F₃ φ₀ φ₁ comm ψ₀ ψ₁ comm' Γ ∧
      ∀ U : C,
        let c := @Classical.choose _ _ (Classical.choose_spec
          (QuotientObject.pushforward_coherence (J := J.over U)))
        let e := c ((J.overPullback AddCommGrpCat U).map φ₀)
          ((J.overPullback AddCommGrpCat U).map φ₁)
          (by rw [← Functor.map_comp, ← Functor.map_comp, comm])
          ((J.overPullback AddCommGrpCat U).map ψ₀)
          ((J.overPullback AddCommGrpCat U).map ψ₁)
          (by rw [← Functor.map_comp, ← Functor.map_comp, comm'])
        ∃ (hl : (F₃.trans (φ₀ ≫ ψ₀) (φ₁ ≫ ψ₁)
              (by rw [← Category.assoc, comm, Category.assoc, comm', Category.assoc])).app ⟨op U⟩ =
            (QuotientObject.pushforward
              ((J.overPullback AddCommGrpCat U).map φ₀ ≫ (J.overPullback AddCommGrpCat U).map ψ₀)
              ((J.overPullback AddCommGrpCat U).map φ₁ ≫ (J.overPullback AddCommGrpCat U).map ψ₁)
              (by rw [← Category.assoc, ← Functor.map_comp, ← Functor.map_comp, comm,
                Category.assoc, ← Functor.map_comp, ← Functor.map_comp, comm', Category.assoc])).toCatHom)
          (hr : (Pseudofunctor.StrongTrans.vcomp (F₁.trans φ₀ φ₁ comm)
              (F₂.trans ψ₀ ψ₁ comm')).app ⟨op U⟩ =
            ((let restrict := J.overPullback AddCommGrpCat U; HodgeAtoms.Stack.QuotientObject.pushforward (J := J.over U) (restrict.map φ₀) (restrict.map φ₁) (restrict.map_commSq (CommSq.mk comm)).w) ⋙
              (let restrict := J.overPullback AddCommGrpCat U; HodgeAtoms.Stack.QuotientObject.pushforward (J := J.over U) (restrict.map ψ₀) (restrict.map ψ₁) (restrict.map_commSq (CommSq.mk comm')).w)).toCatHom),
          Γ.app ⟨op U⟩ = eqToHom hl ≫ (Cat.Hom.isoMk e).hom ≫ eqToHom hr.symm := by
  refine Exists.elim
    (QuotientObject.MonoidalStackMorphism.exists_composition_modification_underlying
      (J := J) (d₁ := d) (d₂ := d') (d₃ := d'')
      F₁ hF₁ F₂ hF₂ F₃ hF₃ φ₀ φ₁ comm ψ₀ ψ₁ comm') ?_
  intro Γ hΓnew
  refine ⟨Γ, QuotientObject.MonoidalStackMorphism.composition_modification_is_monoidal
      F₁ hF₁ F₂ hF₂ F₃ hF₃ φ₀ φ₁ comm ψ₀ ψ₁ comm' Γ hΓnew, ?_⟩
  intro U
  have h := hΓnew U
  simpa only [QuotientObject.canonicalPushforwardCompositor_eq_choice] using h

end HodgeAtoms.Stack
