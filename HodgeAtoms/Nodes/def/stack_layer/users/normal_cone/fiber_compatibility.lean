module

public import Mathlib.CategoryTheory.CommSq
public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.monoidal_stack_morphism
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.local_additivity

/-!
# Fibre compatibility of monoidal stack-morphism data

For monoidal stack-morphism data `F` between the quotient stacks `[B/A]` and `[B'/A']`, with the
Picard structures selected from `abelianQuotientStack_picardStructure`, the predicate that `F` is
built from the actual slice push-forwards: the component over `U` of the transformation assigned to
a chain map `φ` is `h(φ)_U`, its braided monoidal structure is the one selected from
`QuotientObject.pushforward_local_additive` on the restricted chain maps, and the monoidal restriction functors of `F` on both stacks
are the ones selected from `abelianQuotientStack_picardStructure`.

This restates, on TauCeti's torsors, the project's old
`two_term_complex_functoriality.fiber_compatibility`.
-/

@[expose] public noncomputable section

universe w v u

open CategoryTheory Opposite

namespace HodgeAtoms.Stack

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
  [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]
  {A B A' B' : Sheaf J AddCommGrpCat.{w}} (d : A ⟶ B) (d' : A' ⟶ B')

/-- The monoidal stack-morphism data `F` uses the slice push-forwards as components, their selected
braided monoidal structures as fibre structures, and the selected monoidal restriction functors of
both quotient stacks. -/
@[blueprint "def.stack_layer.users.normal_cone.fiber_compatibility"]
def QuotientObject.MonoidalStackMorphism.fiberCompatible
    (F : QuotientObject.MonoidalStackMorphism J A B A' B' d d'
      (Classical.choose (abelianQuotientStack_picardStructure J A B d))
      (Classical.choose (abelianQuotientStack_picardStructure J A' B' d'))
      (Classical.choose (Classical.choose_spec (abelianQuotientStack_picardStructure J A B d)))
      (Classical.choose (Classical.choose_spec
        (abelianQuotientStack_picardStructure J A' B' d')))) : Prop :=
  (∀ (φ₀ : A ⟶ A') (φ₁ : B ⟶ B') (h : d ≫ φ₁ = φ₀ ≫ d') (U : C),
    (F.trans φ₀ φ₁ h).app ⟨op U⟩ = ((let restrict := J.overPullback AddCommGrpCat U; HodgeAtoms.Stack.QuotientObject.pushforward (J := J.over U) (restrict.map φ₀) (restrict.map φ₁) (restrict.map_commSq (CommSq.mk h)).w)).toCatHom) ∧
  (∀ (φ₀ : A ⟶ A') (φ₁ : B ⟶ B') (h : d ≫ φ₁ = φ₀ ≫ d') (U : C),
    letI := (Classical.choose (abelianQuotientStack_picardStructure J A B d)) U
    letI := (Classical.choose (abelianQuotientStack_picardStructure J A' B' d')) U
    letI := (Classical.choose (Classical.choose_spec
      (abelianQuotientStack_picardStructure J A B d))) U
    letI := (Classical.choose (Classical.choose_spec
      (abelianQuotientStack_picardStructure J A' B' d'))) U
    let restrict := J.overPullback AddCommGrpCat U
    HEq (F.fiber φ₀ φ₁ h U)
      (Classical.choose (QuotientObject.pushforward_local_additive (d := d) (d' := d') U
        (restrict.map φ₀) 0 (restrict.map φ₁) 0
        (restrict.map_commSq (CommSq.mk h)).w (by simp)).1)) ∧
  (∀ {U V : C} (g : V ⟶ U),
    letI : MonoidalCategory ((abelianQuotientStack J A B d).obj ⟨op U⟩) :=
      (Classical.choose (abelianQuotientStack_picardStructure J A B d)) U
    letI : MonoidalCategory ((abelianQuotientStack J A B d).obj ⟨op V⟩) :=
      (Classical.choose (abelianQuotientStack_picardStructure J A B d)) V
    letI : MonoidalCategory ((abelianQuotientStack J A' B' d').obj ⟨op U⟩) :=
      (Classical.choose (abelianQuotientStack_picardStructure J A' B' d')) U
    letI : MonoidalCategory ((abelianQuotientStack J A' B' d').obj ⟨op V⟩) :=
      (Classical.choose (abelianQuotientStack_picardStructure J A' B' d')) V
    F.sourceRestriction g = Classical.choose ((Classical.choose_spec (Classical.choose_spec
      (Classical.choose_spec (abelianQuotientStack_picardStructure J A B d)))).2 g) ∧
    F.targetRestriction g = Classical.choose ((Classical.choose_spec (Classical.choose_spec
      (Classical.choose_spec (abelianQuotientStack_picardStructure J A' B' d')))).2 g))

end HodgeAtoms.Stack
