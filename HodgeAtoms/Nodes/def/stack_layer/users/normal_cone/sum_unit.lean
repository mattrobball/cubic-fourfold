module

public import Mathlib.CategoryTheory.CommSq
public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.local_additivity
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.sum_unit_zero_iso
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.sum_unit_right
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.sum_unit_left

/-!
# Unit laws of the sum isomorphisms of push-forwards

The isomorphism selected by `QuotientObject.pushforward_sum_unit_zero_iso` identifies the
zero-map push-forward with the constant functor at the Picard unit. Its components send a
contracted-product class `[p, ν]` to the chosen unit trivialization applied to `ν`. The sum
isomorphisms selected by `QuotientObject.pushforward_local_additive`, followed by this isomorphism
and the right or left unitor, satisfy the right and left unit laws on every object.

This restates, on TauCeti's torsors, the project's old `two_term_complex_functoriality.sum_unit`.
-/

@[expose] public section

universe w v u

open CategoryTheory Opposite MonoidalCategory

namespace HodgeAtoms.Stack

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
  [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]
  {A B A' B' : Sheaf J AddCommGrpCat.{w}}

/-- The zero chain-map push-forward is isomorphic to the constant unit functor, by an isomorphism
giving the right and left unit laws for the sum isomorphisms. The witness is the normalized
zero-map isomorphism selected by `pushforward_sum_unit_zero_iso`. -/
@[blueprint "def.stack_layer.users.normal_cone.sum_unit"]
theorem QuotientObject.pushforward_sum_unit {d : A ⟶ B} {d' : A' ⟶ B'} (U : C) :
    letI := (Classical.choose (abelianQuotientStack_picardStructure J A' B' d')) U
    ∃ z : (let restrict := J.overPullback AddCommGrpCat U; HodgeAtoms.Stack.QuotientObject.pushforward (J := J.over U) (restrict.map (0 : A ⟶ A')) (restrict.map (0 : B ⟶ B')) (restrict.map_commSq (CommSq.mk (f := d) (g := (0 : A ⟶ A')) (h := (0 : B ⟶ B')) (i := d') (by simp))).w) ≅ (Functor.const _).obj (𝟙_ (sliceQuotientObjects J A' B' d' U)),
      z = (Classical.choice (QuotientObject.pushforward_sum_unit_zero_iso
        (d := d) (d' := d') U)).val ∧
      ∀ (φ₀ : A ⟶ A') (φ₁ : B ⟶ B') (h : d ≫ φ₁ = φ₀ ≫ d')
        (x : sliceQuotientObjects J A B d U),
      let restrict := J.overPullback AddCommGrpCat U
      let er := Classical.choose (QuotientObject.pushforward_local_additive (d := d) (d' := d') U
        (restrict.map φ₀) 0 (restrict.map φ₁) 0
        (restrict.map_commSq (CommSq.mk h)).w (by simp)).2
      let el := Classical.choose (QuotientObject.pushforward_local_additive (d := d) (d' := d') U
        0 (restrict.map φ₀) 0 (restrict.map φ₁)
        (by simp) (restrict.map_commSq (CommSq.mk h)).w).2
      (er.hom.app x ≫ (𝟙 _ ⊗ₘ z.hom.app x) ≫ (ρ_ _).hom =
        eqToHom (by simp only [add_zero]; rfl)) ∧
      (el.hom.app x ≫ (z.hom.app x ⊗ₘ 𝟙 _) ≫ (λ_ _).hom =
        eqToHom (by simp only [zero_add]; rfl)) := by
  refine ⟨(Classical.choice (QuotientObject.pushforward_sum_unit_zero_iso
    (d := d) (d' := d') U)).val, rfl, ?_⟩
  intro φ₀ φ₁ h x
  refine ⟨?_, ?_⟩
  · exact QuotientObject.pushforward_sum_unit_right (d := d) (d' := d') U φ₀ φ₁ h x
  · exact QuotientObject.pushforward_sum_unit_left (d := d) (d' := d') U φ₀ φ₁ h x

end HodgeAtoms.Stack
