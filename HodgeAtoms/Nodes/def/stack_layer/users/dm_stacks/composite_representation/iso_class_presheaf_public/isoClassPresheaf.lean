module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Basic

/-! # The presheaf of isomorphism classes of a family of categories with restriction functors -/

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u v w

variable {B : Type w} [Category.{v, w} B] (D : Bᵒᵖ → Type (u + 1)) [∀ b, Category.{u} (D b)]
  (M : ∀ {b b' : Bᵒᵖ}, (b ⟶ b') → (D b ⥤ D b'))
  (mId : ∀ b, M (𝟙 b) ≅ 𝟭 (D b))
  (mComp : ∀ {b₀ b₁ b₂ : Bᵒᵖ} (v : b₀ ⟶ b₁) (w : b₁ ⟶ b₂), M (v ≫ w) ≅ M v ⋙ M w)
  [hS : ∀ b, Small.{u} (Quotient (isIsomorphicSetoid (D b)))]

/-- For categories `D b` indexed by the opposite of an arbitrary category `B`, with restriction
functors `M v` compatible with identities and composition up to natural isomorphism, and with
`u`-small sets of isomorphism classes: the functor `b ↦ π₀(D b)` to sets in universe `u` of
isomorphism classes. -/
@[blueprint "def.stack_layer.users.dm_stacks.composite_representation.iso_class_presheaf"]
def isoClassPresheaf : Bᵒᵖ ⥤ Type u where
  obj b :=
    haveI : Small.{u} (isomorphismClasses.obj (Cat.of (D b))) := hS b
    Shrink.{u} (isomorphismClasses.obj (Cat.of (D b)))
  map {b b'} v :=
    haveI : Small.{u} (isomorphismClasses.obj (Cat.of (D b))) := hS b
    haveI : Small.{u} (isomorphismClasses.obj (Cat.of (D b'))) := hS b'
    TypeCat.ofHom fun x =>
    equivShrink.{u} _ (isomorphismClasses.map (M v).toCatHom ((equivShrink.{u} _).symm x))
  map_id b := by
    apply ConcreteCategory.hom_ext
    intro x
    obtain ⟨c, rfl⟩ := (equivShrink.{u} (Quotient (isIsomorphicSetoid (D b)))).surjective x
    induction c using Quotient.inductionOn with
    | _ c =>
      change equivShrink.{u} (Quotient (isIsomorphicSetoid (D b)))
          (isomorphismClasses.map (M (𝟙 b)).toCatHom
            ((equivShrink.{u} (Quotient (isIsomorphicSetoid (D b)))).symm
              (equivShrink.{u} (Quotient (isIsomorphicSetoid (D b))) (Quotient.mk _ c)))) =
        equivShrink.{u} (Quotient (isIsomorphicSetoid (D b))) (Quotient.mk _ c)
      rw [Equiv.symm_apply_apply]
      exact congrArg (equivShrink.{u} _) (Quotient.sound ⟨(mId b).app c⟩)
  map_comp {b₀ b₁ b₂} v w := by
    apply ConcreteCategory.hom_ext
    intro x
    obtain ⟨c, rfl⟩ := (equivShrink.{u} (Quotient (isIsomorphicSetoid (D b₀)))).surjective x
    induction c using Quotient.inductionOn with
    | _ c =>
      change equivShrink.{u} (Quotient (isIsomorphicSetoid (D b₂)))
          (isomorphismClasses.map (M (v ≫ w)).toCatHom
            ((equivShrink.{u} (Quotient (isIsomorphicSetoid (D b₀)))).symm
              (equivShrink.{u} (Quotient (isIsomorphicSetoid (D b₀))) (Quotient.mk _ c)))) =
        equivShrink.{u} (Quotient (isIsomorphicSetoid (D b₂)))
          (isomorphismClasses.map (M w).toCatHom
            ((equivShrink.{u} (Quotient (isIsomorphicSetoid (D b₁)))).symm
              (equivShrink.{u} (Quotient (isIsomorphicSetoid (D b₁)))
                (isomorphismClasses.map (M v).toCatHom
                  ((equivShrink.{u} (Quotient (isIsomorphicSetoid (D b₀)))).symm
                    (equivShrink.{u} (Quotient (isIsomorphicSetoid (D b₀)))
                      (Quotient.mk _ c)))))))
      rw [Equiv.symm_apply_apply]
      erw [Equiv.symm_apply_apply]
      exact congrArg (equivShrink.{u} (Quotient (isIsomorphicSetoid (D b₂))))
        (Quotient.sound (s := isIsomorphicSetoid (D b₂)) ⟨(mComp v w).app c⟩)






end HodgeAtoms.Stack
