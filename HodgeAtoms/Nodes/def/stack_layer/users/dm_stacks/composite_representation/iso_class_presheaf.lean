module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Basic
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.iso_class_presheaf_public.isoClass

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


variable {D}


theorem isoClass_eq_iff {b : Bᵒᵖ} {c d : D b} :
    isoClass M mId mComp c = isoClass M mId mComp d ↔ Nonempty (c ≅ d) := by
  refine ⟨fun h => Quotient.exact
    ((equivShrink.{u} (Quotient (isIsomorphicSetoid (D b)))).injective h), fun ⟨e⟩ => ?_⟩
  exact congrArg (equivShrink.{u} (Quotient (isIsomorphicSetoid (D b)))) (Quotient.sound ⟨e⟩)



end HodgeAtoms.Stack
