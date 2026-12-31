module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Basic
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.iso_class_presheaf_public.isoClassPresheaf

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

/-- The isomorphism class of an object. -/
def isoClass {b : Bᵒᵖ} (c : D b) : (isoClassPresheaf D M mId mComp).obj b :=
  equivShrink.{u} (Quotient (isIsomorphicSetoid (D b))) (Quotient.mk (isIsomorphicSetoid (D b)) c)




end HodgeAtoms.Stack
