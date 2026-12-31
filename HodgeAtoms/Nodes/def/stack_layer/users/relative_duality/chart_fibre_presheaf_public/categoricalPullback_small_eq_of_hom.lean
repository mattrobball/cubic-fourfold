module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category

/-!
# The fibre product presheaf of two charts of a pseudofunctor

For charts `(V₁, v₁)`, `(V₂, v₂)` of a pseudofunctor `X` on schemes, the presheaf of sets
`T ↦ CategoricalPullback (v₁ at T) (v₂ at T)`, with restriction that of the
2-fibre product of `v₁` and `v₂`.
-/

@[expose] public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

variable {X : SchPseudofunctor.{u}} {P : ∀ ⦃A B : Scheme.{u}⦄, (A ⟶ B) → Prop}

variable {U₁ U₂ : AlgebraicSpaceEtaleObject X P}


/-- A morphism of the categorical pullback of two discrete-source functors identifies
its endpoints: the discrete legs are identities, so compatibility identifies the
structural isomorphisms. -/
theorem categoricalPullback_small_eq_of_hom {A C : Type*} {B : Type*} [Category B]
    {F : Discrete A ⥤ B} {G : Discrete C ⥤ B}
    {c d : CategoricalPullback F G} (k : c ⟶ d) : c = d := by
  obtain ⟨⟨c₁⟩, ⟨c₂⟩, e⟩ := c
  obtain ⟨⟨d₁⟩, ⟨d₂⟩, e'⟩ := d
  obtain ⟨k₁, k₂, w⟩ := k
  obtain rfl : c₁ = d₁ := Discrete.eq_of_hom (X := ⟨c₁⟩) (Y := ⟨d₁⟩) k₁
  obtain rfl : c₂ = d₂ := Discrete.eq_of_hom (X := ⟨c₂⟩) (Y := ⟨d₂⟩) k₂
  have e₁ : F.map (show (⟨c₁⟩ : Discrete A) ⟶ (⟨c₁⟩ : Discrete A) from k₁) = 𝟙 _ :=
    (congrArg _ Discrete.hom_eq).trans (CategoryTheory.Functor.map_id _ _)
  have e₂ : G.map (show (⟨c₂⟩ : Discrete C) ⟶ (⟨c₂⟩ : Discrete C) from k₂) = 𝟙 _ :=
    (congrArg _ Discrete.hom_eq).trans (CategoryTheory.Functor.map_id _ _)
  have w' : e.hom = e'.hom := by
    have h := w
    erw [e₁, e₂, Category.id_comp, Category.comp_id] at h
    exact h.symm
  congr 1
  exact Iso.ext w'



end HodgeAtoms.Stack
