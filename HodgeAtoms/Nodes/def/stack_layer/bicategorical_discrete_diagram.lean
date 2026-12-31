module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete

@[expose] public section

open CategoryTheory
open scoped Bicategory

universe u u' v' w

namespace HodgeAtoms

/-- The discrete diagram pseudofunctor `LocallyDiscrete (Discrete ι) ⥤ᵖ B` associated to a family
`M : ι → B` of objects in a bicategory `B`. -/
@[blueprint "bicategorical_discrete_diagram"]
def bicategoricalDiscreteDiagram {ι : Type u} {B : Type u'} [Bicategory.{w, v'} B]
    (M : ι → B) : LocallyDiscrete (Discrete ι) ⥤ᵖ B :=
  LocallyDiscrete.mkPseudofunctor
    (fun i => M i.as)
    (fun {i j} f =>
      match i, j, f with
      | ⟨i⟩, ⟨_⟩, ⟨rfl⟩ => 𝟙 (M i))
    (fun i => Iso.refl (𝟙 (M i.as)))
    (fun {i j k} f g =>
      match i, j, k, f, g with
      | ⟨i⟩, ⟨_⟩, ⟨_⟩, ⟨rfl⟩, ⟨rfl⟩ => (λ_ (𝟙 (M i))).symm)
    (fun {i j k l} f g h =>
      match i, j, k, l, f, g, h with
      | ⟨i⟩, ⟨_⟩, ⟨_⟩, ⟨_⟩, ⟨rfl⟩, ⟨rfl⟩, ⟨rfl⟩ => by
        change (λ_ (𝟙 (M i))).inv ≫ (λ_ (𝟙 (M i))).inv ▷ 𝟙 (M i) ≫
          (α_ (𝟙 (M i)) (𝟙 (M i)) (𝟙 (M i))).hom ≫ 𝟙 (M i) ◁ (λ_ (𝟙 (M i))).hom ≫
          (λ_ (𝟙 (M i))).hom = 𝟙 (𝟙 (M i))
        rw [Bicategory.triangle_assoc]
        simp)
    (fun {i j} f =>
      match i, j, f with
      | ⟨i⟩, ⟨_⟩, ⟨rfl⟩ => by
        change (λ_ (𝟙 (M i))).inv ≫ 𝟙 (𝟙 (M i)) ▷ 𝟙 (M i) ≫ (λ_ (𝟙 (M i))).hom = 𝟙 (𝟙 (M i))
        simp)
    (fun {i j} f =>
      match i, j, f with
      | ⟨i⟩, ⟨_⟩, ⟨rfl⟩ => by
        change (λ_ (𝟙 (M i))).inv ≫ 𝟙 (M i) ◁ 𝟙 (𝟙 (M i)) ≫ (ρ_ (𝟙 (M i))).hom = 𝟙 (𝟙 (M i))
        simp)

end HodgeAtoms
