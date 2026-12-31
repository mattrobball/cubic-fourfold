module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.bicategorical_cocone
public import HodgeAtoms.Nodes.«def».stack_layer.bicategorical_discrete_diagram

public section

open CategoryTheory
open scoped Bicategory

universe u u' v' w

namespace HodgeAtoms

/-- The canonical pseudococone on the discrete diagram `bicategoricalDiscreteDiagram M`
with vertex `X` and legs `legs i : M i ⟶ X`. -/
@[blueprint "bicategorical_discrete_cocone"]
def bicategoricalDiscreteCocone {ι : Type u} {B : Type u'} [Bicategory.{w, v'} B]
    (M : ι → B) (X : B) (legs : ∀ i : ι, M i ⟶ X) :
    BicategoricalCocone (bicategoricalDiscreteDiagram M) X where
  leg i := legs i.as
  compare {i j} f :=
    match i, j, f with
    | ⟨i⟩, ⟨_⟩, ⟨rfl⟩ => λ_ (legs i)
  compare_id i := by
    change (λ_ (legs i.as)).hom = 𝟙 (𝟙 (M i.as)) ▷ legs i.as ≫ (λ_ (legs i.as)).hom
    simp
  compare_comp {i j k} f g :=
    match i, j, k, f, g with
    | ⟨i⟩, ⟨_⟩, ⟨_⟩, ⟨rfl⟩, ⟨rfl⟩ => by
      change (λ_ (legs i)).hom = (λ_ (𝟙 (M i))).inv ▷ legs i ≫
        (α_ (𝟙 (M i)) (𝟙 (M i)) (legs i)).hom ≫ 𝟙 (M i) ◁ (λ_ (legs i)).hom ≫ (λ_ (legs i)).hom
      rw [Bicategory.triangle_assoc]
      simp

/-- The leg of the discrete cocone is the specified morphism. -/
theorem bicategoricalDiscreteCocone_leg {ι : Type u} {B : Type u'} [Bicategory.{w, v'} B]
    (M : ι → B) (X : B) (legs : ∀ i : ι, M i ⟶ X) (i : ι) :
    (bicategoricalDiscreteCocone M X legs).leg ⟨i⟩ = legs i := by
  simp only [bicategoricalDiscreteCocone]
  rfl

end HodgeAtoms
