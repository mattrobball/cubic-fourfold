module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.bicategorical_cocone

@[expose] public section

open CategoryTheory
open scoped Bicategory

universe u v u' v' w

namespace HodgeAtoms

/-- A pseudococone is a bicolimit if composition with its legs is essentially surjective on
pseudococones and gives a bijection on compatible families of 2-cells. -/
@[blueprint "bicategorical_colimit"]
def BicategoricalCocone.IsBicolimit {J : Type u} [Category.{v} J] {B : Type u'}
    [Bicategory.{w, v'} B] {D : LocallyDiscrete J ⥤ᵖ B} {X : B}
    (p : BicategoricalCocone D X) : Prop :=
  (∀ (Y : B) (q : BicategoricalCocone D Y), ∃ f : X ⟶ Y,
    ∃ e : ∀ i : J, p.leg i ≫ f ≅ q.leg i,
      ∀ (i j : J) (a : i ⟶ j),
        (p.compare a).hom ▷ f ≫ (e i).hom =
          (α_ (D.map ⟨a⟩) (p.leg j) f).hom ≫
            D.map ⟨a⟩ ◁ (e j).hom ≫ (q.compare a).hom) ∧
  (∀ (Y : B) (f g : X ⟶ Y) (η : ∀ i : J, p.leg i ≫ f ⟶ p.leg i ≫ g),
    (∀ (i j : J) (a : i ⟶ j),
      (p.compare a).hom ▷ f ≫ η i =
        (α_ (D.map ⟨a⟩) (p.leg j) f).hom ≫ D.map ⟨a⟩ ◁ η j ≫
          (α_ (D.map ⟨a⟩) (p.leg j) g).inv ≫ (p.compare a).hom ▷ g) →
    ∃! θ : f ⟶ g, ∀ i : J, p.leg i ◁ θ = η i)

end HodgeAtoms
