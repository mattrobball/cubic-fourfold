module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.grothendieck_cocartesian_factor

@[expose] public noncomputable section

open CategoryTheory
open scoped Bicategory

namespace HodgeAtoms

universe v₁ v₂ v₃ u₁ u₂ u₃

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- Transport an object of the cone-point fibre along the legs of a
cone. The diagram maps and its marked cone are the cocartesian factors. -/
@[blueprint "grothendieck_diagram_from_cone_point"]
def grothendieckDiagramFromConePoint {C : Type u₁} [Category.{v₁} C]
    {I : Type u₂} [Category.{v₂} I] (A : LocallyDiscrete C ⥤ᵖ Cat.{v₃,u₃})
    (b : I ⥤ C) {c : C} (u : (Functor.const I).obj c ⟶ b) (x : A.obj ⟨c⟩) :
    let a : A.Grothendieck := ⟨c,x⟩
    let y (i : I) : A.Grothendieck := ⟨b.obj i, (A.map (u.app i).toLoc).toFunctor.obj x⟩
    let leg (i : I) : a ⟶ y i := ⟨u.app i,𝟙 _⟩
    {L : {F : I ⥤ A.Grothendieck // F ⋙ Pseudofunctor.Grothendieck.forget A = b ∧ ∀ i, F.obj i = y i} //
      ∀ {i j : I} (f : i ⟶ j), (leg i ≫ eqToHom (L.property.2 i).symm) ≫ L.val.map f =
        leg j ≫ eqToHom (L.property.2 j).symm} := by
  intro a y leg
  have law {i j : I} (f : i ⟶ j) : u.app j = u.app i ≫ b.map f :=
    (Category.id_comp _).symm.trans (u.naturality f)
  have (i : I) : IsIso (leg i).fiber := inferInstanceAs (IsIso (𝟙 _))
  let m {i j : I} (f : i ⟶ j) :=
    grothendieckCocartesianFactor (leg i) (b.map f) (leg j) (law f)
  let L : I ⥤ A.Grothendieck :=
    { obj := y
      map := fun f => (m f).val
      map_id := fun i => ((m (𝟙 i)).property.2.2 (𝟙 (y i)) (b.map_id i).symm
        (Category.comp_id _)).symm
      map_comp := fun {i j k} f g => by
        apply Eq.symm
        apply (m (f ≫ g)).property.2.2
        · change (m f).val.base ≫ (m g).val.base = b.map (f ≫ g)
          rw [(m f).property.1, (m g).property.1, b.map_comp]
        · change leg i ≫ (m f).val ≫ (m g).val = leg k
          rw [← Category.assoc, (m f).property.2.1, (m g).property.2.1] }
  have overBase : L ⋙ Pseudofunctor.Grothendieck.forget A = b := by
    refine Functor.ext (F := L ⋙ Pseudofunctor.Grothendieck.forget A) (G := b) (fun _ => rfl) ?_
    intro i j f
    change (m f).val.base = 𝟙 (b.obj i) ≫ b.map f ≫ 𝟙 (b.obj j)
    rw [Category.id_comp, Category.comp_id]
    exact (m f).property.1
  refine ⟨⟨L,overBase,fun _ => rfl⟩,?_⟩
  intro i j f
  simpa only [eqToHom_refl, Category.comp_id] using (m f).property.2.1

end HodgeAtoms
