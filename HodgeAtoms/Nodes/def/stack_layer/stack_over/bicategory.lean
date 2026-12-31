module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.Hom

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The bicategory of stacks over a scheme `S`: objects are stacks over `S`, 1-morphisms are
morphisms of stacks over `S`, and 2-morphisms are modifications of the underlying strong
transformations. -/
@[blueprint "def.stack_layer.stack_over.bicategory"]
instance stackOverBicategory (S : Scheme.{u}) : Bicategory (StackOver S) := by
  let toMap {X Y : StackOver S} (f : StackOver.Hom X Y) :
      X.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor :=
    CategoryTheory.Over.Hom.left f
  letI instCS : CategoryStruct (StackOver S) :=
    { Hom := fun X Y => StackOver.Hom X Y
      id := fun X => 𝟙 (StackOver.toOver X)
      comp := fun {X Y Z} f g =>
        @CategoryStruct.comp (Over (schemeStack S)) inferInstance X.toOver Y.toOver Z.toOver f g }
  letI instHC (X Y : StackOver S) : Category (X ⟶ Y) :=
    show Category (InducedCategory _ (@toMap X Y)) from inferInstance
  let whiskerLeft {a b c : StackOver S} (f : a ⟶ b) {g h : b ⟶ c}
      (η : g ⟶ h) : f ≫ g ⟶ f ≫ h :=
    InducedCategory.homMk (F := @toMap a c) (X := f ≫ g) (Y := f ≫ h)
      (toMap f ◁ InducedCategory.Hom.hom (F := @toMap b c) η)
  let whiskerRight {a b c : StackOver S} {f g : a ⟶ b} (η : f ⟶ g)
      (h : b ⟶ c) : f ≫ h ⟶ g ≫ h :=
    InducedCategory.homMk (F := @toMap a c) (X := f ≫ h) (Y := g ≫ h)
      (InducedCategory.Hom.hom (F := @toMap a b) η ▷ toMap h)
  let associator {a b c d : StackOver S} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
      (f ≫ g) ≫ h ≅ f ≫ g ≫ h :=
    InducedCategory.isoMk (F := @toMap a d) (X := (f ≫ g) ≫ h) (Y := f ≫ g ≫ h)
      (α_ (toMap f) (toMap g) (toMap h))
  let leftUnitor {a b : StackOver S} (f : a ⟶ b) : 𝟙 a ≫ f ≅ f :=
    InducedCategory.isoMk (F := @toMap a b) (X := 𝟙 a ≫ f) (Y := f) (λ_ (toMap f))
  let rightUnitor {a b : StackOver S} (f : a ⟶ b) : f ≫ 𝟙 b ≅ f :=
    InducedCategory.isoMk (F := @toMap a b) (X := f ≫ 𝟙 b) (Y := f) (ρ_ (toMap f))
  exact {
    toCategoryStruct := instCS
    homCategory := instHC
    whiskerLeft := @whiskerLeft
    whiskerRight := @whiskerRight
    associator := @associator
    leftUnitor := @leftUnitor
    rightUnitor := @rightUnitor
    whiskerLeft_id := fun f g =>
      InducedCategory.Hom.ext (Bicategory.whiskerLeft_id (toMap f) (toMap g))
    whiskerLeft_comp := fun {_ _ _} f {_ _ _} η θ =>
      InducedCategory.Hom.ext (Bicategory.whiskerLeft_comp (toMap f) η.hom θ.hom)
    id_whiskerLeft := fun {_ _ f g} η =>
      InducedCategory.Hom.ext
        (@Bicategory.id_whiskerLeft _ _ _ _ (toMap f) (toMap g) η.hom)
    comp_whiskerLeft := fun {_ _ _ _} f g {_ _} η =>
      InducedCategory.Hom.ext (Bicategory.comp_whiskerLeft (toMap f) (toMap g) η.hom)
    id_whiskerRight := fun f g =>
      InducedCategory.Hom.ext (Bicategory.id_whiskerRight (toMap f) (toMap g))
    comp_whiskerRight := fun η θ i =>
      InducedCategory.Hom.ext (Bicategory.comp_whiskerRight η.hom θ.hom (toMap i))
    whiskerRight_id := fun {_ _ f g} η =>
      InducedCategory.Hom.ext
        (@Bicategory.whiskerRight_id _ _ _ _ (toMap f) (toMap g) η.hom)
    whiskerRight_comp := fun {_ _ _ _ f f'} η g h =>
      InducedCategory.Hom.ext
        (@Bicategory.whiskerRight_comp _ _ _ _ _ _ (toMap f) (toMap f') η.hom (toMap g) (toMap h))
    whisker_assoc := fun {_ _ _ _} f {_ _} η h =>
      InducedCategory.Hom.ext (Bicategory.whisker_assoc (toMap f) η.hom (toMap h))
    whisker_exchange := fun {_ _ _ f g h i} η θ =>
      InducedCategory.Hom.ext
        (@Bicategory.whisker_exchange _ _ _ _ _ (toMap f) (toMap g) (toMap h) (toMap i) η.hom θ.hom)
    pentagon := fun f g h i =>
      InducedCategory.Hom.ext (Bicategory.pentagon (toMap f) (toMap g) (toMap h) (toMap i))
    triangle := fun f g =>
      InducedCategory.Hom.ext (Bicategory.triangle (toMap f) (toMap g)) }

end HodgeAtoms.Stack
