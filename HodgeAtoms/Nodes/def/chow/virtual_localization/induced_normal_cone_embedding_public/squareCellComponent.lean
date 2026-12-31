module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf3.slice_modification_total_naturality
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry Bicategory MonoidalCategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The component at an object `y` of `W` of an invertible modification filling a square
`W ⟶ F`, `F ⟶ X`, `W ⟶ Z`, `Z ⟶ X`, as an arrow of the total category of `X`. -/
@[expose]
def squareCellComponent {W F Z X : StackInGroupoids.{u}}
    (pW : W.toSchPseudofunctor ⟶ F.toSchPseudofunctor)
    (f : F.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (w : W.toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
    (pZ : Z.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (cell : pW ≫ f ≅ w ≫ pZ) (y : Pseudofunctor.CoGrothendieck W.toSchPseudofunctor) :
    (Pseudofunctor.CoGrothendieck.map f).obj ((Pseudofunctor.CoGrothendieck.map pW).obj y) ⟶
      (Pseudofunctor.CoGrothendieck.map pZ).obj ((Pseudofunctor.CoGrothendieck.map w).obj y) :=
  (Pseudofunctor.CoGrothendieck.mapCompIso pW f).inv.app y ≫
    (totalModificationComponent cell y).hom ≫
    (Pseudofunctor.CoGrothendieck.mapCompIso w pZ).hom.app y



end HodgeAtoms.Stack
