module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

public section
open CategoryTheory CategoryTheory.Bicategory
open scoped Bicategory
namespace HodgeAtoms

theorem nodalRightUnitPasting {B : Type*} [Bicategory B] {C T X S : B}
    {q : C ⟶ T} {x : C ⟶ X} {t : T ⟶ S} {f : X ⟶ S}
    (b : x ≫ f ⟶ q ≫ t) :
    (ρ_ x).hom ▷ f ≫ b =
      rightAdjointSquare.hcomp ((λ_ f).hom ≫ (ρ_ f).inv) b ≫ q ◁ (ρ_ t).hom := by
  unfold rightAdjointSquare.hcomp
  bicategory

end HodgeAtoms
