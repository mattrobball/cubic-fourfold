module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

public section
open CategoryTheory CategoryTheory.Bicategory
open scoped Bicategory
namespace HodgeAtoms

theorem nodalSquarePastingAssoc {B : Type*} [Bicategory B] {C T X S Y U Z V : B}
    {q : C ⟶ T} {x : C ⟶ Y} {t : T ⟶ U} {f : X ⟶ S}
    {k : Y ⟶ X} {g : U ⟶ S} {p : Y ⟶ U} {u : Z ⟶ C} {v : V ⟶ T} {r : Z ⟶ V}
    (a : k ≫ f ⟶ p ≫ g) (b : x ≫ p ⟶ q ≫ t) (c : u ≫ q ⟶ r ≫ v) :
    (α_ u x k).hom ▷ f ≫ rightAdjointSquare.hcomp (rightAdjointSquare.hcomp a b) c =
      rightAdjointSquare.hcomp a (rightAdjointSquare.hcomp b c) ≫ r ◁ (α_ v t g).hom := by
  unfold rightAdjointSquare.hcomp
  bicategory

end HodgeAtoms
