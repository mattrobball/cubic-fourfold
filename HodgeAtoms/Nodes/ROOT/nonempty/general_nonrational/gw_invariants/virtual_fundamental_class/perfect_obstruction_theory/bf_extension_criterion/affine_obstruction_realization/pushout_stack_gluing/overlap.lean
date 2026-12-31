module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Bicategory.Basic
public import Mathlib.CategoryTheory.EqToHom

open CategoryTheory Bicategory
namespace HodgeAtoms.Stack

/-- The comparison on the overlap induced by restriction isomorphisms on
a commuting square of 1-cells. -/
public noncomputable def pushoutOverlap {B : Type*} [Bicategory B] {X Z Y P S : B}
    {f : X ⟶ Z} {i : X ⟶ Y} {b : Z ⟶ P} {a : Y ⟶ P}
    (h : f ≫ b = i ≫ a) {q : P ⟶ S} {z : Z ⟶ S} {y : Y ⟶ S}
    (e : b ≫ q ≅ z) (d : a ≫ q ≅ y) :
    f ≫ z ≅ i ≫ y :=
    (whiskerLeftIso f e).symm ≪≫ (associator f b q).symm ≪≫
      whiskerRightIso (eqToIso h) q ≪≫ associator i a q ≪≫ whiskerLeftIso i d

/-- The overlap of two restriction isomorphisms equals the specified cell precisely
when their inverses give a commuting square with the canonical comparison. -/
public theorem pushoutOverlap_iff {B : Type*} [Bicategory B] {X Z Y P S : B}
    {f : X ⟶ Z} {i : X ⟶ Y} {b : Z ⟶ P} {a : Y ⟶ P}
    (h : f ≫ b = i ≫ a) {q : P ⟶ S} {z : Z ⟶ S} {y : Y ⟶ S}
    (e : b ≫ q ≅ z) (d : a ≫ q ≅ y) (γ : f ≫ z ≅ i ≫ y) :
    pushoutOverlap h e d = γ ↔
    (whiskerLeftIso f e).inv ≫ (associator f b q).inv ≫
      (whiskerRightIso (eqToIso h) q).hom ≫ (associator i a q).hom =
      γ.hom ≫ (whiskerLeftIso i d).inv := by
  unfold pushoutOverlap
  rw [Iso.eq_comp_inv, Category.assoc, Category.assoc, Category.assoc]
  exact ⟨fun w => congrArg Iso.hom w, fun w => Iso.ext w⟩

end HodgeAtoms.Stack
