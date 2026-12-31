module

public import Mathlib.CategoryTheory.Bicategory.Basic
import Mathlib.CategoryTheory.EqToHom

public section
open CategoryTheory CategoryTheory.Bicategory
open scoped Bicategory

namespace HodgeAtoms.Stack

/-- At a single attaching point, paste the centre and arm comparisons with the two
diagonal identities to put both evaluations in the same target coordinate. -/
theorem bigJFixed_join_cells {B : Type*} [Bicategory B]
    {U P C A M F Y D E : B}
    {g : U ⟶ P} {y : P ⟶ C} {p : P ⟶ A}
    {xc : U ⟶ C} {wa : U ⟶ A} {xa : U ⟶ M} {incl : A ⟶ M}
    {centre value : C ⟶ F} {endpoint : A ⟶ F} {ev : M ⟶ Y}
    {u : U ⟶ D} {i : F ⟶ Y} {pr : D ⟶ F} {J : D ⟶ E} {r : E ⟶ Y}
    {t₁ t₂ : P ⟶ F}
    (cC : Nonempty (g ≫ y ≅ xc)) (cA : Nonempty (g ≫ p ≅ wa))
    (cI : Nonempty (wa ≫ incl ≅ xa))
    (evs : Nonempty (incl ≫ ev ≅ endpoint ≫ i))
    (hcentre : centre = value)
    (v₁ : p ≫ endpoint = t₁) (v₂ : y ≫ centre = t₂)
    (d₁ : g ≫ t₁ = u ≫ pr) (d₂ : g ≫ t₂ = u ≫ pr)
    (hJ : pr ≫ i = J ≫ r) :
    Nonempty (xc ≫ value ≫ i ≅ (u ≫ J) ≫ r) ∧
    Nonempty (xa ≫ ev ≅ (u ≫ J) ≫ r) := by
  subst value
  have coord : (u ≫ pr) ≫ i ≅ (u ≫ J) ≫ r :=
    associator u pr i ≪≫ whiskerLeftIso u (eqToIso hJ) ≪≫ (associator u J r).symm
  have left : xc ≫ centre ≅ u ≫ pr :=
    whiskerRightIso cC.some.symm centre ≪≫ associator g y centre ≪≫
      whiskerLeftIso g (eqToIso v₂) ≪≫ eqToIso d₂
  have right : wa ≫ endpoint ≅ u ≫ pr :=
    whiskerRightIso cA.some.symm endpoint ≪≫ associator g p endpoint ≪≫
      whiskerLeftIso g (eqToIso v₁) ≪≫ eqToIso d₁
  exact ⟨⟨(associator xc centre i).symm ≪≫ whiskerRightIso left i ≪≫ coord⟩,
    ⟨whiskerRightIso cI.some.symm ev ≪≫ associator wa incl ev ≪≫
      whiskerLeftIso wa evs.some ≪≫ (associator wa endpoint i).symm ≪≫
      whiskerRightIso right i ≪≫ coord⟩⟩

end HodgeAtoms.Stack
