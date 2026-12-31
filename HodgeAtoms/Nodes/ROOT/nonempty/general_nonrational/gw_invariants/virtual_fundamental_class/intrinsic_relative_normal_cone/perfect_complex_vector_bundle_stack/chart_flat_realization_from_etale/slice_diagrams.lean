module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.NatIso

public section

namespace HodgeAtoms.Stack

open CategoryTheory

variable {A A' B B' : Type*} [Category* A] [Category* A'] [Category* B] [Category* B']
  {Lv : A ⥤ B} {LA : A' ⥤ B'} {rE oE : A ⥤ A'} {rF oF : B ⥤ B'}

/-- Two comparisons over a square of functors, compatible with a morphism of charts, are compatible
with each other after composition with the projection. -/
theorem slice_comparison_natural (eE : rE ≅ oE) (eF : rF ≅ oF) (α : rE ⋙ LA ≅ Lv ⋙ rF)
    {X X' : A} {Y Y' : B} (a : Lv.obj X ⟶ Y) (a' : Lv.obj X' ⟶ Y') (m : X' ⟶ X) (n : Y' ⟶ Y)
    (hmn : Lv.map m ≫ a = a' ≫ n)
    {P P' : A'} {Q Q' : B'} (π : P ⟶ oE.obj X) (π' : P' ⟶ oE.obj X')
    (κ : Q ⟶ oF.obj Y) (κ' : Q' ⟶ oF.obj Y') (ρ : LA.obj P ⟶ Q) (ρ' : LA.obj P' ⟶ Q')
    (hρ : ρ ≫ κ = LA.map (π ≫ eE.inv.app X) ≫ α.hom.app X ≫ rF.map a ≫ eF.hom.app Y)
    (hρ' : ρ' ≫ κ' = LA.map (π' ≫ eE.inv.app X') ≫ α.hom.app X' ≫ rF.map a' ≫ eF.hom.app Y')
    (k : P' ⟶ P) (l : Q' ⟶ Q) (hk : k ≫ π = π' ≫ oE.map m) (hl : l ≫ κ = κ' ≫ oF.map n) :
    (LA.map k ≫ ρ) ≫ κ = (ρ' ≫ l) ≫ κ := by
  have h1 : rE.map m ≫ eE.hom.app X = eE.hom.app X' ≫ oE.map m := eE.hom.naturality m
  have h2 : eE.inv.app X' ≫ rE.map m = oE.map m ≫ eE.inv.app X := (eE.inv.naturality m).symm
  have h3 : LA.map (rE.map m) ≫ α.hom.app X = α.hom.app X' ≫ rF.map (Lv.map m) :=
    α.hom.naturality m
  have h4 : rF.map n ≫ eF.hom.app Y = eF.hom.app Y' ≫ oF.map n := eF.hom.naturality n
  calc (LA.map k ≫ ρ) ≫ κ
      = LA.map ((k ≫ π) ≫ eE.inv.app X) ≫ α.hom.app X ≫ rF.map a ≫ eF.hom.app Y := by
        rw [Category.assoc, hρ, ← Functor.map_comp_assoc, Category.assoc]
    _ = LA.map (π' ≫ eE.inv.app X' ≫ rE.map m) ≫ α.hom.app X ≫ rF.map a ≫ eF.hom.app Y := by
        rw [hk, h2, Category.assoc]
    _ = LA.map (π' ≫ eE.inv.app X') ≫ (LA.map (rE.map m) ≫ α.hom.app X) ≫ rF.map a ≫
          eF.hom.app Y := by
        simp only [Functor.map_comp, Category.assoc]
    _ = LA.map (π' ≫ eE.inv.app X') ≫ α.hom.app X' ≫ rF.map (Lv.map m ≫ a) ≫ eF.hom.app Y := by
        rw [h3]; simp only [Functor.map_comp, Category.assoc]
    _ = (LA.map (π' ≫ eE.inv.app X') ≫ α.hom.app X' ≫ rF.map a' ≫ eF.hom.app Y') ≫
          oF.map n := by
        rw [hmn]; simp only [Functor.map_comp, Category.assoc, h4]
    _ = (ρ' ≫ l) ≫ κ := by rw [← hρ', Category.assoc, Category.assoc, hl]

/-- The comparison over a chart carries the structure map of the slice to the structure map of the
whole space. -/
theorem slice_comparison_structure (eE : rE ≅ oE) (eF : rF ≅ oF) (α : rE ⋙ LA ≅ Lv ⋙ rF)
    {X : A} {Y : B} (a : Lv.obj X ⟶ Y) (c : Y ⟶ Lv.obj X) (hc : a ≫ c = 𝟙 _)
    {P : A'} {Q : B'} (π : P ⟶ oE.obj X) (κ : Q ⟶ oF.obj Y) (ρ : LA.obj P ≅ Q)
    (hρ : ρ.hom ≫ κ = LA.map (π ≫ eE.inv.app X) ≫ α.hom.app X ≫ rF.map a ≫ eF.hom.app Y)
    {R : A} {T : B} (s : X ⟶ R) (κv : Lv.obj R ⟶ T) (κS : LA.obj (oE.obj R) ⟶ oF.obj T)
    (hsq : α.hom.app R ≫ rF.map κv ≫ eF.hom.app T = LA.map (eE.hom.app R) ≫ κS) :
    ρ.inv ≫ LA.map (π ≫ oE.map s) ≫ κS = κ ≫ oF.map (c ≫ Lv.map s ≫ κv) := by
  rw [Iso.inv_comp_eq, ← Category.assoc, hρ]
  have h2 : eE.inv.app X ≫ rE.map s = oE.map s ≫ eE.inv.app R := (eE.inv.naturality s).symm
  have h3 : LA.map (rE.map s) ≫ α.hom.app R = α.hom.app X ≫ rF.map (Lv.map s) :=
    α.hom.naturality s
  have h4 : rF.map (c ≫ Lv.map s ≫ κv) ≫ eF.hom.app T =
      eF.hom.app Y ≫ oF.map (c ≫ Lv.map s ≫ κv) := eF.hom.naturality _
  have h5 : a ≫ c ≫ Lv.map s ≫ κv = Lv.map s ≫ κv := by rw [reassoc_of% hc]
  symm
  calc (LA.map (π ≫ eE.inv.app X) ≫ α.hom.app X ≫ rF.map a ≫ eF.hom.app Y) ≫
        oF.map (c ≫ Lv.map s ≫ κv)
      = LA.map (π ≫ eE.inv.app X) ≫ α.hom.app X ≫ rF.map (a ≫ c ≫ Lv.map s ≫ κv) ≫
          eF.hom.app T := by
        rw [Category.assoc, Category.assoc, Category.assoc, ← h4, ← Functor.map_comp_assoc]
    _ = LA.map (π ≫ eE.inv.app X) ≫ (α.hom.app X ≫ rF.map (Lv.map s)) ≫ rF.map κv ≫
          eF.hom.app T := by
        rw [h5]; simp only [Functor.map_comp, Category.assoc]
    _ = LA.map (π ≫ eE.inv.app X ≫ rE.map s) ≫ α.hom.app R ≫ rF.map κv ≫ eF.hom.app T := by
        rw [← h3]; simp only [Functor.map_comp, Category.assoc]
    _ = LA.map ((π ≫ oE.map s) ≫ eE.inv.app R) ≫ LA.map (eE.hom.app R) ≫ κS := by
        rw [h2, hsq, Category.assoc]
    _ = LA.map (π ≫ oE.map s) ≫ κS := by
        rw [← Functor.map_comp_assoc, Category.assoc, Iso.inv_hom_id_app, Category.comp_id]

end HodgeAtoms.Stack
