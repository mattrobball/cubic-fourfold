module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Functor.Category

public section

open CategoryTheory

namespace HodgeAtoms

/-- Categorical diagram chase combining a section base-change equation, naturality of pushforward
base change, pasting along a composite, and compatibility of the identity unit. -/
theorem projectiveResidue_sectionChase
    {C D E F : Type*} [Category* C] [Category* D] [Category* E] [Category* F]
    (Lv : C ⥤ D) (Rp : E ⥤ C) (Rp' : F ⥤ D) (Lh : E ⥤ F)
    {O A : C} {O' A' : D} {S T : E} {S' T' : F}
    (u : O ⟶ A) (c : A ⟶ Rp.obj S) (ρ : S ⟶ T)
    (u' : O' ⟶ A') (c' : A' ⟶ Rp'.obj S') (ρ' : S' ⟶ T')
    (e : Lv.obj O ⟶ O') (bcId : Lv.obj A ⟶ A')
    (bcP_S : Lv.obj (Rp.obj S) ⟶ Rp'.obj (Lh.obj S))
    (bcP_T : Lv.obj (Rp.obj T) ⟶ Rp'.obj (Lh.obj T))
    (bcσ : Lh.obj S ⟶ S') (θ : Lh.obj T ⟶ T')
    (h1 : bcσ ≫ ρ' = Lh.map ρ ≫ θ)
    (hnat : Lv.map (Rp.map ρ) ≫ bcP_T = bcP_S ≫ Rp'.map (Lh.map ρ))
    (hpaste : bcId ≫ c' = Lv.map c ≫ bcP_S ≫ Rp'.map bcσ)
    (hunit : Lv.map u ≫ bcId = e ≫ u') :
    Lv.map (u ≫ c ≫ Rp.map ρ) ≫ bcP_T ≫ Rp'.map θ = e ≫ u' ≫ c' ≫ Rp'.map ρ' := by
  calc
    Lv.map (u ≫ c ≫ Rp.map ρ) ≫ bcP_T ≫ Rp'.map θ
      = Lv.map u ≫ Lv.map c ≫ (Lv.map (Rp.map ρ) ≫ bcP_T) ≫ Rp'.map θ := by
        simp only [Functor.map_comp, Category.assoc]
    _ = Lv.map u ≫ Lv.map c ≫ bcP_S ≫ Rp'.map (Lh.map ρ ≫ θ) := by
        rw [hnat]
        simp only [Functor.map_comp, Category.assoc]
    _ = Lv.map u ≫ (Lv.map c ≫ bcP_S ≫ Rp'.map bcσ) ≫ Rp'.map ρ' := by
        rw [← h1]
        simp only [Functor.map_comp, Category.assoc]
    _ = (Lv.map u ≫ bcId) ≫ c' ≫ Rp'.map ρ' := by
        rw [← hpaste]
        simp only [Category.assoc]
    _ = e ≫ u' ≫ c' ≫ Rp'.map ρ' := by
        rw [hunit]
        simp only [Category.assoc]

/-- Heterogeneous congruence for `(α.app X ≫ g) ≫ r` along an equality of objects `X = Y`. -/
theorem natTrans_app_comp_right_heq_of_obj_eq {C' D' : Type*} [Category* C'] [Category* D']
    {F G : C' ⥤ D'} (α : F ⟶ G) {X Y : C'} (hXY : X = Y)
    {A B : D'} (g : G.obj X ⟶ A) (g' : G.obj Y ⟶ A) (hg : HEq g g') (r : A ⟶ B) :
    HEq ((α.app X ≫ g) ≫ r) ((α.app Y ≫ g') ≫ r) := by
  subst hXY
  cases eq_of_heq hg
  exact HEq.rfl

end HodgeAtoms
