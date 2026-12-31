module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Preadditive.Biproducts
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

public section

open CategoryTheory CategoryTheory.Limits

namespace HodgeAtoms

/-- In preadditive categories with additive functors P,A and M,D,R, suppose two conjugating isomorphisms give an iterated conjugation identity for an arrow x using natural comparisons PM ≅ PR and PD ≅ AR. If x has a finite expansion in natural scalar automorphisms pulling back along M and D by the character multiplication and outer face laws and the outer scalars are independent over R, each coefficient intertwines after twisting by the inverse scalar. -/
theorem dmOrbitCompare {C E Z : Type*} [Category* C] [Category* E] [Category* Z]
    [Preadditive C] [Preadditive E] [Preadditive Z]
    (P A : C ⥤ E) (M D R : E ⥤ Z) [M.Additive] [D.Additive] [R.Additive]
    (γ : P ⋙ M ≅ P ⋙ R) (δ : P ⋙ D ≅ A ⋙ R)
    {B F : C} (b : P.obj B ≅ A.obj B) (l : P.obj F ≅ A.obj F)
    (x : P.obj B ⟶ P.obj F)
    (hx : γ.inv.app B ≫ M.map x ≫ γ.hom.app F =
      R.map b.hom ≫ δ.inv.app B ≫ D.map x ≫ δ.hom.app F ≫ R.map l.inv)
    {I : Type} (c : I → (𝟭 E ≅ 𝟭 E)) (z y : I → (𝟭 Z ≅ 𝟭 Z))
    (hd : ∀ i N, D.map ((c i).hom.app N) = (z i).hom.app (D.obj N))
    (hr : ∀ i N, R.map ((c i).hom.app N) = (y i).hom.app (R.obj N))
    (hm : ∀ i N, M.map ((c i).hom.app N) = (z i).hom.app (M.obj N) ≫ (y i).hom.app (M.obj N))
    (s : Finset I) (w : I → (B ⟶ F))
    (hw : x = ∑ i ∈ s, P.map (w i) ≫ (c i).hom.app (P.obj F))
    (hind : ∀ u : I → (P.obj B ⟶ P.obj F),
      (∑ i ∈ s, R.map (u i) ≫ (z i).hom.app (R.obj (P.obj F))) = 0 → ∀ i ∈ s, u i = 0) :
    ∀ i ∈ s, P.map (w i) ≫ l.hom = (c i).inv.app (P.obj B) ≫ b.hom ≫ A.map (w i) := by
  let u : I → (P.obj B ⟶ P.obj F) := fun i => P.map (w i) ≫ (c i).hom.app (P.obj F)
  let v := fun i => b.hom ≫ A.map (w i) ≫ l.inv
  have left (i : I) :
      γ.inv.app B ≫ M.map (u i) ≫ γ.hom.app F =
      R.map (u i) ≫ (z i).hom.app (R.obj (P.obj F)) := by
    have hn : M.map (P.map (w i)) ≫ γ.hom.app F =
        γ.hom.app B ≫ R.map (P.map (w i)) := γ.hom.naturality (w i)
    have hz (X Y : Z) (f : X ⟶ Y) : (z i).hom.app X ≫ f = f ≫ (z i).hom.app Y :=
      ((z i).hom.naturality f).symm
    have hy (X Y : Z) (f : X ⟶ Y) : (y i).hom.app X ≫ f = f ≫ (y i).hom.app Y :=
      ((y i).hom.naturality f).symm
    unfold u
    rw [M.map_comp, hm, R.map_comp, hr, Category.assoc, Category.assoc, hy, hz,
      Category.assoc (γ.hom.app F), ← Category.assoc (M.map _) (γ.hom.app F), hn]
    simp only [Category.assoc, Iso.inv_hom_id_app_assoc]
    rfl
  have right (i : I) :
      R.map b.hom ≫ δ.inv.app B ≫ D.map (u i) ≫ δ.hom.app F ≫ R.map l.inv =
      R.map (v i) ≫ (z i).hom.app (R.obj (P.obj F)) := by
    have hn : D.map (P.map (w i)) ≫ δ.hom.app F =
        δ.hom.app B ≫ R.map (A.map (w i)) := δ.hom.naturality (w i)
    have hz (X Y : Z) (f : X ⟶ Y) : (z i).hom.app X ≫ f = f ≫ (z i).hom.app Y :=
      ((z i).hom.naturality f).symm
    unfold u v
    rw [D.map_comp, hd, R.map_comp, R.map_comp, Category.assoc (D.map _), hz,
      Category.assoc (δ.hom.app F), ← Category.assoc (D.map _) (δ.hom.app F), hn]
    simp only [Category.assoc, Iso.inv_hom_id_app_assoc]
  have hh : ∀ i ∈ s, u i - v i = 0 := by
    apply hind (fun i => u i - v i)
    simp only [Functor.map_sub, Preadditive.sub_comp, Finset.sum_sub_distrib, sub_eq_zero]
    change x = ∑ i ∈ s, u i at hw
    rw [hw] at hx
    simpa only [Functor.map_sum, Preadditive.sum_comp, Preadditive.comp_sum, left, right] using hx
  intro i hi
  have h := sub_eq_zero.mp (hh i hi)
  have hn : (c i).hom.app (P.obj B) ≫ P.map (w i) = u i :=
    ((c i).hom.naturality (P.map (w i))).symm
  rw [← cancel_epi ((c i).hom.app (P.obj B)), Iso.hom_inv_id_app_assoc,
    ← Category.assoc, hn, h]
  simp [v]

end HodgeAtoms
