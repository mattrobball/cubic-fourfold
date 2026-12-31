module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero

public section

open CategoryTheory Limits

namespace HodgeAtoms

/-- A change of variables that takes each monomial to a multiple of itself and
fixes the constant term preserves the mean. The coefficient on the target
may include a comparison map between the two pullbacks. -/
theorem monomialMean_baseChange
    {C D E B : Type*} [Category* C] [Category* D] [Category* E] [Category* B]
    [HasZeroMorphisms C] [HasZeroMorphisms E]
    {P : C ⥤ D} {R : D ⥤ C} (a : P ⊣ R)
    {Q : E ⥤ B} {S : B ⥤ E} (b : Q ⊣ S)
    (F : C ⥤ E) [F.PreservesZeroMorphisms] (H : D ⥤ B) (θ : F ⋙ Q ≅ P ⋙ H)
    {I : Type*} [One I] [DecidableEq I] {X Y : C} {Z : E}
    (c : F.obj Y ⟶ Z)
    (s : I → (P.obj Y ⟶ P.obj Y)) (t : I → (Q.obj Z ⟶ Q.obj Z))
    (r : R.obj (P.obj Y) ⟶ Y) (r' : S.obj (Q.obj Z) ⟶ Z)
    (hr : ∀ i, a.homEquiv _ _ (s i) ≫ r = if i = 1 then 𝟙 Y else 0)
    (hr' : ∀ i, b.homEquiv _ _ (t i) ≫ r' = if i = 1 then 𝟙 Z else 0)
    (hext : ∀ f g : F.obj (R.obj (P.obj Y)) ⟶ Z,
      (∀ i, F.map (a.homEquiv _ _ (s i)) ≫ f = F.map (a.homEquiv _ _ (s i)) ≫ g) → f = g)
    (w : I → (F.obj Y ⟶ Z)) (hw : w 1 = c)
    (h : ∀ i, θ.hom.app Y ≫ H.map (s i) ≫ θ.inv.app Y ≫ Q.map c =
      Q.map (w i) ≫ t i) (α : P.obj X ⟶ P.obj Y) :
    b.homEquiv _ _ (θ.hom.app X ≫ H.map α ≫ θ.inv.app Y ≫ Q.map c) ≫ r' =
      F.map (a.homEquiv _ _ α ≫ r) ≫ c := by
  let T := R.obj (P.obj Y)
  let ev := a.counit.app (P.obj Y)
  let v : Q.obj (F.obj T) ⟶ Q.obj Z :=
    θ.hom.app T ≫ H.map ev ≫ θ.inv.app Y ≫ Q.map c
  have fac : ∀ {U : C} (f : P.obj U ⟶ P.obj Y),
      Q.map (F.map (a.homEquiv _ _ f)) ≫ v =
        θ.hom.app U ≫ H.map f ≫ θ.inv.app Y ≫ Q.map c := by
    intro U f
    have hn : Q.map (F.map (a.homEquiv _ _ f)) ≫ θ.hom.app T =
        θ.hom.app U ≫ H.map (P.map (a.homEquiv _ _ f)) :=
      θ.hom.naturality _
    have hf : P.map (a.homEquiv _ _ f) ≫ ev = f :=
      (a.homEquiv U (P.obj Y)).symm_apply_apply f
    dsimp only [v]
    rw [reassoc_of% hn, ← H.map_comp_assoc, hf]
  have hv : b.homEquiv _ _ v ≫ r' = F.map r ≫ c := by
    apply hext
    intro i
    rw [← Category.assoc, ← b.homEquiv_naturality_left, fac, h,
      b.homEquiv_naturality_left, Category.assoc, hr', ← F.map_comp_assoc, hr]
    by_cases hi : i = 1
    · rw [if_pos hi, if_pos hi, F.map_id, Category.id_comp, Category.comp_id, hi, hw]
    · rw [if_neg hi, if_neg hi, F.map_zero, comp_zero, zero_comp]
  rw [← fac α, b.homEquiv_naturality_left, Category.assoc, hv, F.map_comp, Category.assoc]

end HodgeAtoms
