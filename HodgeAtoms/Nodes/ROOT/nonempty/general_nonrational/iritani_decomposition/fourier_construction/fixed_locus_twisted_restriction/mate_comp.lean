module
public import Mathlib.CategoryTheory.Adjunction.Basic

public section
open CategoryTheory
namespace HodgeAtoms.Stack

/-- Descent of a pasted pair of arrows can be computed by descending
each arrow and then composing. The coefficients may be any site objects. -/
theorem bigJFixed_mate_comp
    {A B C D E F : Type*} [Category* A] [Category* B] [Category* C]
    [Category* D] [Category* E] [Category* F]
    {U : A ⥤ D} {V : B ⥤ E} {W : C ⥤ F} {R : D ⥤ A} {S : E ⥤ B} {T : F ⥤ C}
    (a : U ⊣ R) (b : V ⊣ S) (c : W ⊣ T)
    {H : A ⥤ B} {I : B ⥤ C} {J : A ⥤ C} {P : D ⥤ E} {Q : E ⥤ F} {N : D ⥤ F}
    (u : H ⋙ V ≅ U ⋙ P) (v : I ⋙ W ≅ V ⋙ Q) (w : J ⋙ W ≅ U ⋙ N)
    (j : J ≅ H ⋙ I) (n : P ⋙ Q ≅ N)
    {X : D} {Y : E} {Z : F} (p : P.obj X ⟶ Y) (q : Q.obj Y ⟶ Z) (r : N.obj X ⟶ Z)
    (hr : r = n.inv.app X ≫ Q.map p ≫ q)
    (hw : w.hom.app (R.obj X) = W.map (j.hom.app (R.obj X)) ≫
      v.hom.app (H.obj (R.obj X)) ≫ Q.map (u.hom.app (R.obj X)) ≫ n.hom.app _) :
    c.homEquiv _ _ (w.hom.app (R.obj X) ≫ N.map (a.counit.app X) ≫ r) =
      j.hom.app (R.obj X) ≫
        I.map (b.homEquiv _ _ (u.hom.app (R.obj X) ≫ P.map (a.counit.app X) ≫ p)) ≫
          c.homEquiv _ _ (v.hom.app (S.obj Y) ≫ Q.map (b.counit.app Y) ≫ q) := by
  let t := u.hom.app (R.obj X) ≫ P.map (a.counit.app X) ≫ p
  let l := b.homEquiv _ _ t
  have hl : V.map l ≫ b.counit.app Y = t :=
    (b.homEquiv_counit _ _ l).symm.trans ((b.homEquiv _ _).symm_apply_apply t)
  have hv : W.map (I.map l) ≫ v.hom.app (S.obj Y) =
      v.hom.app (H.obj (R.obj X)) ≫ Q.map (V.map l) := v.hom.naturality l
  have hn : n.hom.app _ ≫ N.map (a.counit.app X) =
      Q.map (P.map (a.counit.app X)) ≫ n.hom.app X := (n.hom.naturality _).symm
  apply (c.homEquiv _ _).symm.injective
  rw [Equiv.symm_apply_apply, c.homEquiv_naturality_left_symm,
    c.homEquiv_naturality_left_symm, Equiv.symm_apply_apply, reassoc_of% hv,
    ← Q.map_comp_assoc, hl, hw, hr]
  simp only [t, Functor.map_comp, Category.assoc, reassoc_of% hn, Iso.hom_inv_id_app_assoc]

end HodgeAtoms.Stack
