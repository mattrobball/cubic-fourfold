module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Bicategory.Basic
public import Mathlib.CategoryTheory.EqToHom
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

public section

namespace HodgeAtoms.Stack

open CategoryTheory Bicategory

universe u v w

variable {B : Type u} [Bicategory.{w,v} B]

/-- Pasting a lifting cell along a factorization with identity closed map. -/
theorem pushoutLiftingCellCoherence {T X K U V : B}
    (a : T ⟶ T) (ha : a = 𝟙 T) (g : T ⟶ X) (p : X ⟶ K)
    (i : T ⟶ U) (j : T ⟶ V) (b : V ⟶ U) (h : U ⟶ K)
    (γ : g ≫ p ≅ i ≫ h) (δ : i ≅ j ≫ b) (θ : a ≫ i ≅ j ≫ b)
    (thin : Subsingleton (a ≫ i ⟶ j ≫ b)) :
    (eqToIso (congrArg (fun x => x ≫ g) ha) ≪≫ λ_ g).hom ▷ p ≫
        (γ ≪≫ whiskerRightIso δ h ≪≫ α_ j b h).hom =
      (α_ a g p ≪≫ whiskerLeftIso a γ ≪≫ (α_ a i h).symm ≪≫
        whiskerRightIso θ h ≪≫ α_ j b h).hom ≫ j ◁ (Iso.refl (b ≫ h)).hom := by
  subst a
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
    eqToIso_refl, Iso.refl_hom, Category.id_comp]
  rw [thin.elim θ.hom ((λ_ i).hom ≫ δ.hom)]
  bicategory

end HodgeAtoms.Stack
