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

/-- The projection cells of a base change along the identity satisfy the
compatibility equation for maps into the original two-fibre product. -/
theorem identityBaseChangeProjectionCoherence {X P E T K : B}
    (c : X ⟶ X) (r : X ⟶ P) (s : P ⟶ E) (t : P ⟶ T)
    (f : E ⟶ K) (g : T ⟶ K) (κ : s ≫ f ≅ t ≫ g)
    (a : T ⟶ T) (ha : a = 𝟙 T)
    (e : c ≫ r ≫ s ≅ r ≫ s) (d : c ≫ r ≫ t ≅ (r ≫ t) ≫ a)
    (h : (whiskerRightIso e f ≪≫ α_ r s f ≪≫ whiskerLeftIso r κ ≪≫
        (α_ r t g).symm).hom =
      (α_ c (r ≫ s) f ≪≫ whiskerLeftIso c (α_ r s f) ≪≫
        whiskerLeftIso c (whiskerLeftIso r κ) ≪≫ whiskerLeftIso c (α_ r t g).symm ≪≫
        (α_ c (r ≫ t) g).symm ≪≫ whiskerRightIso d g ≪≫
        α_ (r ≫ t) a g ≪≫ whiskerLeftIso (r ≫ t)
          (eqToIso (congrArg (fun x => x ≫ g) ha) ≪≫ λ_ g)).hom) :
    (α_ c r s ≪≫ e).hom ▷ f ≫ (α_ r s f).hom ≫ r ◁ κ.hom ≫ (α_ r t g).inv =
      (α_ (c ≫ r) s f).hom ≫ (c ≫ r) ◁ κ.hom ≫ (α_ (c ≫ r) t g).inv ≫
        (α_ c r t ≪≫ d ≪≫ whiskerLeftIso (r ≫ t) (eqToIso ha) ≪≫ ρ_ (r ≫ t)).hom ▷ g := by
  subst a
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
    eqToIso_refl, Iso.refl_hom, Category.id_comp] at h ⊢
  rw [comp_whiskerRight, Category.assoc, h]
  bicategory

end HodgeAtoms.Stack
