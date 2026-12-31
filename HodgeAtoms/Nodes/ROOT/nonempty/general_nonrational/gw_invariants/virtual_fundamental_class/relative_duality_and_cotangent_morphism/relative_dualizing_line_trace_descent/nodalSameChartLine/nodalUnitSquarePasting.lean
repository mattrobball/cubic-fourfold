module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.chart_public.isIsoRightAdjointSquareHcomp

public section
open CategoryTheory HodgeAtoms.Stack
open scoped Bicategory
namespace HodgeAtoms
open Bicategory

theorem nodalUnitSquarePasting {B : Type*} [Bicategory B] {C T X S : B}
    {p : C ⟶ T} {x : C ⟶ X} {s : T ⟶ S} {f : X ⟶ S}
    {i : C ⟶ C} {j : T ⟶ T} (hi : i = 𝟙 C) (hj : j = 𝟙 T)
    (a : x ≫ f ≅ p ≫ s) (b : i ≫ p ≅ p ≫ j)
    (hb : Subsingleton (i ≫ p ⟶ p ≫ j)) :
    whiskerRightIso (whiskerRightIso (eqToIso hi) x ≪≫ λ_ x) f ≪≫ a =
      (@asIso _ _ _ _ (rightAdjointSquare.hcomp a.hom b.hom)
        (isIsoRightAdjointSquareHcomp a.hom b.hom)) ≪≫
        whiskerLeftIso p (whiskerRightIso (eqToIso hj) s ≪≫ λ_ s) := by
  subst i j
  have he : b = (Bicategory.leftUnitor p) ≪≫ (Bicategory.rightUnitor p).symm := Iso.ext (hb.elim _ _)
  subst b
  apply Iso.ext
  simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, eqToIso.hom,
    eqToHom_refl, id_whiskerRight, Category.id_comp, asIso_hom, rightAdjointSquare.hcomp,
    Iso.symm_hom]
  bicategory

end HodgeAtoms
