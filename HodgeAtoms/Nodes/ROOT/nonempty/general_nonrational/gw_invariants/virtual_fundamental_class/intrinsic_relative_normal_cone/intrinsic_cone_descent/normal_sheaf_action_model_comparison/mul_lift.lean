module

import StacksFrontier.CategoryTheory.Bicategory.CoGrothendieckInverseImage
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.native_scaled
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.scalar_action.native_point_iso
public noncomputable section

open CategoryTheory Opposite Bicategory
open Pseudofunctor.CoGrothendieck (map forget)

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- Lift an isomorphism of projected points and compute the scaled composite after flattening. -/
theorem normalNativeLiftScaled {C : Type 1} [Category.{0} C]
    {R : Cᵒᵖ ⥤ CommRingCat.{1}}
    {X : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{1, 2}}
    {P : LocallyDiscrete X.CoGrothendieckᵒᵖ ⥤ᵖ Cat.{1, 2}}
    {J : GrothendieckTopology X.CoGrothendieck}
    {hR : Presheaf.IsSheaf J ((forget X).op ⋙ R)}
    (L : StructureSheafLinearPicardStack J ⟨(forget X).op ⋙ R, hR⟩ P)
    (a b : (TauCeti.Stack.twoFiberProduct.{2,1,0,1}
      (scalarProdSnd R X) (totalStackProj P)).CoGrothendieck) :
    let Q := map (TauCeti.Stack.twoFiberProduct.snd.{2,1,0,1}
      (scalarProdSnd R X) (totalStackProj P))
    let A := map (nativeScalarAction L)
    let T := totalStackComparison P
    ∀ (e : Q.obj a ≅ Q.obj b) (x y : P.CoGrothendieck) (f : x ⟶ y)
      (r : R.obj (op x.base.base)) (s : R.obj (op y.base.base)) (h : r = R.map f.base.base.op s)
      (z : (totalStack P).CoGrothendieck) (g : z ⟶ A.obj a)
      (k : T.obj z ⟶ (⟨x.base, (L.scalar x.base r).obj x.fiber⟩ : P.CoGrothendieck)),
      T.obj (Q.obj a) = x → T.obj (Q.obj b) = y → HEq (T.map e.hom) f →
      HEq a.fiber.fst.1.as r → HEq b.fiber.fst.1.as s → HEq (T.map g) k →
      ∃ u : a ≅ b, Q.map u.hom = e.hom ∧
        HEq (T.map g ≫ T.map (A.map u.hom)) (k ≫ normalPicardScaledArrowFrom L f s r h) := by
  intro Q A T e x y f r s h z g k hx hy hf hr hs hk
  subst x y
  cases eq_of_heq hf
  cases eq_of_heq hs
  cases eq_of_heq hr
  cases eq_of_heq hk
  have ib : IsIso e.hom.base :=
    inferInstanceAs (IsIso ((forget (totalStack P)).map e.hom))
  have iff' := Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.isIso_fiber_of_isIso e.hom
  have hb : (T.map e.hom).base.base = e.hom.base := by
    have hh := Functor.congr_hom (totalStackComparison_over P) e.hom
    erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id] at hh
    exact congrArg (fun k => k.base) hh
  have hh : a.fiber.fst.1.as = R.map e.hom.base.op b.fiber.fst.1.as := by
    rw [← hb]
    exact h
  obtain ⟨u,hu⟩ := HodgeAtoms.exists_scalarPoint_iso (R := R) (totalStackProj P)
    a.fiber b.fiber e.hom ib iff' b.fiber.fst.1.as rfl hh
  refine ⟨u,hu,?_⟩
  obtain ⟨hr',hm⟩ := normalNativeScaledMap L u.hom
  have helper (l : Q.obj a ⟶ Q.obj b) (hl : l = e.hom)
      (hr'' : a.fiber.fst.1.as = R.map (T.map l).base.base.op b.fiber.fst.1.as) :
      normalPicardScaledArrowFrom L (T.map l) b.fiber.fst.1.as a.fiber.fst.1.as hr'' =
        normalPicardScaledArrowFrom L (T.map e.hom) b.fiber.fst.1.as a.fiber.fst.1.as h := by
    subst l
    rfl
  exact heq_of_eq (congrArg (T.map g ≫ ·) (hm.trans (helper _ hu hr')))

end HodgeAtoms.Stack
