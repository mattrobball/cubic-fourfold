module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.native_scaled

public noncomputable section

open CategoryTheory Opposite Bicategory
open Pseudofunctor.CoGrothendieck (map forget)

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- A native domain arrow above an equality acts by transport after flattening. -/
theorem normalNativeScaledEqToHom {C : Type 1} [Category.{0} C]
    {R : Cᵒᵖ ⥤ CommRingCat.{1}}
    {X : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{1, 2}}
    {P : LocallyDiscrete X.CoGrothendieckᵒᵖ ⥤ᵖ Cat.{1, 2}}
    {J : GrothendieckTopology X.CoGrothendieck}
    {hR : Presheaf.IsSheaf J ((forget X).op ⋙ R)}
    (L : StructureSheafLinearPicardStack J ⟨(forget X).op ⋙ R, hR⟩ P)
    {a b : (TauCeti.Stack.twoFiberProduct.{2,1,0,1}
      (scalarProdSnd R X) (totalStackProj P)).CoGrothendieck} (f : a ⟶ b) :
    let Q := map (TauCeti.Stack.twoFiberProduct.snd.{2,1,0,1}
      (scalarProdSnd R X) (totalStackProj P))
    let U := map (nativeScalarAction L) ⋙ totalStackComparison P
    ∀ (e : Q.obj a = Q.obj b), Q.map f = eqToHom e →
      ∀ (d : U.obj a = U.obj b), U.map f = eqToHom d := by
  intro Q U e hf d
  have aux (x y : P.CoGrothendieck) (g : x ⟶ y) (r : R.obj (op x.base.base))
      (s : R.obj (op y.base.base)) (h : r = R.map g.base.base.op s)
      (i : x = y) (hg : g = eqToHom i)
      (j : (⟨x.base, (L.scalar x.base r).obj x.fiber⟩ : P.CoGrothendieck) =
          ⟨y.base, (L.scalar y.base s).obj y.fiber⟩) :
      normalPicardScaledArrowFrom L g s r h = eqToHom j := by
    subst y g
    have hr : r = s := by
      rw [eqToHom_refl] at h
      exact h.trans (by change R.map (𝟙 (op x.base.base)) s = s; rw [R.map_id]; rfl)
    subst s
    exact normalPicardScaledArrowFrom_id L x r h
  obtain ⟨h, hmap⟩ := normalNativeScaledMap L f
  exact hmap.trans (aux _ _ _ _ _ h (congrArg (totalStackComparison P).obj e)
    (by change (totalStackComparison P).map (Q.map f) = _; rw [hf, eqToHom_map]) d)

end HodgeAtoms.Stack
