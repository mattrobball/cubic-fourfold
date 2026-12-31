module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.linear_chart.native_scale
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.native_scaled
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.scaled_iso

public noncomputable section
open CategoryTheory Opposite Bicategory
open Pseudofunctor.CoGrothendieck (map forget ι)
namespace HodgeAtoms.Stack

variable {C : Type 1} [Category.{0} C]
    {R : Cᵒᵖ ⥤ CommRingCat.{1}}
    {X : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{1, 2}}
    {P : LocallyDiscrete X.CoGrothendieckᵒᵖ ⥤ᵖ Cat.{1, 2}}
    {J : GrothendieckTopology X.CoGrothendieck}
    {hR : Presheaf.IsSheaf J ((forget X).op ⋙ R)}
    (L : StructureSheafLinearPicardStack J ⟨(forget X).op ⋙ R, hR⟩ P)
    {i j : (totalStack P).CoGrothendieck}

set_option quotPrecheck false
set_option hygiene false in
local notation "NQ" => map (TauCeti.Stack.twoFiberProduct.snd.{2,1,0,1}
  (scalarProdSnd R X) (totalStackProj P))
set_option hygiene false in
local notation "NA" => map (nativeScalarAction L)
set_option hygiene false in
local notation "NT" => totalStackComparison P

variable (a : ScalarActionComparisonAt NQ NA i j)

set_option hygiene false in
local notation "val(" a ")" => R.map ((NT).map (a).projection.hom).base.base.op (a).point.fiber.fst.1.as
set_option hygiene false in
local notation "cmp(" a ")" => (chartNativeScaleData L a).choose

set_option backward.isDefEq.respectTransparency false in
/-- An arrow from the comparison point whose projection factors through an
arrow to the projected object, with a scalar heterogeneously equal to the
coordinate of its target point, has scalar pulling back along the flattened
arrow and action comparison heterogeneously equal to the flattened action. -/
theorem chartNativeScaleTarget
    {d : (TauCeti.Stack.twoFiberProduct.{2,1,0,1}
      (scalarProdSnd R X) (totalStackProj P)).CoGrothendieck}
    (f : a.point ⟶ d) {w : (totalStack P).CoGrothendieck}
    (g : i ⟶ w) (e : w = (NQ).obj d)
    (hp : (NQ).map f = a.projection.inv ≫ g ≫ eqToHom e)
    (s : R.obj (op w.base)) (hs : HEq d.fiber.fst.1.as s) :
    ∃ h : val(a) = R.map ((NT).map g).base.base.op s,
      HEq (cmp(a).hom ≫ normalPicardScaledArrowFrom L ((NT).map g) s val(a) h)
        ((NT).map a.action.hom ≫ (NT).map ((NA).map f)) := by
  subst e
  have hs' : d.fiber.fst.1.as = s := eq_of_heq hs
  subst hs'
  have hk : (NT).map g = (NT).map a.projection.hom ≫ (NT).map ((NQ).map f) := by
    rw [hp, eqToHom_refl, Category.comp_id, ← Functor.map_comp,
      Iso.hom_inv_id_assoc]
  obtain ⟨h, hf⟩ := chartNativeScaleMap L a f ((NT).map g) hk
  exact ⟨h, heq_of_eq hf⟩

end HodgeAtoms.Stack
