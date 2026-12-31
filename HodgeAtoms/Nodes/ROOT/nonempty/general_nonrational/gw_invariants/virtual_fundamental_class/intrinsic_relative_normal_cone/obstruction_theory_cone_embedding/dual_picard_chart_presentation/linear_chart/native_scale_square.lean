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
/-- A morphism of comparison points induces a commuting square over the
source arrow, with compatible scalar coordinates. -/
theorem chartNativeScaleSquare {i' j' : (totalStack P).CoGrothendieck}
    (b : ScalarActionComparisonAt NQ NA i' j') (f : a.point ⟶ b.point)
    (g : i ⟶ i') (u : j ⟶ j')
    (hp : g ≫ b.projection.hom = a.projection.hom ≫ (NQ).map f)
    (ha : u ≫ b.action.hom = a.action.hom ≫ (NA).map f) :
    ∃ h : val(a) = R.map ((NT).map g).base.base.op val(b),
      (NT).map u ≫ cmp(b).hom = cmp(a).hom ≫
        normalPicardScaledArrowFrom L ((NT).map g) val(b) val(a) h := by
  let k := (NT).map g
  let e := (NT).map b.projection.hom
  have hk : k ≫ e = (NT).map a.projection.hom ≫ (NT).map ((NQ).map f) := by
    dsimp only [k, e]
    rw [← Functor.map_comp, hp, Functor.map_comp]
  obtain ⟨h, hh⟩ := chartNativeScaleMap L a f (k ≫ e) hk
  have h' : val(a) = R.map k.base.base.op val(b) := by
    change val(a) = R.map (e.base.base.op ≫ k.base.base.op) b.point.fiber.fst.1.as at h
    rw [Functor.map_comp, CommRingCat.comp_apply] at h
    exact h
  refine ⟨h', ?_⟩
  let w := normalPicardScaledArrowFrom L e b.point.fiber.fst.1.as val(b) rfl
  let : IsIso w := normalPicardScaledArrowFrom_isIso L ((NT).mapIso b.projection)
    b.point.fiber.fst.1.as val(b) rfl
  apply (cancel_mono w).mp
  rw [Category.assoc, Category.assoc]
  have hw : cmp(b).hom ≫ w = (NT).map b.action.hom := (chartNativeScaleData L b).choose_spec
  rw [hw, ← Functor.map_comp, ha, Functor.map_comp, ← hh]
  exact congrArg (cmp(a).hom ≫ ·)
    (normalPicardScaledArrowFrom_comp L k e b.point.fiber.fst.1.as val(b) val(a) rfl h' h)

end HodgeAtoms.Stack
