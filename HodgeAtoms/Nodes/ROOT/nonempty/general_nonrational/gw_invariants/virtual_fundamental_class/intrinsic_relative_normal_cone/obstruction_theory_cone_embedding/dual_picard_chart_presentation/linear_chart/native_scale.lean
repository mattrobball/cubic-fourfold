module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.scalar_mul_comparison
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

set_option backward.isDefEq.respectTransparency false in
/-- The action component factors through scaling the projection isomorphism. -/
theorem chartNativeScaleData :
    let x := (NT).obj i
    ∃ c : (NT).obj j ≅ (⟨x.base, (L.scalar x.base val(a)).obj x.fiber⟩ : P.CoGrothendieck),
      c.hom ≫ normalPicardScaledArrowFrom L ((NT).map a.projection.hom)
        a.point.fiber.fst.1.as val(a) rfl = (NT).map a.action.hom := by
  intro x
  let e := (NT).mapIso a.projection
  let f := normalPicardScaledArrowFrom L e.hom a.point.fiber.fst.1.as val(a) rfl
  let : IsIso f := normalPicardScaledArrowFrom_isIso L e a.point.fiber.fst.1.as val(a) rfl
  refine ⟨(NT).mapIso a.action ≪≫ (asIso f).symm, ?_⟩
  change ((NT).map a.action.hom ≫ (asIso f).inv) ≫ (asIso f).hom = _
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
/-- Transport along an arbitrary arrow leaving the comparison point. -/
theorem chartNativeScaleMap
    {d : (TauCeti.Stack.twoFiberProduct.{2,1,0,1}
      (scalarProdSnd R X) (totalStackProj P)).CoGrothendieck}
    (f : a.point ⟶ d) (k : (NT).obj i ⟶ (NT).obj ((NQ).obj d))
    (hk : k = (NT).map a.projection.hom ≫ (NT).map ((NQ).map f)) :
    ∃ h : val(a) = R.map k.base.base.op d.fiber.fst.1.as,
      (chartNativeScaleData L a).choose.hom ≫ normalPicardScaledArrowFrom L k
        d.fiber.fst.1.as (val(a)) h =
      (NT).map a.action.hom ≫ (NT).map ((NA).map f) := by
  subst k
  obtain ⟨h, hf⟩ := normalNativeScaledMap L f
  let e := (NT).map a.projection.hom
  let g := (NT).map ((NQ).map f)
  have he : val(a) = R.map (e ≫ g).base.base.op d.fiber.fst.1.as := by
    change _ = R.map (g.base.base.op ≫ e.base.base.op) _
    rw [Functor.map_comp, CommRingCat.comp_apply, ← h]
  refine ⟨he, ?_⟩
  rw [hf]
  refine (congrArg ((chartNativeScaleData L a).choose.hom ≫ ·)
    (normalPicardScaledArrowFrom_comp L e g _ _ _ h rfl he)).trans ?_
  rw [← Category.assoc]
  exact congrArg (· ≫ normalPicardScaledArrowFrom L g d.fiber.fst.1.as a.point.fiber.fst.1.as h)
    (chartNativeScaleData L a).choose_spec

end HodgeAtoms.Stack
