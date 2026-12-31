module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.linear_chart.native_scale
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.native_scaled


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
/-- A comparison arrow to the constant scalar section projecting to
the inverse comparison identifies both its scalar and its action map. -/
theorem chartNativeScaleIdentity (b : Bool)
    (f : a.point ⟶ (map (scalarSection (R := R) (P := P) b)).obj i)
    (hp : (NQ).map f = a.projection.inv) :
    let x := (NT).obj i
    let s := ((map (scalarSection (R := R) (P := P) b)).obj i).fiber.fst.1.as
    let scaled (r : R.obj (op i.base)) : P.CoGrothendieck :=
      ⟨x.base, (L.scalar x.base r).obj x.fiber⟩
    ∃ h : val(a) = s, cmp(a).hom ≫ eqToHom (congrArg scaled h) =
      (NT).map a.action.hom ≫ (NT).map ((NA).map f) := by
  intro x s scaled
  have hk : 𝟙 x = (NT).map a.projection.hom ≫ (NT).map ((NQ).map f) := by
    rw [hp, ← Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id]
  obtain ⟨h, hf⟩ := chartNativeScaleMap L a f (𝟙 x) hk
  have he : val(a) = s := by
    change val(a) = R.map (𝟙 (op i.base)) s at h
    rw [CategoryTheory.Functor.map_id] at h
    exact h
  have aux (t : R.obj (op i.base)) (ht : t = R.map (𝟙 (op i.base)) s) (e : t = s) :
      eqToHom (congrArg scaled e) = normalPicardScaledArrowFrom L (𝟙 x) s t ht := by
    subst e
    exact (normalPicardScaledArrowFrom_id L x s ht).symm
  exact ⟨he, (congrArg (cmp(a).hom ≫ ·) (aux _ h he)).trans hf⟩

end HodgeAtoms.Stack
