module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.linear_chart.native_scale
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.linear_chart.native_scale_square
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


set_option quotPrecheck false
set_option hygiene false in
local notation "NQ" => map (TauCeti.Stack.twoFiberProduct.snd.{2,1,0,1}
  (scalarProdSnd R X) (totalStackProj P))
set_option hygiene false in
local notation "NA" => map (nativeScalarAction L)
set_option hygiene false in
local notation "NT" => totalStackComparison P



set_option hygiene false in
local notation "val(" a ")" => R.map ((NT).map (a).projection.hom).base.base.op (a).point.fiber.fst.1.as
set_option hygiene false in
local notation "cmp(" a ")" => (chartNativeScaleData L a).choose

set_option backward.isDefEq.respectTransparency false in
/-- A pair of natural comparisons of the two legs of an action induces
natural scalar comparisons on the entire domain. -/
theorem chartNativeScaleNatural {D U : Type*} [Category* D] [Category* U]
    {p q : D ⥤ U} {m : U ⥤ (totalStack P).CoGrothendieck}
    {d : D ⥤ (TauCeti.Stack.twoFiberProduct.{2,1,0,1}
      (scalarProdSnd R X) (totalStackProj P)).CoGrothendieck}
    (α : p ⋙ m ≅ d ⋙ (NQ)) (β : q ⋙ m ≅ d ⋙ (NA))
    {x y : D} (k : x ⟶ y) {g : p.obj x ⟶ p.obj y} {u : q.obj x ⟶ q.obj y}
    (hp : p.map k = g) (ha : q.map k = u) :
    let t := fun z => (⟨d.obj z, α.app z, β.app z⟩ :
      ScalarActionComparisonAt NQ NA (m.obj (p.obj z)) (m.obj (q.obj z)))
    let n := m ⋙ totalStackComparison P
    ∃ h : val(t x) = R.map (n.map g).base.base.op val(t y),
      n.map u ≫ cmp(t y).hom = cmp(t x).hom ≫
        normalPicardScaledArrowFrom L (n.map g) val(t y) val(t x) h := by
  subst g u
  intro t n
  exact chartNativeScaleSquare L (t x) (t y) (d.map k) (m.map (p.map k))
    (m.map (q.map k)) (α.hom.naturality k) (β.hom.naturality k)

end HodgeAtoms.Stack
