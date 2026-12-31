module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_flat_coefficients_public.chartFlatModuleSection
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_flat_coefficients_public.chartFlatModuleSection
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_criterion.chart_section.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.qc_face_cartesian.pullback_point_values

public section

open CategoryTheory Opposite
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe w

set_option backward.isDefEq.respectTransparency false in
theorem chartFlatModuleSection_natural
    {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [HasWeakSheafify J (Type w)] [HasWeakSheafify K (Type w)]
    (R : Sheaf J CommRingCat.{w}) (T : Sheaf K CommRingCat.{w})
    (v : Sheaf.RingedToposMorphism R T) {B B' : C} (g : B' ⟶ B) {W W' : D} (f : W' ⟶ W)
    (relative : v.geometric.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj B)) ≅
      (presheafToSheaf K (Type w)).obj (yoneda.obj W))
    (relative' : v.geometric.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj B')) ≅
      (presheafToSheaf K (Type w)).obj (yoneda.obj W'))
    (M : SheafOfModules.{w} (TauCeti.SheafOfModules.ringCatSheaf T))
    (h : (v.geometric.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj B))).obj.map f.op
        (relative.inv.hom.app (op W) ((toSheafify K (yoneda.obj W)).app (op W) (𝟙 W))) =
      (v.geometric.L.map ((presheafToSheaf J (Type w)).map (yoneda.map g))).hom.app (op W')
        (relative'.inv.hom.app (op W') ((toSheafify K (yoneda.obj W')).app (op W') (𝟙 W'))))
    (x : ((Sheaf.moduleDirectImage v).obj M).val.obj (op B)) :
    M.val.map f.op (chartFlatModuleSection R T v B W relative M x) =
      chartFlatModuleSection R T v B' W' relative' M
        (((Sheaf.moduleDirectImage v).obj M).val.map g.op x) := by
  rw [chartFlatModuleSection_restrict, h, ← evaluateDirectImageSection_section_map]
  simp only [chartFlatModuleSection, eqToIso.hom, eqToHom_refl]
  <;> rfl

end HodgeAtoms.Stack
