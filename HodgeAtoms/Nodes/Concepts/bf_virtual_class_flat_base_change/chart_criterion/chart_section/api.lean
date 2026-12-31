module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_flat_coefficients_public.chartFlatModuleSection
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_flat_coefficients_public.chartFlatModuleSection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.qc_face_cartesian.pullback_point_values

public section

open CategoryTheory Opposite
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe w

set_option backward.isDefEq.respectTransparency false in
/-- Restricting the chart section of a direct image gives evaluation at the
corresponding restricted representable point. -/
theorem chartFlatModuleSection_restrict
    {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [HasWeakSheafify J (Type w)] [HasWeakSheafify K (Type w)]
    (R : Sheaf J CommRingCat.{w}) (T : Sheaf K CommRingCat.{w})
    (v : Sheaf.RingedToposMorphism R T) (B : C) (W : D) {W' : D} (f : W' ⟶ W)
    (relative : v.geometric.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj B)) ≅
      (presheafToSheaf K (Type w)).obj (yoneda.obj W))
    (M : SheafOfModules.{w} (TauCeti.SheafOfModules.ringCatSheaf T))
    (x : ((Sheaf.moduleDirectImage v).obj M).val.obj (op B)) :
    let F := ((SheafOfModules.toSheaf (ringCatSheaf T)) ⋙
      sheafCompose K (forget AddCommGrpCat.{w})).obj M
    let s := (toSheafify K (yoneda.obj W)).app (op W) (𝟙 W)
    M.val.map f.op (chartFlatModuleSection R T v B W relative M x) =
      evaluateDirectImageSection (F := F) v.geometric
        ((v.geometric.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj B))).obj.map f.op
          (relative.inv.hom.app (op W) s)) x := by
  intro F s
  refine Eq.trans ?_ (evaluateDirectImageSection_point_map v.geometric F f
    (relative.inv.hom.app (op W) s) x).symm
  rw [chartFlatModuleSection]
  simp only [eqToIso.hom, eqToHom_refl]
  rfl

end HodgeAtoms.Stack
