module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_flat_coefficients_public.chartFlatModuleSection
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_flat_coefficients_public.chartFlatModuleSection
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.direct_image_evaluation_linear

public section

open CategoryTheory Opposite
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe w

set_option backward.isDefEq.respectTransparency false in
theorem chartFlatModuleSection_linear
    {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [HasWeakSheafify J (Type w)] [HasWeakSheafify K (Type w)]
    (R : Sheaf J CommRingCat.{w}) (T : Sheaf K CommRingCat.{w})
    (v : Sheaf.RingedToposMorphism R T) (B : C) (W : D)
    (relative : v.geometric.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj B)) ≅
      (presheafToSheaf K (Type w)).obj (yoneda.obj W))
    (M : SheafOfModules.{w} (TauCeti.SheafOfModules.ringCatSheaf T))
    :
    let pt := relative.inv.hom.app (op W) ((toSheafify K (yoneda.obj W)).app (op W) (𝟙 W))
    let ev := chartFlatModuleSection R T v B W relative M
    (∀ x y, ev (x + y) = ev x + ev y) ∧
    ∀ (b : (ringCatSheaf R).obj.obj (op B)) x, ev (b • x) =
      (show (ringCatSheaf T).obj.obj (op W) from
        cotangentPulledBackRingSections v.geometric v.structureMap pt b) • ev x := by
  intro pt ev
  dsimp only [ev, chartFlatModuleSection, eqToIso.hom, eqToHom_refl]
  exact evaluateDirectImageSection_linear v M pt

end HodgeAtoms.Stack
