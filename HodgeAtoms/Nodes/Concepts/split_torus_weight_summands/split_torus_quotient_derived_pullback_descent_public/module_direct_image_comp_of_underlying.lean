module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.moduleDirectImageCompIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.moduleDirectImageTwoIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_direct_image.api.map_app
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.moduleDirectImageCompIso.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.moduleDirectImageTwoIso.api


public section

open CategoryTheory
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false in
/-- Recognize the composition law for module direct images on underlying sections. -/
theorem moduleDirectImage_comp_of_underlying {C D E : Type u} [Category.{u} C] [Category.{u} D] [Category.{u} E]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D} {H : GrothendieckTopology E}
    {R : Sheaf J CommRingCat.{u}} {S : Sheaf K CommRingCat.{u}}
    {T : Sheaf H CommRingCat.{u}}
    (a : Sheaf.RingedToposMorphism R S) (b : Sheaf.RingedToposMorphism S T)
    (e : Sheaf.RingedToposMorphism R T) (i : Sheaf.RingedToposMorphism.Iso e (a.comp b))
    (M : SheafOfModules.{u} (ringCatSheaf R))
    (P : SheafOfModules.{u} (ringCatSheaf S))
    (Q N : SheafOfModules.{u} (ringCatSheaf T))
    (d : P ⟶ (Sheaf.moduleDirectImage b).obj Q) (c : Q ⟶ N)
    (y : M ⟶ (Sheaf.moduleDirectImage e).obj N)
    (z : M ⟶ (Sheaf.moduleDirectImage a).obj P)
    (h : ∀ (U : Cᵒᵖ) (x : M.val.obj U),
      ((i.toGeometricIso.beta.hom.app ((SheafOfModules.toSheaf _ ⋙
        sheafCompose _ (forget AddCommGrpCat.{u})).obj N)).hom.app U (y.val.app U x)) =
      (a.geometric.R.map (((SheafOfModules.toSheaf _ ⋙ sheafCompose _ (forget AddCommGrpCat.{u})).map d) ≫
        b.geometric.R.map ((SheafOfModules.toSheaf _ ⋙ sheafCompose _ (forget AddCommGrpCat.{u})).map c))).hom.app
          U (z.val.app U x)) :
    y ≫ (Sheaf.moduleDirectImageTwoIso i).inv.app N ≫
      (Sheaf.moduleDirectImageCompIso a b).inv.app N =
    z ≫ (Sheaf.moduleDirectImage a).map d ≫
      (Sheaf.moduleDirectImage a).map ((Sheaf.moduleDirectImage b).map c) := by
  let D₀ := SheafOfModules.toSheaf (ringCatSheaf R) ⋙ sheafCompose J (forget AddCommGrpCat.{u})
  rw [← Functor.map_comp]
  apply D₀.map_injective
  rw [D₀.map_comp, D₀.map_comp, D₀.map_comp]
  dsimp only [D₀]
  rw [Sheaf.moduleDirectImageCompIso_inv_app_underlying, Category.comp_id,
    Sheaf.moduleDirectImageTwoIso_inv_app_underlying]
  apply Sheaf.hom_ext
  ext U x
  let D₁ := SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{u})
  let D₂ := SheafOfModules.toSheaf (ringCatSheaf T) ⋙ sheafCompose H (forget AddCommGrpCat.{u})
  have hb : D₁.map ((Sheaf.moduleDirectImage b).map c) = b.geometric.R.map (D₂.map c) := by
    apply Sheaf.hom_ext
    ext V v
    exact Sheaf.moduleDirectImage_map_app b c V v
  have hd : D₁.map (d ≫ (Sheaf.moduleDirectImage b).map c) =
      D₁.map d ≫ b.geometric.R.map (D₂.map c) := by
    rw [D₁.map_comp, hb]
  refine Eq.trans ?_ (Sheaf.moduleDirectImage_map_app a
    (d ≫ (Sheaf.moduleDirectImage b).map c) U (z.val.app U x)).symm
  exact (h U x).trans (congrArg (fun k : D₁.obj P ⟶ b.geometric.R.obj (D₂.obj N) =>
    (a.geometric.R.map k).hom.app U (z.val.app U x)) hd.symm)

end HodgeAtoms.Stack
