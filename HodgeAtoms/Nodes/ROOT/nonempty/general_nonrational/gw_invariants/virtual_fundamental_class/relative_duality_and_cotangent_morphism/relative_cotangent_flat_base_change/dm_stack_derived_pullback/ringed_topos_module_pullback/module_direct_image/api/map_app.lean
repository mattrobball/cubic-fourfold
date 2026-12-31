module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_direct_image

public section

open CategoryTheory
open TauCeti.SheafOfModules (ringCatSheaf)

universe w

namespace CategoryTheory.Sheaf

variable {C D : Type w} [Category.{w} C] [Category.{w} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}

/-- On sections, the module direct image of a map is the geometric direct image of the
underlying sheaf map. -/
theorem moduleDirectImage_map_app
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    (φ : RingedToposMorphism R S) {M N : SheafOfModules.{w} (ringCatSheaf S)} (c : M ⟶ N)
    (U : Cᵒᵖ)
    (t : (φ.geometric.R.obj ((SheafOfModules.toSheaf (ringCatSheaf S) ⋙
      sheafCompose K (forget AddCommGrpCat.{w})).obj M)).obj.obj U) :
    (((moduleDirectImage φ).map c).val.app U).hom t =
      (φ.geometric.R.map ((SheafOfModules.toSheaf (ringCatSheaf S) ⋙
        sheafCompose K (forget AddCommGrpCat.{w})).map c)).hom.app U t := by
  dsimp only [moduleDirectImage]
  rfl

end CategoryTheory.Sheaf
