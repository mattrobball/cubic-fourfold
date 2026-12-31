module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_direct_image
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.ringed_inverse_direct_adjunction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_direct_image.api.smul_app
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1_comparison_obj

public section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)

universe w

variable {C D : Type w} [Category.{w} C] [Category.{w} D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}

/-- Restriction in the direct image of a module is restriction in the direct image of its
underlying sheaf of sets. -/
theorem moduleDirectImage_map_apply (φ : RingedToposMorphism R S)
    (M : SheafOfModules.{w} (ringCatSheaf S)) {X X' : C} (k : X' ⟶ X)
    (x : ((moduleDirectImage φ).obj M).val.obj (op X)) :
    ((moduleDirectImage φ).obj M).val.map k.op x = (φ.geometric.R.obj ((SheafOfModules.toSheaf (ringCatSheaf S) ⋙
      sheafCompose K (forget AddCommGrpCat.{w})).obj M)).obj.map k.op x := by
  rfl

/-- A comparison of sections of direct images with sections is natural in the module. -/
theorem moduleDirectImage_sectionIso_natural (φ : RingedToposMorphism R S) {X : C} {Y : D}
    (σ : φ.geometric.R ⋙ sheafToPresheaf J (Type w) ⋙ (evaluation _ _).obj (op X) ≅
      sheafToPresheaf K (Type w) ⋙ (evaluation _ _).obj (op Y))
    {M M' : SheafOfModules.{w} (ringCatSheaf S)} (ψ : M ⟶ M')
    (x : ((moduleDirectImage φ).obj M).val.obj (op X)) :
    σ.hom.app ((SheafOfModules.toSheaf (ringCatSheaf S) ⋙
      sheafCompose K (forget AddCommGrpCat.{w})).obj M') (((moduleDirectImage φ).map ψ).val.app (op X) x) =
      ψ.val.app (op Y) (σ.hom.app ((SheafOfModules.toSheaf (ringCatSheaf S) ⋙
      sheafCompose K (forget AddCommGrpCat.{w})).obj M) x) :=
  congrArg (fun t => t x) (σ.hom.naturality ((SheafOfModules.toSheaf (ringCatSheaf S) ⋙
    sheafCompose K (forget AddCommGrpCat.{w})).map ψ))

end HodgeAtoms.Stack
