module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_direct_image_adjunction_public.moduleDirectImage_comp_underlying
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.invertible_two_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.composition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.moduleDirectImageCompIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.moduleDirectImageTwoIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.theta_square3.module_square_underlying

public section

open CategoryTheory CategoryTheory.Sheaf Opposite
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false
/-- A module direct-image comparison around a square of ringed topoi, on underlying sheaves. -/
theorem moduleDirectImage_square_mate_app
    {C₀ C₁ D₀ D₁ : Type u} [SmallCategory C₀] [SmallCategory C₁] [SmallCategory D₀]
    [SmallCategory D₁]
    {J₀ : GrothendieckTopology C₀} {J₁ : GrothendieckTopology C₁}
    {K₀ : GrothendieckTopology D₀} {K₁ : GrothendieckTopology D₁}
    [J₀.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [J₁.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [K₀.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [K₁.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify J₀ AddCommGrpCat.{u}] [J₀.WEqualsLocallyBijective AddCommGrpCat.{u}]
    [HasWeakSheafify J₁ AddCommGrpCat.{u}] [J₁.WEqualsLocallyBijective AddCommGrpCat.{u}]
    [HasWeakSheafify K₀ AddCommGrpCat.{u}] [K₀.WEqualsLocallyBijective AddCommGrpCat.{u}]
    [HasWeakSheafify K₁ AddCommGrpCat.{u}] [K₁.WEqualsLocallyBijective AddCommGrpCat.{u}]
    {R₀ : Sheaf J₀ CommRingCat.{u}} {R₁ : Sheaf J₁ CommRingCat.{u}}
    {S₀ : Sheaf K₀ CommRingCat.{u}} {S₁ : Sheaf K₁ CommRingCat.{u}}
    (g : RingedToposMorphism R₀ R₁) (v' : RingedToposMorphism R₁ S₁)
    (v : RingedToposMorphism R₀ S₀) (g' : RingedToposMorphism S₀ S₁)
    (e : RingedToposMorphism.Iso (RingedToposMorphism.comp g v') (RingedToposMorphism.comp v g'))
    {A : SheafOfModules.{u} (ringCatSheaf S₀)} {N : SheafOfModules.{u} (ringCatSheaf S₁)}
    (m : A ⟶ (moduleDirectImage g').obj N) (V : C₀ᵒᵖ)
    (s : ((moduleDirectImage v).obj A).val.obj V) :
    let W := SheafOfModules.toSheaf (ringCatSheaf S₀) ⋙ sheafCompose K₀ (forget AddCommGrpCat.{u})
    let W' := SheafOfModules.toSheaf (ringCatSheaf S₁) ⋙ sheafCompose K₁ (forget AddCommGrpCat.{u})
    let k := (moduleDirectImage v).map m ≫
      ((moduleDirectImageCompIso v g') ≪≫ moduleDirectImageTwoIso e ≪≫
        (moduleDirectImageCompIso g v').symm).hom.app N
    let s₁ := (v.geometric.R.map (W.map m)).hom.app V
      (((eqToIso (moduleDirectImage_comp_underlying v)).app A).hom.hom.app V s)
    let s₂ := (v.geometric.R.map ((eqToIso (moduleDirectImage_comp_underlying g')).hom.app N)).hom.app V s₁
    let s₃ := (e.toGeometricIso.beta.inv.app (W'.obj N)).hom.app V s₂
    HEq (k.val.app V s)
      ((g.geometric.R.map ((eqToIso (moduleDirectImage_comp_underlying v')).inv.app N)).hom.app V s₃) := by
  have h₁ : v.geometric.R.map ((eqToIso (moduleDirectImage_comp_underlying g')).hom.app N) = 𝟙 _ :=
    (congrArg v.geometric.R.map
      (show (eqToIso (moduleDirectImage_comp_underlying g')).hom.app N = 𝟙 _ by
        ext X x
        rfl)).trans (v.geometric.R.map_id _)
  have h₂ : g.geometric.R.map ((eqToIso (moduleDirectImage_comp_underlying v')).inv.app N) = 𝟙 _ :=
    (congrArg g.geometric.R.map
      (show (eqToIso (moduleDirectImage_comp_underlying v')).inv.app N = 𝟙 _ by
        ext X x
        rfl)).trans (g.geometric.R.map_id _)
  dsimp only
  rw [h₁, h₂]
  rfl

end HodgeAtoms.Stack
