module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_direct_image_adjunction_public.moduleDirectImage_comp_underlying
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.invertible_two_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.composition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.moduleDirectImageCompIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.moduleDirectImageTwoIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.theta_square3.module_square_underlying

public section

open CategoryTheory CategoryTheory.Sheaf Opposite
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false
/-- A module direct-image comparison around a square of ringed topoi, on underlying sheaves. -/
theorem exists_moduleDirectImage_square_mate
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
    (m : A ⟶ (moduleDirectImage g').obj N) :
    let U := SheafOfModules.toSheaf (ringCatSheaf R₀) ⋙ sheafCompose J₀ (forget AddCommGrpCat.{u})
    let W := SheafOfModules.toSheaf (ringCatSheaf S₀) ⋙ sheafCompose K₀ (forget AddCommGrpCat.{u})
    let W' := SheafOfModules.toSheaf (ringCatSheaf S₁) ⋙ sheafCompose K₁ (forget AddCommGrpCat.{u})
    ∃ k : (moduleDirectImage v).obj A ⟶ (moduleDirectImage g).obj ((moduleDirectImage v').obj N),
      U.map k ≫ (eqToIso (moduleDirectImage_comp_underlying g)).hom.app ((moduleDirectImage v').obj N) ≫
        g.geometric.R.map ((eqToIso (moduleDirectImage_comp_underlying v')).hom.app N) =
      (eqToIso (moduleDirectImage_comp_underlying v)).hom.app A ≫
        v.geometric.R.map (W.map m) ≫
        v.geometric.R.map ((eqToIso (moduleDirectImage_comp_underlying g')).hom.app N) ≫
        e.toGeometricIso.beta.inv.app (W'.obj N) := by
  intro U W W'
  let p := (moduleDirectImage v).map m
  let a := moduleDirectImageCompIso g v'
  let b := moduleDirectImageCompIso v g'
  let t := moduleDirectImageTwoIso e
  let k := p ≫ b.hom.app N ≫ t.hom.app N ≫ a.inv.app N
  refine ⟨k, ?_⟩
  have h : U.map k ≫ U.map (a.hom.app N) =
      U.map p ≫ U.map (b.hom.app N) ≫ U.map (t.hom.app N) := by
    rw [← U.map_comp, ← U.map_comp, ← U.map_comp]
    simp only [k, Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
  have hn : U.map p ≫ (eqToIso (moduleDirectImage_comp_underlying v)).hom.app
        ((moduleDirectImage g').obj N) =
      (eqToIso (moduleDirectImage_comp_underlying v)).hom.app A ≫ v.geometric.R.map (W.map m) :=
    (eqToIso (moduleDirectImage_comp_underlying v)).hom.naturality m
  refine (paste_underlying_square h (moduleDirectImageTwoIso_hom_underlying e N)
    (moduleDirectImageCompIso_hom_underlying g v' N)
    (moduleDirectImageCompIso_hom_underlying v g' N)).trans ?_
  rw [Category.assoc, ← Category.assoc, hn, Category.assoc]

end HodgeAtoms.Stack
