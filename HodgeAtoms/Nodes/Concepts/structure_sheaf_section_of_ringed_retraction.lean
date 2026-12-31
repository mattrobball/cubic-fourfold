module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.identity
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.composition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.invertible_two_morphism

public noncomputable section

open CategoryTheory CategoryTheory.Sheaf

namespace HodgeAtoms.Stack

universe w

/-- Inverse image along a section induces a section of its structure-sheaf map. -/
@[blueprint "structure_sheaf_section_of_ringed_retraction"]
def structureSheafSectionOfRingedRetraction
    {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    {B : Sheaf J CommRingCat.{w}} {R : Sheaf K CommRingCat.{w}}
    (p : RingedToposMorphism B R) (d : RingedToposMorphism R B)
    (e : RingedToposMorphism.Iso (p.comp d) (RingedToposMorphism.id B)) :
    {i : B ⟶ (ringedInverseImage d.geometric).obj R // i ≫ d.structureMap = 𝟙 B} := by
  let unit : ringedInverseImage (RingedToposMorphism.id B).geometric ≅ 𝟭 _ :=
    RingedToposMorphism.inverseImageIdentityComparison J
  let k := RingedToposMorphism.inverseImageTwoMorphismComparison e.toGeometricIso
  let c : ringedInverseImage (p.comp d).geometric ≅
      ringedInverseImage p.geometric ⋙ ringedInverseImage d.geometric :=
    RingedToposMorphism.inverseImageCompositionComparison p.geometric d.geometric
  let f := (ringedInverseImage d.geometric).map p.structureMap
  have he : k.hom.app B ≫ unit.hom.app B = c.hom.app B ≫ f ≫ d.structureMap := e.structureMap_compat
  refine ⟨unit.inv.app B ≫ k.inv.app B ≫ c.hom.app B ≫ f, ?_⟩
  change (unit.inv.app B ≫ k.inv.app B ≫ c.hom.app B ≫ f) ≫ d.structureMap = 𝟙 B
  simp only [Category.assoc]
  rw [← he]
  simp only [Iso.inv_hom_id_app_assoc, Iso.inv_hom_id_app]
  rfl

end HodgeAtoms.Stack
