module

public import HodgeAtoms.Nodes.Concepts.structure_sheaf_section_of_ringed_retraction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_base_change
import HodgeAtoms.Nodes.Concepts.structure_sheaf_section_of_ringed_retraction.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.ringed_topos_cotangent_base_change_of_ring_paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.comparison_helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.composition.api

/-!
# The comparison of inverse images along a composite, on underlying sheaves
-/

public section

open CategoryTheory CategoryTheory.Sheaf CategoryTheory.Sheaf.RingedToposMorphism

namespace HodgeAtoms.Stack

universe w

variable {CW CD CT CT' : Type w} [SmallCategory CW] [SmallCategory CD] [SmallCategory CT]
  [SmallCategory CT']
  {JW : GrothendieckTopology CW} {JD : GrothendieckTopology CD} {JT : GrothendieckTopology CT}
  {JT' : GrothendieckTopology CT'}
  {RW : Sheaf JW CommRingCat.{w}} {RD : Sheaf JD CommRingCat.{w}} {RT : Sheaf JT CommRingCat.{w}}
  {RT' : Sheaf JT' CommRingCat.{w}}

/-- On underlying sheaves of sets, the comparison of inverse images along a composite is the
identity. -/
theorem inverseImageCompositionComparison_underlying (f : RingedToposMorphism RW RD)
    (g : RingedToposMorphism RD RT) :
    (sheafCompose JT (forget CommRingCat.{w})).map
      ((inverseImageCompositionComparison f.geometric g.geometric).hom.app RW) = 𝟙 _ := by
  let f₀ : RingedToposMorphism RW ((ringedInverseImage f.geometric).obj RW) := ⟨f.geometric, 𝟙 _⟩
  let g₀ : RingedToposMorphism ((ringedInverseImage f.geometric).obj RW)
    ((ringedInverseImage g.geometric).obj ((ringedInverseImage f.geometric).obj RW)) :=
    ⟨g.geometric, 𝟙 _⟩
  have h := ringedComposite_underlyingStructureMap f₀ g₀
  have h₁ : (f₀.comp g₀).structureMap =
      (inverseImageCompositionComparison f.geometric g.geometric).hom.app RW := by
    rw [comp_structureMap]
    change _ ≫ (ringedInverseImage g.geometric).map (𝟙 _) ≫ 𝟙 _ = _
    rw [CategoryTheory.Functor.map_id, Category.comp_id, Category.comp_id]
  rw [h₁] at h
  refine h.trans ((congrArg₂ (· ≫ ·) ((congrArg (fun m => g.geometric.L.map m)
    ((sheafCompose JD (forget CommRingCat.{w})).map_id _)).trans (g.geometric.L.map_id _))
      ((sheafCompose JT (forget CommRingCat.{w})).map_id _)).trans (Category.comp_id _))

end HodgeAtoms.Stack
