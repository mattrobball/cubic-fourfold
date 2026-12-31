module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.comp_whisker_first.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.comp_whisker_second.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.ringed_topos_iso_symm.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.ringed_topos_cotangent_base_change_of_ring_paste
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.cotangentIdentityBaseChange
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.iso_api
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.left_unitor
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.right_unitor
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.geometric_iso_from_inverse_image
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.square_base_ring_map.api
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.comp_whisker_first
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.comparison_helpers
public section
open CategoryTheory CategoryTheory.Sheaf CategoryTheory.Sheaf.RingedToposMorphism
namespace HodgeAtoms.Stack
universe w
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
/-- A square whose base is identified with the identity induces a
triangle with exactly the original map on the inverse image ring. -/
theorem bigJFixed_identity_triangle {C D E : Type w} [SmallCategory C] [SmallCategory D] [SmallCategory E]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D} {H : GrothendieckTopology E}
    {B : Sheaf J CommRingCat.{w}} {R : Sheaf K CommRingCat.{w}} {S : Sheaf H CommRingCat.{w}}
    (d : RingedToposMorphism B R) (p : RingedToposMorphism R S)
    (f : RingedToposMorphism B S) (q : RingedToposMorphism B B)
    (z : RingedToposMorphism.Iso q (RingedToposMorphism.id _))
    (δ : RingedToposMorphism.Iso (d.comp p) (q.comp f)) :
    let e := ringedToposIsoSymm (δ.trans ((ringedToposCompWhiskerFirstIso z f).trans (RingedToposMorphism.leftUnitor f)))
    (squareBaseRingMap d f q p δ).1 =
      (inverseImageTwoMorphismComparison e.toGeometricIso ≪≫
        inverseImageCompositionComparison d.geometric p.geometric).inv.app B := by
  let l := (ringedToposCompWhiskerFirstIso z f).trans (RingedToposMorphism.leftUnitor f)
  let c := δ.trans l
  let e := ringedToposIsoSymm c
  intro e₀
  let f₀ : RingedToposMorphism B ((ringedInverseImage f.geometric).obj B) :=
    ⟨f.geometric, 𝟙 _⟩
  let l₀ := (ringedToposCompWhiskerFirstIso z f₀).trans (RingedToposMorphism.leftUnitor f₀)
  have h := l₀.structureMap_compat
  have a : (inverseImageTwoMorphismComparison l.toGeometricIso).hom.app B =
      (inverseImageCompositionComparison q.geometric f.geometric).hom.app B ≫
        (ringedInverseImage f.geometric).map q.structureMap := by
    change (inverseImageTwoMorphismComparison l₀.toGeometricIso).hom.app B ≫ 𝟙 _ =
      (inverseImageCompositionComparison q.geometric f.geometric).hom.app B ≫
        (ringedInverseImage f.geometric).map q.structureMap ≫ 𝟙 _ at h
    rw [Category.comp_id, Category.comp_id] at h
    exact h
  have tr : inverseImageTwoMorphismComparison c.toGeometricIso =
      inverseImageTwoMorphismComparison δ.toGeometricIso ≪≫
        inverseImageTwoMorphismComparison l.toGeometricIso :=
    twoMorphismComparisonFunctoriality.2 _ _ _ δ.toGeometricIso l.toGeometricIso
  have es : inverseImageTwoMorphismComparison c.toGeometricIso =
      (inverseImageTwoMorphismComparison e.toGeometricIso).symm := by
    have hh := twoMorphismComparisonFunctoriality.2 _ _ _ c.toGeometricIso e.toGeometricIso
    have he : e.toGeometricIso.alpha = c.toGeometricIso.alpha.symm := ringedToposIsoSymm_alpha _
    rw [he, Iso.self_symm_id, twoMorphismComparisonFunctoriality.1] at hh
    apply CategoryTheory.Iso.ext
    apply (cancel_mono (inverseImageTwoMorphismComparison e.toGeometricIso).hom).mp
    exact (congrArg CategoryTheory.Iso.hom hh.symm).trans
      (inverseImageTwoMorphismComparison e.toGeometricIso).inv_hom_id.symm
  rw [squareBaseRingMap_val, Iso.trans_inv, NatTrans.comp_app, ← a]
  exact congrArg ((inverseImageCompositionComparison d.geometric p.geometric).inv.app B ≫ ·)
    (congrArg (fun i => i.hom.app B) (tr.symm.trans es))

end HodgeAtoms.Stack
