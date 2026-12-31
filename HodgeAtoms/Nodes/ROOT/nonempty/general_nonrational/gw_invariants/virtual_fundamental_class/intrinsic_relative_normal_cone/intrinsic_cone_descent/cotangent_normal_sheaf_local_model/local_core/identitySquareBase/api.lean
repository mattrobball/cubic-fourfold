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
public noncomputable section
open CategoryTheory CategoryTheory.Sheaf Opposite
open TauCeti.SheafOfModules (ringCatSheaf)
open CategoryTheory.Sheaf.RingedToposMorphism
namespace HodgeAtoms.Stack.CotangentLocal
universe w
variable {C D : Type w} [SmallCategory C] [SmallCategory D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  {A B : Sheaf J CommRingCat.{w}} {T : Sheaf K CommRingCat.{w}}

attribute [-instance] ReflQuiver.toQuiver

/-- The base-ring map of a unitor square comes from the source identification. -/
theorem squareBaseRingMap_identityIso
    (F : RingedToposMorphism T B) {π : RingedToposMorphism B B} {κ : RingedToposMorphism T T}
    (d : RingedToposMorphism.Iso (F.comp π) (κ.comp F))
    (e : RingedToposMorphism.Iso π (RingedToposMorphism.id B))
    (z : RingedToposMorphism.Iso κ (RingedToposMorphism.id T))
    (hd : d.toGeometricIso.alpha =
      (Functor.isoWhiskerLeft F.geometric.L e.toGeometricIso.alpha ≪≫
        (RingedToposMorphism.rightUnitor F).toGeometricIso.alpha) ≪≫
      (Functor.isoWhiskerRight z.toGeometricIso.alpha F.geometric.L ≪≫
        (RingedToposMorphism.leftUnitor F).toGeometricIso.alpha).symm) :
    (inverseImageTwoMorphismComparison e.toGeometricIso).hom.app
        ((ringedInverseImage F.geometric).obj T) ≫
      (inverseImageIdentityComparison J).hom.app _ = (squareBaseRingMap F F κ π d).1 := by
  let Q := (ringedInverseImage F.geometric).obj T
  let F₀ : RingedToposMorphism T Q := ⟨F.geometric, 𝟙 Q⟩
  let π₀ : RingedToposMorphism Q Q := ⟨π.geometric,
    (inverseImageTwoMorphismComparison e.toGeometricIso).hom.app Q ≫
    (inverseImageIdentityComparison J).hom.app Q⟩
  let e₀ : RingedToposMorphism.Iso π₀ (RingedToposMorphism.id Q) := ⟨e.toGeometricIso,rfl⟩
  let d₀ := ((ringedToposCompWhiskerSecondIso F₀ e₀).trans (RingedToposMorphism.rightUnitor F₀)).trans
    (ringedToposIsoSymm ((ringedToposCompWhiskerFirstIso z F₀).trans (RingedToposMorphism.leftUnitor F₀)))
  have h₀ := (squareBaseRingMap F₀ F₀ κ π₀ d₀).2
  change (ringedInverseImage π₀.geometric).map (𝟙 Q) ≫ π₀.structureMap =
    (squareBaseRingMap F₀ F₀ κ π₀ d₀).1 ≫ 𝟙 Q at h₀
  have h₁ : π₀.structureMap = (squareBaseRingMap F₀ F₀ κ π₀ d₀).1 :=
    (Category.id_comp π₀.structureMap).symm.trans
      ((congrArg (· ≫ π₀.structureMap) ((ringedInverseImage π₀.geometric).map_id Q).symm).trans
        (h₀.trans (Category.comp_id _)))
  refine h₁.trans ?_
  apply (sheafCompose J (forget CommRingCat.{w})).map_injective
  rw [squareBaseRingMap_forget, squareBaseRingMap_forget, hd]
  simp only [d₀, RingedToposMorphism.Iso.trans_alpha, ringedToposIsoSymm_alpha,
    ringedToposCompWhiskerFirstIso_alpha, ringedToposCompWhiskerSecondIso_alpha]
  rfl

end HodgeAtoms.Stack.CotangentLocal
