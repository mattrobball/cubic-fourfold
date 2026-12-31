module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_ringed_morphism
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_ringed_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_pullback_site
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_ringed_square_iso.simplicialRingedToposMorphism_underlying_transpose
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_ringed_square_iso.simplicialStructureSheafMap.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_base_change.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.underlying_inverse_image_identification.api
import HodgeAtoms.Nodes.def.stack_layer.global_functions_map.api

public section

open CategoryTheory CategoryTheory.Sheaf Limits Opposite TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack.SimplicialSpaceEtaleSite

universe u

set_option backward.isDefEq.respectTransparency false in
/-- The adjoint structure map on a sheafified function, restricted along
a chart map, pulls the function back by the composite with the projection. -/
theorem ringedToposMorphism_transpose_restrict
    {D E : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}} (b : D ⟶ E)
    (V : SimplicialSpaceEtaleSite E) (W : SimplicialSpaceEtaleSite D)
    (k : W ⟶ (pullbackFunctor b).obj V) (s : globalFunctions V.obj.left.obj) :
    let t := ringedToposMorphism b (pullbackFunctor_isSiteMorphism b)
    let UE := sheafCompose (topology E) (forget CommRingCat.{u + 1})
    let UD := sheafCompose (topology D) (forget CommRingCat.{u + 1})
    let z := (toSheafify (topology E) (structurePresheaf E ⋙ commRingUniverseLift.{0, u+1})).app
      (op V) (ULift.up s)
    (structureSheaf D).obj.map k.op
      (((t.geometric.adj.homEquiv (UE.obj (structureSheaf E)) (UD.obj (structureSheaf D))
        (UD.map t.structureMap)).hom.app (op V)) z) =
      (toSheafify (topology D) (structurePresheaf D ⋙ commRingUniverseLift.{0, u+1})).app
        (op W) (ULift.up (globalFunctionsMap (k.hom.left.hom ≫
          pullback.snd (b.app V.obj.right).hom V.obj.hom.hom) s)) := by
  intro t UE UD z
  let lift := commRingUniverseLift.{0, u+1}
  let η := toSheafify (topology D) (structurePresheaf D ⋙ lift)
  let π := pullback.snd (b.app V.obj.right).hom V.obj.hom.hom
  have ht : ((t.geometric.adj.homEquiv (UE.obj (structureSheaf E)) (UD.obj (structureSheaf D))
      (UD.map t.structureMap)).hom.app (op V)) z =
      (simplicialStructureSheafMap b).hom.app (op V) z := by
    have h := simplicialRingedToposMorphism_underlying_transpose b (op V) z
    dsimp only at h
    rw [RingedToposMorphism.underlyingInverseImageIdentification_hom_app_id,
      Category.id_comp] at h
    exact h
  have hdef :
      (sheafificationAdjunction (topology E) CommRingCat.{u+1}).homEquiv
        _ _ (simplicialStructureSheafMap b) =
        Functor.whiskerRight (structurePresheafMap b) lift ≫
          Functor.whiskerLeft (pullbackFunctor b).op η := by
    rw [simplicialStructureSheafMap_def]
    dsimp only [ringedToposMorphism.eq_def, lift, η]
    erw [Equiv.apply_symm_apply, Category.assoc, Iso.hom_inv_id, Category.comp_id,
      Equiv.apply_symm_apply]
  have hval : (simplicialStructureSheafMap b).hom.app (op V) z =
      η.app (op ((pullbackFunctor b).obj V)) (ULift.up (globalFunctionsMap π s)) := by
    rw [Adjunction.homEquiv_unit] at hdef
    have h := NatTrans.congr_app hdef (op V)
    simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
      Functor.comp_obj, Functor.op_obj, sheafificationAdjunction_unit_app,
      structurePresheafMap_app] at h
    exact ConcreteCategory.congr_hom h (ULift.up s)
  rw [ht, hval]
  refine (η.naturality_apply k.op (ULift.up (globalFunctionsMap π s))).symm.trans ?_
  exact congrArg (fun y => η.app (op W) (ULift.up y))
    (globalFunctionsMap_comp_apply k.hom.left.hom π s)

open TauCeti.AlgebraicGeometry

/-- The ringed structure map transposes to the sheafified map followed by the direct-image comparison. -/
theorem ringedToposMorphism_structureMap_transpose
    {C : Type} [Category.{0} C] {X Y : Cᵒᵖ ⥤ AlgSpace.{u}} (a : X ⟶ Y)
    (ha : (pullbackFunctor a).IsContinuous (topology Y) (topology X) ∧
      RepresentablyFlat (pullbackFunctor a)) :
    letI := ha.1
    letI := ha.2
    let lift := commRingUniverseLift.{0, u + 1}
    let T := ((pullbackFunctor a).sheafPushforwardContinuous CommRingCat.{u + 1}
      (topology Y) (topology X)).obj (structureSheaf X)
    let h : structurePresheaf Y ⋙ lift ⟶ T.obj :=
      Functor.whiskerRight (structurePresheafMap a) lift ≫
        Functor.whiskerLeft (pullbackFunctor a).op
          (toSheafify (topology X) (structurePresheaf X ⋙ lift))
    let hSheaf := ((sheafificationAdjunction (topology Y) CommRingCat.{u + 1}).homEquiv
      (structurePresheaf Y ⋙ lift) T).symm h
    ((Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction (ringedToposMorphism a ha).geometric).homEquiv
      (structureSheaf Y) (structureSheaf X)) (ringedToposMorphism a ha).structureMap =
      hSheaf ≫ (ringedDirectImageIsoGeneral a (structureSheaf X)).1.hom := by
  letI := ha.1
  letI := ha.2
  exact (Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction (geometricMorphism a)).homEquiv
    (structureSheaf Y) (structureSheaf X) |>.apply_symm_apply _

end HodgeAtoms.Stack.SimplicialSpaceEtaleSite
