module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_ringed_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_pullback_site
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_ringed_square_iso.ringedSquare_of_transpose_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_ringed_square_iso.simplicialRingedComp_eval
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_ringed_square_iso.simplicialRingedToposMorphism_underlying_transpose
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_ringed_square_iso.simplicialStructureSheafMap_comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_base_change.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_ringed_square_iso.simplicialStructureSheafMap.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_ringed_square_iso.simplicialStructureSheafMap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.composition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.invertible_two_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.identity
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.underlying_inverse_image_identification
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.two_morphism_identity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.underlying_inverse_image_identification.api
import Mathlib.CategoryTheory.Sites.Continuous
import StacksFrontier.AlgebraicGeometry.Descent.AssociatedModule.PseudonaturalityClosure
import StacksFrontier.AlgebraicGeometry.Descent.AssociatedModule.RightAdjointComparison
import StacksFrontier.AlgebraicGeometry.Spaces.RelativeMorphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.identity_underlying_transpose
import HodgeAtoms.Nodes.Concepts.cech_ringed_split_pair.site_retraction
import HodgeAtoms.Nodes.Concepts.cech_ringed_split_pair.structure_map_retraction

/-!
# The composite of the ringed topos morphisms of a retraction is the identity
-/

public section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf Opposite
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)

universe u

local notation "Ringed" a:arg =>
  SimplicialSpaceEtaleSite.ringedToposMorphism a
    (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism a)

open SimplicialSpaceEtaleSite (pullbackFunctor topology pullbackObj)

/-- For `d ≫ p = 𝟙`, the composite of the ringed topos morphisms of `d` and `p` is isomorphic to the
identity, and its comparison on direct images is the canonical one of the iterated base change. -/
@[blueprint "ringed_retraction_canonical"]
theorem exists_ringed_retraction_canonical {W U : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}} (p : W ⟶ U) (d : U ⟶ W)
    (hd : d ≫ p = 𝟙 U) :
    ∃ (c : pullbackFunctor p ⋙ pullbackFunctor d ≅ 𝟭 _)
      (e : Sheaf.RingedToposMorphism.Iso ((Ringed p).comp (Ringed d))
        (Sheaf.RingedToposMorphism.id (SimplicialSpaceEtaleSite.structureSheaf U))),
      (∀ E, (c.hom.app E).hom.right = 𝟙 E.obj.right ∧
        (c.hom.app E).hom.left.hom =
          pullback.snd (d.app E.obj.right).hom ((pullbackFunctor p).obj E).obj.hom.hom ≫
            pullback.snd (p.app E.obj.right).hom E.obj.hom.hom) ∧
      e.toGeometricIso.beta =
        @Functor.sheafPushforwardContinuousComp' _ _ _ _ _ _ _ _ _ c (Type (u + 1)) _
          (topology U) (topology W) (topology U)
          (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism p).1
          (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism d).1 inferInstance ≪≫
          Functor.sheafPushforwardContinuousId _ _ := by
  obtain ⟨c, hc⟩ := exists_pullbackFunctor_retraction_iso p d hd
  obtain ⟨θ, hθ, hθnat, hkey⟩ := simplicialStructureSheafMap_retraction p d hd
  have he : ∃ e : Sheaf.RingedToposMorphism.Iso ((Ringed p).comp (Ringed d))
        (Sheaf.RingedToposMorphism.id (SimplicialSpaceEtaleSite.structureSheaf U)),
      e.toGeometricIso.beta =
        @Functor.sheafPushforwardContinuousComp' _ _ _ _ _ _ _ _ _ c (Type (u + 1)) _
          (topology U) (topology W) (topology U)
          (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism p).1
          (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism d).1 inferInstance ≪≫
          Functor.sheafPushforwardContinuousId _ _ := by
    refine ringedSquare_of_transpose_eq _ _ _ ?_
    ext V x
    have hcomp := simplicialRingedComp_eval p d V x
    have hs := ConcreteCategory.congr_hom
      (NatTrans.congr_app (congrArg InducedCategory.Hom.hom
        (simplicialStructureSheafMap_comp d p)) V) x
    have hs' : (SimplicialSpaceEtaleSite.structureSheaf U).obj.map
          ((SimplicialSpaceEtaleSite.pullbackFunctorCompIso p d).inv.app V.unop).op
          ((ConcreteCategory.hom ((simplicialStructureSheafMap d).hom.app
            (op (pullbackObj p V.unop))))
            ((ConcreteCategory.hom ((simplicialStructureSheafMap p).hom.app V)) x)) =
        (ConcreteCategory.hom ((simplicialStructureSheafMap (d ≫ p)).hom.app V)) x := hs
    have hkeyU : (ConcreteCategory.hom ((simplicialStructureSheafMap (d ≫ p)).hom.app V)) x =
        (SimplicialSpaceEtaleSite.structureSheaf U).obj.map (θ V.unop).op x := hkey V.unop x
    have hinj : Function.Injective
        (fun y => (SimplicialSpaceEtaleSite.structureSheaf U).obj.map
          ((SimplicialSpaceEtaleSite.pullbackFunctorCompIso p d).inv.app V.unop).op y) := by
      intro a b hab
      have hop : ((SimplicialSpaceEtaleSite.pullbackFunctorCompIso p d).inv.app V.unop).op ≫
          ((SimplicialSpaceEtaleSite.pullbackFunctorCompIso p d).hom.app V.unop).op = 𝟙 _ := by
        show (((SimplicialSpaceEtaleSite.pullbackFunctorCompIso p d).hom.app V.unop ≫
          (SimplicialSpaceEtaleSite.pullbackFunctorCompIso p d).inv.app V.unop).op) = 𝟙 _
        rw [Iso.hom_inv_id_app]
        rfl
      have h2 : (SimplicialSpaceEtaleSite.structureSheaf U).obj.map
            (((SimplicialSpaceEtaleSite.pullbackFunctorCompIso p d).inv.app V.unop).op ≫
              ((SimplicialSpaceEtaleSite.pullbackFunctorCompIso p d).hom.app V.unop).op) a =
          (SimplicialSpaceEtaleSite.structureSheaf U).obj.map
            (((SimplicialSpaceEtaleSite.pullbackFunctorCompIso p d).inv.app V.unop).op ≫
              ((SimplicialSpaceEtaleSite.pullbackFunctorCompIso p d).hom.app V.unop).op) b := by
        rw [Functor.map_comp]
        exact congrArg
          (fun y => (SimplicialSpaceEtaleSite.structureSheaf U).obj.map
            ((SimplicialSpaceEtaleSite.pullbackFunctorCompIso p d).hom.app V.unop).op y) hab
      rw [hop, CategoryTheory.Functor.map_id] at h2
      exact h2
    letI : @BraidedCategory (Sheaf (topology U) (Type (u + 1))) _
        CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
      BraidedCategory.ofCartesianMonoidalCategory
    refine Eq.trans (b := (SimplicialSpaceEtaleSite.structureSheaf U).obj.map
      (c.hom.app V.unop).op x) ?_ (Eq.trans ?_ hcomp.symm)
    · have hid := Sheaf.RingedToposMorphism.id_underlying_transpose
        (SimplicialSpaceEtaleSite.structureSheaf U)
      exact ConcreteCategory.congr_hom (C := Type (u + 1)) (NatTrans.congr_app
        (congrArg InducedCategory.Hom.hom ((congrArg (fun m => m ≫ _) hid).trans
          (Category.id_comp _))) V) x
    · apply hinj
      refine Eq.trans (b := (SimplicialSpaceEtaleSite.structureSheaf U).obj.map
          (((SimplicialSpaceEtaleSite.pullbackFunctorCompIso p d).inv.app V.unop ≫
            c.hom.app V.unop).op) x) ?_ (Eq.trans ?_ hs'.symm)
      · exact (ConcreteCategory.congr_hom ((SimplicialSpaceEtaleSite.structureSheaf U).obj.map_comp
          (c.hom.app V.unop).op
          ((SimplicialSpaceEtaleSite.pullbackFunctorCompIso p d).inv.app V.unop).op) x).symm
      rw [hkeyU]
      refine congrArg (fun φ : SimplicialSpaceEtaleSite.pullbackObj (d ≫ p) V.unop ⟶ V.unop =>
        (SimplicialSpaceEtaleSite.structureSheaf U).obj.map φ.op x) ?_
      apply ObjectProperty.hom_ext
      apply CommaMorphism.ext
      · apply ObjectProperty.hom_ext
        show ((SimplicialSpaceEtaleSite.pullbackFunctorCompIso p d).inv.app V.unop).hom.left.hom ≫
            (c.hom.app V.unop).hom.left.hom = (θ V.unop).hom.left.hom
        rw [hc V.unop |>.2, hθ V.unop |>.1,
          SimplicialSpaceEtaleSite.pullbackFunctorCompIso_inv_app]
        exact pullbackRightPullbackFstIso_inv_snd_snd _ _ _
      · show ((SimplicialSpaceEtaleSite.pullbackFunctorCompIso p d).inv.app V.unop).hom.right ≫
            (c.hom.app V.unop).hom.right = (θ V.unop).hom.right
        rw [hc V.unop |>.1, hθ V.unop |>.2,
          SimplicialSpaceEtaleSite.pullbackFunctorCompIso_inv_app]
        exact Category.comp_id _
  obtain ⟨e, he⟩ := he
  exact ⟨c, e, hc, he⟩

end HodgeAtoms.Stack
