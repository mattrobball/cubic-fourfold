module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.lisse_etale_relative_cotangent_public.representedSmoothCech
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.artin_stack_public.algebraicSpace_isDeligneMumford
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comm_ring
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_diagram_flat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_diagram_smooth
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.representable_flat_induces_ringed_topos_flat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_pullback_flat

/-!
# Pullback of modules along the face maps of a smooth cover is exact
-/

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf Bicategory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

local notation "SpaceMap" m:arg =>
  HodgeAtoms.Stack.ofPresheafHom
    (InducedCategory.Hom.hom m : AlgSpace.toPresheaf.obj _ ⟶ AlgSpace.toPresheaf.obj _)

/-- Pullback of module sheaves, on small étale sites, along a morphism of algebraic spaces that is
representable and flat is exact. -/
theorem algebraicSpace_modulePullback_exact_of_flat {A B : AlgSpace.{u}} (q : A ⟶ B)
    (hq : IsRepresentableWith (HoldsViaSome @AlgebraicGeometry.Flat) (SpaceMap q)) :
    Limits.PreservesFiniteLimits
        (modulePullback (structureSheafCommRing (ofAlgSpace B).toSchPseudofunctor)
          (structureSheafCommRing (ofAlgSpace A).toSchPseudofunctor)
          (inducedEtaleRingedToposMorphism (SpaceMap q)
            (algebraicSpace_isDeligneMumford B) (algebraicSpace_isDeligneMumford A))) ∧
      Limits.PreservesFiniteColimits
        (modulePullback (structureSheafCommRing (ofAlgSpace B).toSchPseudofunctor)
          (structureSheafCommRing (ofAlgSpace A).toSchPseudofunctor)
          (inducedEtaleRingedToposMorphism (SpaceMap q)
            (algebraicSpace_isDeligneMumford B) (algebraicSpace_isDeligneMumford A))) := by
  let pFace : (ofAlgSpace A).toSchPseudofunctor ⟶ (ofAlgSpace B).toSchPseudofunctor := SpaceMap q
  let rpFace := inducedEtaleRingedToposMorphism pFace
    (algebraicSpace_isDeligneMumford B) (algebraicSpace_isDeligneMumford A)
  have hflatMod := representableFlat_induces_ringedToposFlat pFace
    (algebraicSpace_isDeligneMumford B) (algebraicSpace_isDeligneMumford A) hq
  let R := structureSheafCommRing (ofAlgSpace B).toSchPseudofunctor
  let T := structureSheafCommRing (ofAlgSpace A).toSchPseudofunctor
  let α := (sheafCompose _ (forget₂ CommRingCat RingCat.{u + 1})).map rpFace.structureMap ≫
    (Functor.sheafPushforwardContinuousId RingCat.{u + 1} _).inv.app (ringCatSheaf T)
  let : (PresheafOfModules.pushforward.{u + 1} (F := 𝟭 _) α.hom).IsRightAdjoint :=
    Functor.isRightAdjoint_of_leftAdjointObjIsDefined_eq_top
      (PresheafOfModules.pullbackObjIsDefined_eq_top (F := 𝟭 _) α.hom)
  let : (SheafOfModules.pushforward.{u + 1} (F := 𝟭 _) (J := _) (K := _) α).IsRightAdjoint :=
    (SheafOfModules.PullbackConstruction.adjunction.{u + 1}
      (F := 𝟭 _) (J := _) (K := _) α).isRightAdjoint
  exact (Sheaf.modulePullback_preserves_flat R T rpFace).2 hflatMod

/-- Pullback of module sheaves, on small étale sites, along every map of the represented
semisimplicial Čech diagram of a smooth atlas is exact. -/
@[blueprint "represented_smooth_cech_module_pullback_exact"]
theorem representedSmoothCech_modulePullback_exact (X : StackInGroupoids.{u})
    (hX : IsAlgebraicStack X) (a : SmoothAtlas X.toSchPseudofunctor)
    (k n : SemiSimplexCategoryᵒᵖ) (φ : k ⟶ n) :
    let U := representedSmoothCech X hX a
    Limits.PreservesFiniteLimits
        (modulePullback (structureSheafCommRing (ofAlgSpace (U.obj n)).toSchPseudofunctor)
          (structureSheafCommRing (ofAlgSpace (U.obj k)).toSchPseudofunctor)
          (inducedEtaleRingedToposMorphism (SpaceMap (U.map φ))
            (algebraicSpace_isDeligneMumford (U.obj n))
            (algebraicSpace_isDeligneMumford (U.obj k)))) ∧
      Limits.PreservesFiniteColimits
        (modulePullback (structureSheafCommRing (ofAlgSpace (U.obj n)).toSchPseudofunctor)
          (structureSheafCommRing (ofAlgSpace (U.obj k)).toSchPseudofunctor)
          (inducedEtaleRingedToposMorphism (SpaceMap (U.map φ))
            (algebraicSpace_isDeligneMumford (U.obj n))
            (algebraicSpace_isDeligneMumford (U.obj k)))) := by
  intro U
  exact algebraicSpace_modulePullback_exact_of_flat (U.map φ)
    (isRepresentableWith_flat_of_smooth
      (relativeCechDiagram_target_map_smooth X.isGroupoid
        (schemeStack a.U).isGroupoid a.map a.isSmooth
        (fun n => (relativeCechAlgebraicSpaceModels hX (𝟙 X.toSchPseudofunctor)
          (stackIdentity_isRepresentable X) a n).1.2) φ))

end HodgeAtoms.Stack
