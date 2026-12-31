module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_etale_augmentation_restrictions
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.«relative_cotangent_augmented_topos.relativeCechEtaleLiftPostcompose»
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_augmented_topos.f_u_representable_eval
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_augmented_topos.f_u_ringed_direct_image_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_augmented_topos.relative_cotangent_etale_pullback_limits
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_augmented_topos.relative_cotangent_etale_pullback_covering
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.morphism_pair
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.ringed_inverse_direct_adjunction
public import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.postcomposition_map
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.source_site_binary_products
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.source_site_pullbacks
public import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.structure_sheaf_comm_ring
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_site_public.structureSheaf
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.artin_stack_public.algebraicSpace_isDeligneMumford
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api
import Mathlib.CategoryTheory.Comma.StructuredArrow.Small
import HodgeAtoms.Nodes.«def».stack_layer.global_functions_map.api

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory Opposite TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

universe u

variable {X S : StackInGroupoids.{u}} (hS : IsAlgebraicStack S)
  (f : StackInGroupoids.Hom X S) (hf : IsRepresentableWith (fun _ _ _ => True) f)
  (a : SmoothAtlas S.toSchPseudofunctor)

local notation "J" => etaleTopology X.toSchPseudofunctor
local notation "O" => structureSheafCommRing X.toSchPseudofunctor
local notation "Etale" => AlgebraicSpaceEtaleObject X.toSchPseudofunctor
local notation "Lift" => relativeCechEtaleLift hS f hf a
local notation "P" => relativeCechEtalePullbackRepresentable hS f hf a

set_option hygiene false in
set_option quotPrecheck false in
local notation "AugDiagram" => strictifyRepresentedDiagram
  (relativeCechDiagram.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u}) f a.map)
  (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.1)
  (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2)
local notation "AugRing" => SimplicialSpaceEtaleSite.structureSheaf AugDiagram
local notation "AugSite" => SimplicialSpaceEtaleSite AugDiagram
local notation "AugTopology" => SimplicialSpaceEtaleSite.topology AugDiagram

/-- A relative Čech augmentation with its compatible identifications of inverse images
of sheafified representables. -/
structure RelativeCotangentAugmentedToposData (hX : IsDeligneMumford X) where
  /-- The ringed-topos augmentation. -/
  augmentation : Sheaf.RingedToposMorphism O AugRing
  /-- The inverse-image identifications, viewed in presheaves. -/
  liftIdentification : ∀ V : Etale, (augmentation.geometric.L.obj
    ((presheafToSheaf J (Type (u + 1))).obj (yoneda.obj V))).obj ≅ P V
  /-- Morphisms of étale representables act on lifts by postcomposition. -/
  postcompose : ∀ {V W : Etale} (k : V ⟶ W) (U : AugSite) (p : Lift U V),
    (liftIdentification W).hom.app (op U)
      ((augmentation.geometric.L.map ((presheafToSheaf J (Type (u + 1))).map
        (yoneda.map k))).hom.app (op U) ((liftIdentification V).inv.app (op U) p)) =
      relativeCechEtaleLiftPostcompose hS f hf a hX k p
  /-- The adjoint transpose of the structure map evaluates by pulling back along lifts. -/
  structureMap_app : ∀ (V : Etale) (U : AugSite) (p : Lift U V)
      (s : globalFunctions V.V.obj),
    let F := sheafCompose J (forget CommRingCat.{u + 1})
    let G := sheafCompose AugTopology (forget CommRingCat.{u + 1})
    let β := (Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction
      augmentation.geometric).homEquiv O AugRing augmentation.structureMap
    let s' : ((presheafToSheaf J (Type (u + 1))).obj (yoneda.obj V)) ⟶
        augmentation.geometric.R.obj (G.obj AugRing) :=
      ((sheafificationAdjunction J (Type (u + 1))).homEquiv _ _).symm
        (yonedaEquiv.symm ((F.map β).hom.app (op V)
          ((toSheafify J (structurePresheaf X.toSchPseudofunctor)).app (op V) s)))
    ((augmentation.geometric.adj.homEquiv _ _).symm s').hom.app (op U)
      ((liftIdentification V).inv.app (op U) p) =
        (toSheafify AugTopology (SimplicialSpaceEtaleSite.structurePresheaf AugDiagram ⋙
          commRingUniverseLift.{0, u + 1})).app (op U)
          (ULift.up (globalFunctionsMap p.liftedMap.hom s))

/-- Transfer the pointwise evaluation of the direct-image ring map through adjunction. -/
private theorem relativeCechAugmentation_structureMap_app
    (ε : Sheaf.RingedToposMorphism O AugRing)
    (e : ∀ V : Etale, (ε.geometric.L.obj
      ((presheafToSheaf J (Type (u + 1))).obj (yoneda.obj V))).obj ≅ P V)
    (V : Etale) (U : AugSite) (p : Lift U V) (s : globalFunctions V.V.obj)
    (β : O ⟶ (Sheaf.ringedDirectImage ε.geometric).obj AugRing)
    (hβ : (Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction
      ε.geometric).homEquiv O AugRing ε.structureMap = β) :
    let F := sheafCompose J (forget CommRingCat.{u + 1})
    let G := sheafCompose AugTopology (forget CommRingCat.{u + 1})
    let evaluate (t : (ε.geometric.R.obj (G.obj AugRing)).obj.obj (op V)) :=
      let s' : ((presheafToSheaf J (Type (u + 1))).obj (yoneda.obj V)) ⟶
          ε.geometric.R.obj (G.obj AugRing) :=
        ((sheafificationAdjunction J (Type (u + 1))).homEquiv _ _).symm (yonedaEquiv.symm t)
      ((ε.geometric.adj.homEquiv _ _).symm s').hom.app (op U) ((e V).inv.app (op U) p)
    let original := (toSheafify J (structurePresheaf X.toSchPseudofunctor)).app (op V) s
    let pullback := (toSheafify AugTopology (SimplicialSpaceEtaleSite.structurePresheaf AugDiagram ⋙
      commRingUniverseLift.{0, u + 1})).app (op U)
      (ULift.up (globalFunctionsMap p.liftedMap.hom s))
    ∀ (t : (ε.geometric.R.obj (G.obj AugRing)).obj.obj (op V)),
      (F.map β).hom.app (op V) original = t →
      evaluate t = pullback →
      evaluate ((F.map ((Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction
        ε.geometric).homEquiv O AugRing ε.structureMap)).hom.app (op V) original) = pullback := by
  intro F G evaluate original pullback t ht h_eval
  rw [hβ, ht]
  exact h_eval

/-- Pullback of a global function to the total étale site along each lift. -/
private def relativeCechAugmentationFunctionPullback (hX : IsDeligneMumford X)
    (V : Etale) (s : (structurePresheaf X.toSchPseudofunctor).obj (op V)) :
    (relativeCechEtalePullbackFunctor hS f hf a hX).obj V ⟶
      (sheafCompose AugTopology (forget CommRingCat.{u + 1})).obj AugRing := by
  let toShR := toSheafify AugTopology (SimplicialSpaceEtaleSite.structurePresheaf AugDiagram ⋙
    commRingUniverseLift.{0, u + 1})
  exact ObjectProperty.homMk
    { app := fun U => TypeCat.ofHom fun p : Lift U.unop V =>
        toShR.app U (ULift.up (globalFunctionsMap p.liftedMap.hom s))
      naturality := fun U₁ U₂ r => by
        ext p
        have h := ConcreteCategory.congr_hom (toShR.naturality r)
          (ULift.up (globalFunctionsMap p.liftedMap.hom s))
        refine Eq.trans ?_ h
        exact congrArg (fun x => toShR.app U₂ (ULift.up x))
          (globalFunctionsMap_comp_apply ((SimplicialSpaceEtaleSite.source).map r.unop).hom
            p.liftedMap.hom s).symm }

/-- Construct the Čech augmentation and its inverse-image identifications from the
sheaf-valued functor of lifts and pullback of functions along them. -/
def relativeCotangentAugmentationData (hX : IsDeligneMumford X) :
    RelativeCotangentAugmentedToposData hS f hf a hX := by
  let uFunc := relativeCechEtalePullbackFunctor hS f hf a hX
  let : HasWeakSheafify AugTopology (Type (u + 1)) := (@instHasSheafifyType _ _ AugTopology).isRightAdjoint
  let : Limits.HasColimitsOfSize.{u + 1, u + 1} (Sheaf AugTopology (Type (u + 1))) :=
    Sheaf.instHasColimitsOfSize
  let : Limits.HasBinaryProducts Etale := etaleSite_hasBinaryProducts X hX
  let : Limits.HasPullbacks Etale := etaleSite_hasPullbacks X.toSchPseudofunctor
  let hlim := relativeCechEtalePullbackFunctor_preservesLimits hS f hf a hX
  let : Limits.PreservesLimitsOfShape (Discrete Limits.WalkingPair) uFunc := hlim.1
  let : Limits.PreservesLimitsOfShape Limits.WalkingCospan uFunc := hlim.2
  let hcov := relativeCechEtalePullbackFunctor_covering hS f hf a hX
  let h_sieve := hcov.1
  let : Epi (Limits.Sigma.desc fun V : Etale => Limits.terminal.from (uFunc.obj V)) := hcov.2
  let geom : GeometricMorphism J AugTopology := f_u J AugTopology uFunc h_sieve
  let G := sheafCompose AugTopology (forget CommRingCat.{u + 1})
  let toShR := toSheafify AugTopology (SimplicialSpaceEtaleSite.structurePresheaf AugDiagram ⋙
    commRingUniverseLift.{0, u + 1})
  let φ := relativeCechAugmentationFunctionPullback hS f hf a hX
  let βData := f_u_ringed_direct_image_map_data J AugTopology uFunc h_sieve
    (structurePresheaf X.toSchPseudofunctor) AugRing φ
    (fun V U p => by
      change toShR.app (op U) (ULift.up (globalFunctionsMap p.liftedMap.hom 0)) = 0
      rw [(globalFunctionsMap p.liftedMap.hom).map_zero]
      exact (toShR.app (op U)).hom.map_zero)
    (fun V U p => by
      change toShR.app (op U) (ULift.up (globalFunctionsMap p.liftedMap.hom 1)) = 1
      rw [(globalFunctionsMap p.liftedMap.hom).map_one]
      exact (toShR.app (op U)).hom.map_one)
    (fun V s₁ s₂ U p =>
      (congrArg (fun x => toShR.app (op U) (ULift.up x))
        ((globalFunctionsMap p.liftedMap.hom).map_add s₁ s₂)).trans
        ((toShR.app (op U)).hom.map_add _ _))
    (fun V s₁ s₂ U p =>
      (congrArg (fun x => toShR.app (op U) (ULift.up x))
        ((globalFunctionsMap p.liftedMap.hom).map_mul s₁ s₂)).trans
        ((toShR.app (op U)).hom.map_mul _ _))
    (fun {V W} k s => by
      apply ObjectProperty.hom_ext
      ext U p
      exact congrArg (fun x => toShR.app U (ULift.up x))
        (globalFunctionsMap_comp_apply p.liftedMap.hom k.φ.hom s).symm)
  let β := βData.val
  have hβ := βData.property
  let ε : Sheaf.RingedToposMorphism O AugRing :=
    { geometric := geom
      structureMap :=
        ((Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction geom).homEquiv O AugRing).symm β }
  let η := fun V : Etale => inverse_image_sheafified_representable J AugTopology uFunc h_sieve V
  let e : ∀ V : Etale, (ε.geometric.L.obj
      ((presheafToSheaf J (Type (u + 1))).obj (yoneda.obj V))).obj ≅ P V :=
    fun V => (sheafToPresheaf AugTopology (Type (u + 1))).mapIso (η V)
  have heval := f_u_representable_eval J AugTopology uFunc h_sieve
  refine ⟨ε, e, ?_, ?_⟩
  · intro V W k U p
    exact ConcreteCategory.congr_hom (CC := fun X ↦ X)
      (NatTrans.congr_app (congrArg InducedCategory.Hom.hom (heval.1 k)) (op U)) p
  · intro V U p s
    have hβ_eq : ((Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction ε.geometric).homEquiv
        O AugRing ε.structureMap) = β :=
      ((Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction geom).homEquiv O AugRing).apply_symm_apply β
    have hadj := heval.2 (G.obj AugRing) V (φ V s)
    have hpt := ConcreteCategory.congr_hom (CC := fun X ↦ X)
      (NatTrans.congr_app (congrArg InducedCategory.Hom.hom hadj) (op U)) p
    exact relativeCechAugmentation_structureMap_app hS f hf a ε e V U p s β hβ_eq
      (φ V s) (hβ V s) hpt

/-- An augmented Čech étale topos. The inverse image on étale representables is the
presheaf of lifts along the augmentation, with maps given by postcomposition.
The adjoint transpose of the ring map pulls back functions along those same lifts. -/
@[blueprint "relative_cotangent_augmented_topos"]
theorem relativeCotangentAugmentedTopos_exists (hX : IsDeligneMumford X) :
    (let D := strictifyRepresentedDiagram
      (relativeCechDiagram.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u}) f a.map)
      (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.1)
      (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2)
    let R := SimplicialSpaceEtaleSite.structureSheaf D
      ∃ (ε : Sheaf.RingedToposMorphism O R)
        (e : ∀ V : Etale, (ε.geometric.L.obj
          ((presheafToSheaf J (Type (u + 1))).obj (yoneda.obj V))).obj ≅ P V),
        (∀ {V W : Etale} (k : V ⟶ W) (U : (SimplicialSpaceEtaleSite (strictifyRepresentedDiagram
          (relativeCechDiagram.{u + 1, u, u, u + 1}
            (C := AlgebraicGeometry.Scheme.{u}) f a.map)
          (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.1)
          (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2)))) (p : Lift U V),
          (e W).hom.app (op U)
            ((ε.geometric.L.map ((presheafToSheaf J (Type (u + 1))).map (yoneda.map k))).hom.app
                (op U) ((e V).inv.app (op U) p)) =
            relativeCechEtaleLiftPostcompose hS f hf a hX k p) ∧
        (∀ (V : Etale) (U : (SimplicialSpaceEtaleSite (strictifyRepresentedDiagram
          (relativeCechDiagram.{u + 1, u, u, u + 1}
            (C := AlgebraicGeometry.Scheme.{u}) f a.map)
          (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.1)
          (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2)))) (p : Lift U V) (s : globalFunctions V.V.obj),
          let F := sheafCompose J (forget CommRingCat.{u + 1})
          let G := sheafCompose (SimplicialSpaceEtaleSite.topology D) (forget CommRingCat.{u + 1})
          let β := (Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction ε.geometric).homEquiv
            O R ε.structureMap
          let s' : ((presheafToSheaf J (Type (u + 1))).obj (yoneda.obj V)) ⟶
              ε.geometric.R.obj (G.obj R) :=
            ((sheafificationAdjunction J (Type (u + 1))).homEquiv _ _).symm
              (yonedaEquiv.symm ((F.map β).hom.app (op V)
                ((toSheafify J (structurePresheaf X.toSchPseudofunctor)).app (op V) s)))
          ((ε.geometric.adj.homEquiv _ _).symm s').hom.app (op U)
            ((e V).inv.app (op U) p) =
              (toSheafify (SimplicialSpaceEtaleSite.topology D) (SimplicialSpaceEtaleSite.structurePresheaf D ⋙
                commRingUniverseLift.{0, u + 1})).app (op U)
                (ULift.up (globalFunctionsMap p.liftedMap.hom s)))) := by
  let d := relativeCotangentAugmentationData hS f hf a hX
  exact ⟨d.augmentation, d.liftIdentification, d.postcompose, d.structureMap_app⟩

end HodgeAtoms.Stack
