module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_cotangent_augmentation_flat.levelwise_stalk_transfer.chart_lift_category
public import Mathlib.CategoryTheory.Sites.Point.Basic
public import Mathlib.RingTheory.Smooth.Basic
public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack
import HodgeAtoms.Nodes.«def».stack_layer.global_functions_map
import HodgeAtoms.Nodes.«def».stack_layer.global_functions_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_cotangent_augmentation_flat.levelwise_stalk_transfer.chart_lift_category.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.smooth_space_hom_of_stack_maps
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.composition_representable_etale_smooth
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.scheme_map_smooth_of_is_representable_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_representable_with_of_iso
import HodgeAtoms.Nodes.«def».stack_layer.represented_global_sections_evaluation
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_site.api
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection.two_fibre_product_fst_is_representable_with
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection.precomp_equivalence
import HodgeAtoms.Nodes.«def».stack_layer.relative_cech_level
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_cotangent_augmentation_flat.power_smooth

public section

namespace HodgeAtoms.Stack

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

variable {X S : StackInGroupoids.{u}} (hS : IsAlgebraicStack S)
  (f : StackInGroupoids.Hom X S) (hf : IsRepresentableWith (fun _ _ _ => True) f)
  (a : SmoothAtlas S.toSchPseudofunctor) (hX : IsDeligneMumford X)
  (hLevel : ∀ n : SemiSimplexCategoryᵒᵖ,
    IsRepresentableWith (HoldsViaSome @AlgebraicGeometry.Smooth)
      (relativeCechSourceAugmentation hS f hf a n))

/-- For every affine chart-lift, the pullback of functions along its lift is a smooth ring
homomorphism. -/
@[blueprint "relative_cotangent_stalk_chart_lift_smooth"]
theorem chartLiftSmooth (p : GrothendieckTopology.Point.{u + 1}
    (SimplicialSpaceEtaleSite.topology
      (strictifyRepresentedDiagram
        (relativeCechDiagram.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u}) f a.map)
        (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.1)
        (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2)))) :
    ∀ k : ChartLift hS f hf a p, IsAffineChartLift hS f hf a k →
      RingHom.Smooth ((chartLiftMap hS f hf a p).app k).hom := by
  intro k hk
  obtain ⟨hVaff, A, hAaff, ⟨eU⟩⟩ := (isAffineChartLift_iff hS f hf a k).1 hk
  obtain ⟨B, hBaff, ⟨eV⟩⟩ := hVaff
  let φ : A ⟶ B := yoneda.preimage (eU.inv.hom ≫ k.lift.liftedMap.hom ≫ eV.hom.hom)
  have hφmap : yoneda.map φ = eU.inv.hom ≫ k.lift.liftedMap.hom ≫ eV.hom.hom :=
    yoneda.map_preimage _
  have hlevel : ∀ n : SemiSimplexCategoryᵒᵖ,
      IsRepresentableWith (HoldsViaSome @AlgebraicGeometry.Smooth)
        (relativeCechSourceAugmentation hS f hf a n) := by
    intro n
    have hpow := relativeCechPowerHom_smooth a.map a.isSmooth
      (I := Fin (n.unop.len + 1))
    have hfst : IsRepresentableWith (HoldsViaSome @AlgebraicGeometry.Smooth)
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
          (f ≫ relativeCechPowerDiagonal (Fin (n.unop.len + 1)) S.toSchPseudofunctor)
          (relativeCechPowerHom (Fin (n.unop.len + 1)) a.map)) :=
      twoFiberProductFst_isRepresentableWith_gen _ _ X.isGroupoid hpow.1 hpow
    let ech := (relativeCechAlgebraicSpaceModels hS f hf a n).1.2
    have h := IsRepresentableWith.comp_equivalence (Bicategory.Equivalence.symm ech) hfst
    exact h
  have haug : IsRepresentableWith (HoldsViaSome @AlgebraicGeometry.Smooth)
      (relativeCechEtaleObjectAugmentation hS f hf a k.U) := by
    have het : IsEtaleSpaceHom (ObjectProperty.FullSubcategory.obj k.U).hom :=
      simplicialSpaceEtaleSite_isEtaleSpaceHom_hom k.U
    exact compositionRepresentableEtaleSmooth
      (CategoryTheory.Pseudofunctor.ofPresheafMap.{u + 1}
        (ObjectProperty.FullSubcategory.obj k.U).hom.hom)
      (relativeCechSourceAugmentation hS f hf a
        (ObjectProperty.FullSubcategory.obj k.U).right)
      ((isEtaleSpaceHom_iff _).1 het) (hlevel _)
  have hlift : IsRepresentableWith (HoldsViaSome @AlgebraicGeometry.Smooth)
      (CategoryTheory.Pseudofunctor.ofPresheafMap.{u + 1} k.lift.liftedMap.hom) :=
    isRepresentableWithSmooth_of_stackMaps k.lift.liftedMap _ k.V.v k.lift.comparison
      haug k.V.isEtale
  have hconj : IsRepresentableWith (HoldsViaSome @AlgebraicGeometry.Smooth)
      (CategoryTheory.Pseudofunctor.ofPresheafMap.{u + 1}
        (eU.inv.hom ≫ k.lift.liftedMap.hom ≫ eV.hom.hom)) := by
    have s1 := compositionRepresentableSmooth _ _ hlift
      (isRepresentableWithSmooth_ofPresheafMap_iso eV)
    have s2 := compositionRepresentableSmooth _ _
      (isRepresentableWithSmooth_ofPresheafMap_iso eU.symm) s1
    exact isRepresentableWith_of_iso
      ((Bicategory.whiskerLeftIso _
        (CategoryTheory.Pseudofunctor.ofPresheafMapComp _ _)).symm ≪≫
        (CategoryTheory.Pseudofunctor.ofPresheafMapComp _ _).symm) s2
  have hφrep : IsRepresentableWith (HoldsViaSome @AlgebraicGeometry.Smooth)
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map φ) :
        (schemeStack A).toSchPseudofunctor ⟶ (schemeStack B).toSchPseudofunctor) := by
    rw [hφmap]
    exact hconj
  have hSmoothφ : AlgebraicGeometry.Smooth φ :=
    schemeMap_smooth_of_isRepresentableSmooth φ hφrep
  have happTop : RingHom.Smooth φ.appTop.hom := by
    have : AlgebraicGeometry.IsAffine A := hAaff
    have : AlgebraicGeometry.IsAffine B := hBaff
    exact (AlgebraicGeometry.HasRingHomProperty.iff_of_isAffine
      (P := @AlgebraicGeometry.Smooth) (Q := RingHom.Smooth) (f := φ)).1 hSmoothφ
  have htrans : ∀ (U V : AlgebraicGeometry.Scheme.{u}) (h : V ⟶ U) (s : Γ(U, ⊤)),
      globalFunctionsMap (yoneda.map h) ((representedGlobalSectionsEvaluation U).symm s) =
        (representedGlobalSectionsEvaluation V).symm (h.appTop s) := by
    intro U V h s
    apply Subtype.ext
    funext j
    rw [globalFunctionsMap_apply_val]
    change (j.val ≫ h).appTop s = j.val.appTop (h.appTop s)
    rw [Scheme.Hom.comp_appTop]
    rfl
  have hmid : RingHom.Smooth (globalFunctionsMap (yoneda.map φ)) := by
    have hcomp : globalFunctionsMap (yoneda.map φ) =
        (representedGlobalSectionsEvaluation A).symm.toRingHom.comp
          (φ.appTop.hom.comp (representedGlobalSectionsEvaluation B).toRingHom) := by
      apply RingHom.ext
      intro t
      simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
      have ht := htrans B A φ (representedGlobalSectionsEvaluation B t)
      rw [RingEquiv.symm_apply_apply] at ht
      exact ht
    rw [hcomp]
    exact ((RingHom.Smooth.of_bijective (representedGlobalSectionsEvaluation B).bijective).comp
      happTop).comp
      (RingHom.Smooth.of_bijective (representedGlobalSectionsEvaluation A).symm.bijective)
  have heU1 : eU.inv.hom ≫ eU.hom.hom = 𝟙 (yoneda.obj A) := by
    change eU.inv.hom ≫ eU.hom.hom = 𝟙 (AlgSpace.ofScheme.obj A).obj
    exact congrArg InducedCategory.Hom.hom eU.inv_hom_id
  have heU2 : eU.hom.hom ≫ eU.inv.hom = 𝟙 ((SimplicialSpaceEtaleSite.source).obj k.U).obj :=
    congrArg InducedCategory.Hom.hom eU.hom_inv_id
  have heV1 : eV.hom.hom ≫ eV.inv.hom = 𝟙 k.V.V.obj :=
    congrArg InducedCategory.Hom.hom eV.hom_inv_id
  have heV2 : eV.inv.hom ≫ eV.hom.hom = 𝟙 (yoneda.obj B) := by
    change eV.inv.hom ≫ eV.hom.hom = 𝟙 (AlgSpace.ofScheme.obj B).obj
    exact congrArg InducedCategory.Hom.hom eV.inv_hom_id
  have hpresh : k.lift.liftedMap.hom =
      eU.hom.hom ≫ yoneda.map φ ≫ eV.inv.hom := by
    rw [hφmap]
    have step1 : k.lift.liftedMap.hom =
        (eU.hom.hom ≫ eU.inv.hom) ≫ k.lift.liftedMap.hom ≫ (eV.hom.hom ≫ eV.inv.hom) := by
      rw [heU2, heV1, Category.id_comp]
      exact (Category.comp_id _).symm
    have step2 : (eU.hom.hom ≫ eU.inv.hom) ≫ k.lift.liftedMap.hom ≫ (eV.hom.hom ≫ eV.inv.hom) =
        eU.hom.hom ≫ (eU.inv.hom ≫ k.lift.liftedMap.hom ≫ eV.hom.hom) ≫ eV.inv.hom :=
      (Category.assoc eU.hom.hom eU.inv.hom
        (k.lift.liftedMap.hom ≫ eV.hom.hom ≫ eV.inv.hom)).trans
        (congrArg (fun t => eU.hom.hom ≫ t)
          ((Category.assoc eU.inv.hom k.lift.liftedMap.hom
              (eV.hom.hom ≫ eV.inv.hom)).symm.trans
            ((Category.assoc (eU.inv.hom ≫ k.lift.liftedMap.hom) eV.hom.hom
                eV.inv.hom).symm.trans
              (congrArg (fun t => t ≫ eV.inv.hom)
                (Category.assoc eU.inv.hom k.lift.liftedMap.hom eV.hom.hom)))))
    exact step1.trans step2
  have hfact : globalFunctionsMap k.lift.liftedMap.hom =
      (globalFunctionsMap eU.hom.hom).comp
        ((globalFunctionsMap (yoneda.map φ)).comp (globalFunctionsMap eV.inv.hom)) := by
    have step1 : (globalFunctionsMap (yoneda.map φ)).comp (globalFunctionsMap eV.inv.hom) =
        globalFunctionsMap (yoneda.map φ ≫ eV.inv.hom) :=
      globalFunctionsMap_comp _ _
    have step2 : (globalFunctionsMap eU.hom.hom).comp
          ((globalFunctionsMap (yoneda.map φ)).comp (globalFunctionsMap eV.inv.hom)) =
        globalFunctionsMap (eU.hom.hom ≫ yoneda.map φ ≫ eV.inv.hom) := by
      rw [step1]
      exact globalFunctionsMap_comp _ _
    exact (congrArg globalFunctionsMap hpresh).trans step2.symm
  have hbiU : Function.Bijective (globalFunctionsMap eU.hom.hom) := by
    refine Function.bijective_iff_has_inverse.2
      ⟨globalFunctionsMap eU.inv.hom, fun x => ?_, fun x => ?_⟩
    · rw [globalFunctionsMap_comp_apply, heU1]; exact globalFunctionsMap_id_apply x
    · rw [globalFunctionsMap_comp_apply, heU2]; exact globalFunctionsMap_id_apply x
  have hbiV : Function.Bijective (globalFunctionsMap eV.inv.hom) := by
    refine Function.bijective_iff_has_inverse.2
      ⟨globalFunctionsMap eV.hom.hom, fun x => ?_, fun x => ?_⟩
    · rw [globalFunctionsMap_comp_apply, heV1]; exact globalFunctionsMap_id_apply x
    · rw [globalFunctionsMap_comp_apply, heV2]; exact globalFunctionsMap_id_apply x
  have key : RingHom.Smooth (globalFunctionsMap k.lift.liftedMap.hom) := by
    rw [hfact]
    exact ((RingHom.Smooth.of_bijective hbiV).comp hmid).comp
      (RingHom.Smooth.of_bijective hbiU)
  exact (chartLiftMap_app_smooth_iff hS f hf a k).2 key

end HodgeAtoms.Stack
