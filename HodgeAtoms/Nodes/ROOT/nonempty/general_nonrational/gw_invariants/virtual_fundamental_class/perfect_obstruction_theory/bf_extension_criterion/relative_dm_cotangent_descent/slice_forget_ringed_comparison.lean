module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack
public import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_topology
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comm_ring
public import HodgeAtoms.Nodes.«def».stack_layer.global_functions_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.dm_etale_pullback_application.etale_slice_ringed_topos_equivalence.etale_slice_inverse_functor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.dm_etale_pullback_application.etale_slice_ringed_topos_equivalence.etale_slice_chart_equivalence
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Defs
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
public import StacksFrontier.AlgebraicGeometry.Etale.Morphisms.StandardResolution
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.slice_forget_is_continuous
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.dm_etale_pullback_application.etale_slice_ringed_topos_equivalence.etale_slice_forward_preserves_localization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.dm_etale_pullback_application.etale_slice_ringed_topos_equivalence.etale_slice_functors_are_inverse
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.dm_etale_pullback_application.etale_slice_ringed_topos_equivalence.etale_slice_forward_functor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_cotangent_maps_public.normalChartSliceModules
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_cotangent_maps_public.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.etale_differentials_slice_derivations
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.structure_sheaf.api
import HodgeAtoms.Nodes.«def».stack_layer.global_functions_map.api
import TauCeti.CategoryTheory.Sites.Over.Basic
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.module_pullback_comp_unit_bijective_of_factors
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.hom_comp.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_affine_chart_comparison
import StacksFrontier.CategoryTheory.Sites.PushforwardContinuousCalculus

public section

namespace HodgeAtoms.Stack

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open TauCeti.SheafOfModules (ringCatSheaf)

universe u

/-- For a Deligne-Mumford stack `X` and an étale chart `U`, transport
`normalChartSliceStructureIso` across the slice equivalence, using its unit and
counit to move it from the chart-functor direction into the forgetful-functor
direction: there is an isomorphism from the restricted structure ring on the
slice to the direct image of the chart structure ring along the forgetful
functor, it is the identity on chart functions through the sheafification
units, and module pushforward along it is a right adjoint. -/
theorem sliceForget_ringedComparison {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    (U : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    [hcont : (sliceForgetFunctor hX U).IsContinuous
      ((etaleTopology X.toSchPseudofunctor).over U)
      (etaleTopology (ofAlgSpace U.V).toSchPseudofunctor)] :
    ∃ φ : (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)).over U ⟶
        ((sliceForgetFunctor hX U).sheafPushforwardContinuous RingCat.{u + 1}
          ((etaleTopology X.toSchPseudofunctor).over U)
          (etaleTopology (ofAlgSpace U.V).toSchPseudofunctor)).obj
          (ringCatSheaf (structureSheafCommRing (ofAlgSpace U.V).toSchPseudofunctor)),
      IsIso φ ∧
      (∀ (D : Over U) (s : globalFunctions D.left.V.obj),
        let unit (Y : SchPseudofunctor.{u}) :=
          @CategoryTheory.toSheafify _ _ (etaleTopology Y) CommRingCat.{u + 1} _
            (Stacks.CategoryTheory.Sheaf.hasWeakSheafifyCommRingCat.{u + 1, u + 1, u + 1} _)
            (structurePresheaf Y)
        (φ.hom.app (op D)).hom
          (((unit X.toSchPseudofunctor).app (op D.left)).hom s) =
          ((unit (ofAlgSpace U.V).toSchPseudofunctor).app
            (op ((sliceForgetFunctor hX U).obj D))).hom s) ∧
      (SheafOfModules.pushforward.{u + 1} φ).IsRightAdjoint := by
  obtain ⟨η, ε, -, hεspec⟩ := sliceSiteInverse hX U
  have hdense : (sliceChartFunctor hX U).IsDenseSubsite
      (etaleTopology (ofAlgSpace U.V).toSchPseudofunctor)
      ((etaleTopology X.toSchPseudofunctor).over U) := sliceChartDense hX U
  haveI : (sliceChartFunctor hX U).IsContinuous
      (etaleTopology (ofAlgSpace U.V).toSchPseudofunctor)
      ((etaleTopology X.toSchPseudofunctor).over U) := inferInstance
  haveI : (sliceForgetFunctor hX U ⋙ sliceChartFunctor hX U).IsContinuous
      ((etaleTopology X.toSchPseudofunctor).over U)
      ((etaleTopology X.toSchPseudofunctor).over U) :=
    Functor.isContinuous_of_iso ε.symm _ _
  let θ : ((sliceChartFunctor hX U).sheafPushforwardContinuous RingCat.{u + 1}
        (etaleTopology (ofAlgSpace U.V).toSchPseudofunctor)
        ((etaleTopology X.toSchPseudofunctor).over U)).obj
        ((ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)).over U) ≅
      ringCatSheaf (structureSheafCommRing (ofAlgSpace U.V).toSchPseudofunctor) :=
    (sheafCompose (etaleTopology (ofAlgSpace U.V).toSchPseudofunctor)
      (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).mapIso
      (normalChartSliceStructureIso hX U)
  let chain : ((sliceForgetFunctor hX U).sheafPushforwardContinuous RingCat.{u + 1}
        ((etaleTopology X.toSchPseudofunctor).over U)
        (etaleTopology (ofAlgSpace U.V).toSchPseudofunctor)).obj
        (ringCatSheaf (structureSheafCommRing (ofAlgSpace U.V).toSchPseudofunctor)) ≅
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)).over U :=
    ((sliceForgetFunctor hX U).sheafPushforwardContinuous RingCat.{u + 1}
        ((etaleTopology X.toSchPseudofunctor).over U)
        (etaleTopology (ofAlgSpace U.V).toSchPseudofunctor)).mapIso θ.symm ≪≫
      (Functor.sheafPushforwardContinuousComp (sliceForgetFunctor hX U)
        (sliceChartFunctor hX U) RingCat.{u + 1}
        ((etaleTopology X.toSchPseudofunctor).over U)
        (etaleTopology (ofAlgSpace U.V).toSchPseudofunctor)
        ((etaleTopology X.toSchPseudofunctor).over U)).app _ ≪≫
      (Functor.sheafPushforwardContinuousIso ε RingCat.{u + 1}
        ((etaleTopology X.toSchPseudofunctor).over U)
        ((etaleTopology X.toSchPseudofunctor).over U)).app _ ≪≫
      (Functor.sheafPushforwardContinuousId RingCat.{u + 1}
        ((etaleTopology X.toSchPseudofunctor).over U)).app _
  haveI : IsIso chain.inv := inferInstanceAs (IsIso chain.inv)
  refine ⟨chain.inv, inferInstanceAs (IsIso chain.inv), ?_, by infer_instance⟩
  intro D s unit
  let F := sliceForgetFunctor hX U
  let G := sliceChartFunctor hX U
  let J := etaleTopology X.toSchPseudofunctor
  let K := etaleTopology (ofAlgSpace U.V).toSchPseudofunctor
  let RX := ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)
  let RU := ringCatSheaf (structureSheafCommRing (ofAlgSpace U.V).toSchPseudofunctor)
  let M := RX.over U
  letI : HasWeakSheafify J CommRingCat.{u+1} :=
    @Stacks.CategoryTheory.Sheaf.hasWeakSheafifyCommRingCat.{u+1, u+1, 0} _ _ J
  letI : HasWeakSheafify K CommRingCat.{u+1} :=
    @Stacks.CategoryTheory.Sheaf.hasWeakSheafifyCommRingCat.{u+1, u+1, 0} _ _ K
  have hεhom : EtaleSiteHom.φ (ε.hom.app D).left = 𝟙 D.left.V := by
    have hspec := hεspec D
    dsimp only at hspec
    obtain ⟨hinv, -⟩ := hspec
    have h0 : ε.hom.app D ≫ ε.inv.app D = 𝟙 ((F ⋙ G).obj D) :=
      congrArg (fun k => k.app D) ε.hom_inv_id
    have h := congrArg (fun k => EtaleSiteHom.φ k.left) h0
    have hleft : (ε.hom.app D ≫ ε.inv.app D).left =
        (ε.hom.app D).left ≫ (ε.inv.app D).left := rfl
    rw [hleft, EtaleSiteHom.comp_φ, hinv] at h
    change EtaleSiteHom.φ (ε.hom.app D).left ≫ 𝟙 D.left.V = 𝟙 D.left.V at h
    simpa using h
  have hchain (x : M.obj.obj (op D)) :
      (chain.inv.hom.app (op D)).hom x =
        (θ.hom.hom.app (op (F.obj D))).hom ((M.obj.map (ε.hom.app D).op).hom x) := by
    simp only [chain, Iso.trans_inv, Iso.app_inv,
      CategoryTheory.ObjectProperty.FullSubcategory.comp_hom,
      NatTrans.comp_app, CategoryTheory.ConcreteCategory.comp_apply,
      CategoryTheory.ConcreteCategory.id_apply,
      Functor.mapIso_inv, Iso.symm_inv, Functor.sheafPushforwardContinuous_map_hom_app,
      Functor.sheafPushforwardContinuousId_inv_app_hom_app,
      Functor.sheafPushforwardContinuousComp_inv_app_hom_app,
      Stacks.CategoryTheory.Functor.sheafPushforwardContinuousIso_inv_app_hom_app,
      Category.id_comp, Category.comp_id] <;> rfl
  have hnat : (M.obj.map (ε.hom.app D).op).hom
        (((unit X.toSchPseudofunctor).app (op D.left)).hom s) =
      ((unit X.toSchPseudofunctor).app (op ((F ⋙ G).obj D).left)).hom s := by
    have h := congrArg (fun k => k.hom
        (show (structurePresheaf X.toSchPseudofunctor).obj (op D.left) from s))
      ((unit X.toSchPseudofunctor).naturality
        ((Over.forget U).map (ε.hom.app D)).op)
    change ((unit X.toSchPseudofunctor).app (op ((F ⋙ G).obj D).left)).hom
        (((structurePresheaf X.toSchPseudofunctor).map
          ((Over.forget U).map (ε.hom.app D)).op).hom s) =
      ((structureSheafCommRing X.toSchPseudofunctor).obj.map
        ((Over.forget U).map (ε.hom.app D)).op).hom
        (((unit X.toSchPseudofunctor).app (op D.left)).hom s) at h
    have hmap : ((structurePresheaf X.toSchPseudofunctor).map
        ((Over.forget U).map (ε.hom.app D)).op).hom s = s := by
      rw [structurePresheaf_map_hom]
      simp only [Quiver.Hom.unop_op]
      have hφ : EtaleSiteHom.φ ((Over.forget U).map (ε.hom.app D)) = 𝟙 D.left.V := hεhom
      rw [hφ]
      change globalFunctionsMap (𝟙 D.left.V.obj) s = s
      exact globalFunctionsMap_id_apply s
    rw [hmap] at h
    exact h.symm
  have hθ (Q : AlgebraicSpaceEtaleObject (ofAlgSpace U.V).toSchPseudofunctor)
      (y : globalFunctions Q.V.obj) :
      (θ.hom.hom.app (op Q)).hom
        (((unit X.toSchPseudofunctor).app
          (op ((Over.forget U).obj (G.obj Q)))).hom y) =
        ((unit (ofAlgSpace U.V).toSchPseudofunctor).app (op Q)).hom y := by
    have hY : Presheaf.IsSheaf J (structurePresheaf X.toSchPseudofunctor) :=
      Presheaf.isSheaf_of_isSheaf_comp _ _ (forget₂ CommRingCat RingCat)
        (structurePresheaf_isSheaf X)
    have hC : Presheaf.IsSheaf K (structurePresheaf (ofAlgSpace U.V).toSchPseudofunctor) :=
      Presheaf.isSheaf_of_isSheaf_comp _ _ (forget₂ CommRingCat RingCat)
        (structurePresheaf_isSheaf (ofAlgSpace U.V))
    have keyJ : ∀ (A : (AlgebraicSpaceEtaleObject X.toSchPseudofunctor)ᵒᵖ)
        (t : (structurePresheaf X.toSchPseudofunctor).obj A),
        (isoSheafify (etaleTopology X.toSchPseudofunctor) hY).inv.app A
          ((toSheafify (etaleTopology X.toSchPseudofunctor)
            (structurePresheaf X.toSchPseudofunctor)).app A t) = t := by
      intro A t
      have h := congrFun (congrArg (fun f => f.app A)
        (toSheafify_sheafifyLift (etaleTopology X.toSchPseudofunctor)
          (𝟙 (structurePresheaf X.toSchPseudofunctor)) hY)) t
      simpa only [isoSheafify_inv, isoSheafify_hom, NatTrans.comp_app, NatTrans.id_app,
        CategoryTheory.ConcreteCategory.comp_apply,
        CategoryTheory.ConcreteCategory.id_apply] using h
    have keyK : ∀ (A : (AlgebraicSpaceEtaleObject (ofAlgSpace U.V).toSchPseudofunctor)ᵒᵖ)
        (t : (structurePresheaf (ofAlgSpace U.V).toSchPseudofunctor).obj A),
        (isoSheafify (etaleTopology (ofAlgSpace U.V).toSchPseudofunctor) hC).inv.app A
          ((toSheafify (etaleTopology (ofAlgSpace U.V).toSchPseudofunctor)
            (structurePresheaf (ofAlgSpace U.V).toSchPseudofunctor)).app A t) = t := by
      intro A t
      have h := congrFun (congrArg (fun f => f.app A)
        (toSheafify_sheafifyLift (etaleTopology (ofAlgSpace U.V).toSchPseudofunctor)
          (𝟙 (structurePresheaf (ofAlgSpace U.V).toSchPseudofunctor)) hC)) t
      simpa only [isoSheafify_inv, isoSheafify_hom, NatTrans.comp_app, NatTrans.id_app,
        CategoryTheory.ConcreteCategory.comp_apply,
        CategoryTheory.ConcreteCategory.id_apply] using h
    have keyJ' : ∀ (A : (AlgebraicSpaceEtaleObject X.toSchPseudofunctor)ᵒᵖ)
        (x : (structureSheafCommRing X.toSchPseudofunctor).obj.obj A),
        (toSheafify (etaleTopology X.toSchPseudofunctor)
            (structurePresheaf X.toSchPseudofunctor)).app A
          ((isoSheafify (etaleTopology X.toSchPseudofunctor) hY).inv.app A x) = x := by
      intro A x
      have h := IsIso.inv_hom_id_apply
        ((isoSheafify (etaleTopology X.toSchPseudofunctor) hY).hom.app A) x
      rw [NatIso.inv_hom_app] at h
      simpa only [isoSheafify_hom] using h
    have hAB : (normalChartSliceStructureIso hX U).inv.hom.app (op Q) ≫
        (normalChartSliceStructureIso hX U).hom.hom.app (op Q) = 𝟙 _ := by
      rw [← NatTrans.comp_app, ← CategoryTheory.ObjectProperty.FullSubcategory.comp_hom,
        Iso.inv_hom_id, CategoryTheory.ObjectProperty.FullSubcategory.id_hom]
      rfl
    have hex := normalChartSliceStructureIso_inv_inv_app_apply hX U hY hC Q
      ((toSheafify (etaleTopology (ofAlgSpace U.V).toSchPseudofunctor)
        (structurePresheaf (ofAlgSpace U.V).toSchPseudofunctor)).app (op Q) y)
    have hex' := hex.trans (keyK (op Q) y)
    have heq : (isoSheafify (etaleTopology X.toSchPseudofunctor) hY).inv.app
          (op ((Over.forget U).obj (G.obj Q)))
          ((normalChartSliceStructureIso hX U).inv.hom.app (op Q)
            ((toSheafify (etaleTopology (ofAlgSpace U.V).toSchPseudofunctor)
              (structurePresheaf (ofAlgSpace U.V).toSchPseudofunctor)).app (op Q) y)) =
        (isoSheafify (etaleTopology X.toSchPseudofunctor) hY).inv.app
          (op ((Over.forget U).obj (G.obj Q)))
          ((toSheafify (etaleTopology X.toSchPseudofunctor)
            (structurePresheaf X.toSchPseudofunctor)).app
            (op ((Over.forget U).obj (G.obj Q))) y) := by
      rw [hex']
      exact (keyJ (op ((Over.forget U).obj (G.obj Q))) y).symm
    have heq2 : (normalChartSliceStructureIso hX U).inv.hom.app (op Q)
          ((toSheafify (etaleTopology (ofAlgSpace U.V).toSchPseudofunctor)
            (structurePresheaf (ofAlgSpace U.V).toSchPseudofunctor)).app (op Q) y) =
        (toSheafify (etaleTopology X.toSchPseudofunctor)
          (structurePresheaf X.toSchPseudofunctor)).app
          (op ((Over.forget U).obj (G.obj Q))) y := by
      have heq2a : (normalChartSliceStructureIso hX U).inv.hom.app (op Q)
            ((toSheafify (etaleTopology (ofAlgSpace U.V).toSchPseudofunctor)
              (structurePresheaf (ofAlgSpace U.V).toSchPseudofunctor)).app (op Q) y) =
          (toSheafify (etaleTopology X.toSchPseudofunctor)
              (structurePresheaf X.toSchPseudofunctor)).app
              (op ((Over.forget U).obj (G.obj Q)))
            ((isoSheafify (etaleTopology X.toSchPseudofunctor) hY).inv.app
              (op ((Over.forget U).obj (G.obj Q)))
              ((normalChartSliceStructureIso hX U).inv.hom.app (op Q)
                ((toSheafify (etaleTopology (ofAlgSpace U.V).toSchPseudofunctor)
                  (structurePresheaf (ofAlgSpace U.V).toSchPseudofunctor)).app (op Q) y))) :=
        (keyJ' _ _).symm
      have heq2b : (toSheafify (etaleTopology X.toSchPseudofunctor)
              (structurePresheaf X.toSchPseudofunctor)).app
              (op ((Over.forget U).obj (G.obj Q)))
            ((isoSheafify (etaleTopology X.toSchPseudofunctor) hY).inv.app
              (op ((Over.forget U).obj (G.obj Q)))
              ((normalChartSliceStructureIso hX U).inv.hom.app (op Q)
                ((toSheafify (etaleTopology (ofAlgSpace U.V).toSchPseudofunctor)
                  (structurePresheaf (ofAlgSpace U.V).toSchPseudofunctor)).app (op Q) y))) =
          (toSheafify (etaleTopology X.toSchPseudofunctor)
              (structurePresheaf X.toSchPseudofunctor)).app
              (op ((Over.forget U).obj (G.obj Q)))
            ((isoSheafify (etaleTopology X.toSchPseudofunctor) hY).inv.app
              (op ((Over.forget U).obj (G.obj Q)))
              ((toSheafify (etaleTopology X.toSchPseudofunctor)
                (structurePresheaf X.toSchPseudofunctor)).app
                (op ((Over.forget U).obj (G.obj Q))) y)) :=
        congrArg (fun z => (toSheafify (etaleTopology X.toSchPseudofunctor)
          (structurePresheaf X.toSchPseudofunctor)).app
          (op ((Over.forget U).obj (G.obj Q))) z) heq
      have heq2c : (toSheafify (etaleTopology X.toSchPseudofunctor)
              (structurePresheaf X.toSchPseudofunctor)).app
              (op ((Over.forget U).obj (G.obj Q)))
            ((isoSheafify (etaleTopology X.toSchPseudofunctor) hY).inv.app
              (op ((Over.forget U).obj (G.obj Q)))
              ((toSheafify (etaleTopology X.toSchPseudofunctor)
                (structurePresheaf X.toSchPseudofunctor)).app
                (op ((Over.forget U).obj (G.obj Q))) y)) =
          (toSheafify (etaleTopology X.toSchPseudofunctor)
            (structurePresheaf X.toSchPseudofunctor)).app
            (op ((Over.forget U).obj (G.obj Q))) y := keyJ' _ _
      exact heq2a.trans (heq2b.trans heq2c)
    have heq3 := congrArg (fun z => (normalChartSliceStructureIso hX U).hom.hom.app (op Q) z) heq2
    have hBA0 : (normalChartSliceStructureIso hX U).hom.hom.app (op Q) ≫
        (normalChartSliceStructureIso hX U).inv.hom.app (op Q) = 𝟙 _ := by
      rw [← NatTrans.comp_app, ← CategoryTheory.ObjectProperty.FullSubcategory.comp_hom,
        Iso.hom_inv_id, CategoryTheory.ObjectProperty.FullSubcategory.id_hom]
      rfl
    let Napp : (structureSheafCommRing (ofAlgSpace U.V).toSchPseudofunctor).obj.obj (op Q) ≅
        (structureSheafCommRing X.toSchPseudofunctor).obj.obj
          (op ((Over.forget U).obj (G.obj Q))) :=
      { hom := (normalChartSliceStructureIso hX U).inv.hom.app (op Q)
        inv := (normalChartSliceStructureIso hX U).hom.hom.app (op Q)
        hom_inv_id := hAB
        inv_hom_id := hBA0 }
    have hBA : (normalChartSliceStructureIso hX U).hom.hom.app (op Q)
          ((normalChartSliceStructureIso hX U).inv.hom.app (op Q)
            ((toSheafify (etaleTopology (ofAlgSpace U.V).toSchPseudofunctor)
              (structurePresheaf (ofAlgSpace U.V).toSchPseudofunctor)).app (op Q) y)) =
        ((toSheafify (etaleTopology (ofAlgSpace U.V).toSchPseudofunctor)
          (structurePresheaf (ofAlgSpace U.V).toSchPseudofunctor)).app (op Q) y) :=
      Iso.hom_inv_id_apply Napp _
    have heq4 : (normalChartSliceStructureIso hX U).hom.hom.app (op Q)
          ((toSheafify (etaleTopology X.toSchPseudofunctor)
            (structurePresheaf X.toSchPseudofunctor)).app
            (op ((Over.forget U).obj (G.obj Q))) y) =
        ((toSheafify (etaleTopology (ofAlgSpace U.V).toSchPseudofunctor)
          (structurePresheaf (ofAlgSpace U.V).toSchPseudofunctor)).app (op Q) y) := by
      have heq4a : (normalChartSliceStructureIso hX U).hom.hom.app (op Q)
            ((toSheafify (etaleTopology X.toSchPseudofunctor)
              (structurePresheaf X.toSchPseudofunctor)).app
              (op ((Over.forget U).obj (G.obj Q))) y) =
          (normalChartSliceStructureIso hX U).hom.hom.app (op Q)
            ((normalChartSliceStructureIso hX U).inv.hom.app (op Q)
              ((toSheafify (etaleTopology (ofAlgSpace U.V).toSchPseudofunctor)
                (structurePresheaf (ofAlgSpace U.V).toSchPseudofunctor)).app (op Q) y)) := heq3.symm
      have heq4b : (normalChartSliceStructureIso hX U).hom.hom.app (op Q)
            ((normalChartSliceStructureIso hX U).inv.hom.app (op Q)
              ((toSheafify (etaleTopology (ofAlgSpace U.V).toSchPseudofunctor)
                (structurePresheaf (ofAlgSpace U.V).toSchPseudofunctor)).app (op Q) y)) =
          ((toSheafify (etaleTopology (ofAlgSpace U.V).toSchPseudofunctor)
            (structurePresheaf (ofAlgSpace U.V).toSchPseudofunctor)).app (op Q) y) := hBA
      exact heq4a.trans heq4b
    simp only [θ, Functor.mapIso_hom, sheafCompose_map_hom, Functor.whiskerRight_app]
    exact heq4
  have hchain' := hchain (((unit X.toSchPseudofunctor).app (op D.left)).hom s)
  rw [hchain', hnat]
  exact hθ (F.obj D) s

end HodgeAtoms.Stack
