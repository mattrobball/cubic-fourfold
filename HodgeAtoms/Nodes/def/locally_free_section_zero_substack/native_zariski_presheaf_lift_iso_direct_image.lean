module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dm_stack_nowhere_vanishing_section.zariski_restriction
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_module_native.etale_module_has_rank
public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack
public import TauCeti.AlgebraicGeometry.VectorBundle.Rank
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.AssociatedSheafIsos
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.etale_finite_locally_free_zariski
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.ulift_module_presheaf
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comparison
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_module_native.projective_bundle_test_etale_pullback
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_module_native.etale_module_has_rank.api
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_etale_chart_pullback_slice_comparison
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_etale_chart_pullback_restriction
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.etale_zariski_qc_counit_is_iso
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.ringed_topos_pullback_locally_free
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.proper_direct_image_preserves_qcoh.of_scheme_charts.slice_transport_qc
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.source_site_pullbacks
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.source_site_binary_products
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_etale_local_frame.atlas_open_charts_coversTop
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_etale_local_frame.atlas_open_chart.api
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_etale_local_frame.atlas_open_chart_site_point_lift
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_etale_local_frame.atlas_open_chart_full_surjective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_qc_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_cotangent_maps_public.normalChartSliceModules_isEquivalence_general
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.coarse_moduli_pushforward_principal_divisor.comparison_exists_unique.pullback_exists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.dm_etale_pullback_application.etale_slice_ringed_topos_equivalence.etale_slice_functors_are_inverse
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.dm_etale_pullback_application.etale_slice_ringed_topos_equivalence.etale_slice_sieve_mem_of_point_surj
import HodgeAtoms.Nodes.Concepts.scheme_stack_pullback_pair
import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
import StacksFrontier.Algebra.Category.ModuleCat.Presheaf.RestrictScalarsEquivalence
import StacksFrontier.AlgebraicGeometry.Stacks.Quasicoherent.FlatBaseChangeColimits
import StacksFrontier.Algebra.Category.ModuleCat.Presheaf.PullbackULift
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.UniverseLiftExact
import StacksFrontier.AlgebraicGeometry.StalkFreeBridge.StalkFree
import StacksFrontier.AlgebraicGeometry.Simplicial.ZariskiCoversTop
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Restriction
import TauCeti.Algebra.Category.ModuleCat.Sheaf.GeneratingSections
import TauCeti.Algebra.Category.ModuleCat.Sheaf.LocallyFree

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
  TauCeti.AlgebraicGeometry.Spaces Opposite HodgeAtoms.SchemeEtaleZariski
  _root_.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false in
/-- The native Zariski presheaf lift of a module `M` on a scheme `T` is isomorphic to the
underlying presheaf of the module direct image of `E` along the étale-to-Zariski morphism,
once the universe-lifted underlying presheaf of `M` is identified with the identity-chart
Zariski restriction of `E` after transporting scalars. -/
theorem nativeZariskiPresheafLift_iso_directImage {T : Scheme.{u}}
    (E : SheafOfModules.{u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf
        (structureSheafCommRing (schemeStack T).toSchPseudofunctor)))
    (M : T.Modules)
    (hM : uliftModulePresheaf.{u + 1} T.ringCatSheaf.obj M.val ≅
      ((zariskiRestriction (schemeStack T).toSchPseudofunctor T
        ((schemeEtaleComparisonFunctor T).obj (Scheme.Etale.mk (𝟙 T))).object.v
        ((schemeEtaleComparisonFunctor T).obj (Scheme.Etale.mk (𝟙 T))).object.isEtale).obj
        ((SheafOfModules.restrictScalars.{u + 1}
          (structureSheafComparison (schemeStack T)).inv).obj E)).val) :
    Nonempty ((nativeZariskiPresheafLift T).obj M ≅
      (((Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism T)).obj E).val)) := by
  let hT := schemeStack_isDeligneMumford T
  let Y := (schemeStack T).toSchPseudofunctor
  let chart := ((schemeEtaleComparisonFunctor T).obj (Scheme.Etale.mk (𝟙 T))).object
  let G := zariskiRestrictionSiteFunctor Y T chart.v chart.isEtale
  let e : T.Opens ≌ AsSmall.{u + 1} T.Opens := AsSmall.equiv
  let J₀ := _root_.Opens.grothendieckTopology T
  let J := e.inverse.inducedTopology J₀
  let K := etaleTopology Y
  let F := e.inverse ⋙ G
  let φ := etaleZariskiRingedToposMorphism T
  let g := φ.geometric
  let A := (zariskiLiftedCommRingSheaf.{u, u + 1} T).1
  let B := structureSheafCommRing Y
  let _ : MonoidalCategory (Sheaf J (Type (u + 1))) :=
    CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory
  let _ : MonoidalCategory (Sheaf K (Type (u + 1))) :=
    CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory
  let _ : @BraidedCategory (Sheaf J (Type (u + 1))) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  let _ : @BraidedCategory (Sheaf K (Type (u + 1))) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  let _ : Limits.PreservesLimitsOfSize.{0, 0} g.R := g.adj.rightAdjoint_preservesLimits
  let _ : Limits.PreservesFiniteProducts g.R := inferInstance
  let _ : g.R.Braided := Functor.Braided.ofChosenFiniteProducts g.R
  have hμ : ∀ (X₁ X₂ : Sheaf K (Type (u + 1))) (U : (AsSmall.{u + 1} T.Opens)ᵒᵖ)
      (x : X₁.obj.obj (F.op.obj U)) (y : X₂.obj.obj (F.op.obj U)),
      (Functor.LaxMonoidal.μ g.R X₁ X₂).hom.app U (x, y) = (x, y) := by
    intro X₁ X₂ U x y
    have h₁ := ConcreteCategory.congr_hom (CC := fun X ↦ X) (NatTrans.congr_app
      (congrArg InducedCategory.Hom.hom (Functor.Monoidal.μ_fst g.R X₁ X₂)) U) (x, y)
    have h₂ := ConcreteCategory.congr_hom (CC := fun X ↦ X) (NatTrans.congr_app
      (congrArg InducedCategory.Hom.hom (Functor.Monoidal.μ_snd g.R X₁ X₂)) U) (x, y)
    exact Prod.ext h₁ h₂
  have hadd : ∀ (U : (AsSmall.{u + 1} T.Opens)ᵒᵖ)
      (x y : E.val.obj (F.op.obj U)),
      @HAdd.hAdd
        ((((Sheaf.moduleDirectImage φ).obj E).val).obj U)
        ((((Sheaf.moduleDirectImage φ).obj E).val).obj U)
        ((((Sheaf.moduleDirectImage φ).obj E).val).obj U)
        instHAdd x y =
      @HAdd.hAdd
        (E.val.obj (F.op.obj U))
        (E.val.obj (F.op.obj U))
        (E.val.obj (F.op.obj U))
        instHAdd x y := by
    intro U x y
    let X := (SheafOfModules.toSheaf (TauCeti.SheafOfModules.ringCatSheaf B) ⋙
      sheafCompose K (forget AddCommGrpCat.{u + 1})).obj E
    let _ : AddGrpObj X := Sheaf.moduleSheafAdditiveObject B E
    change (g.R.map (AddMonObj.add (X := X))).hom.app U
      ((Functor.LaxMonoidal.μ g.R X X).hom.app U (x, y)) = x + y
    rw [hμ X X U x y]
    rfl
  let C := T.restrictFunctor ⋙ Over.forget T
  let γ : ∀ W : T.Opens, T.ringCatSheaf.obj.obj (op W) →+*
      globalFunctions (yoneda.obj (C.obj W)) := fun W =>
    (representedGlobalSectionsEvaluation (C.obj W)).symm.toRingHom.comp
      (T.restrictFunctorΓ.inv.app (op W)).hom
  have hring : ∀ (U : (AsSmall.{u + 1} T.Opens)ᵒᵖ)
      (r : (TauCeti.SheafOfModules.ringCatSheaf A).obj.obj U),
      (((Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction g).homEquiv A B)
        φ.structureMap).hom.app U r =
      ((structureSheafComparison (schemeStack T)).inv.hom.app (F.op.obj U))
        (((toSheafify K (structurePresheaf Y ⋙ forget₂ CommRingCat RingCat)).app (F.op.obj U))
          (γ (e.inverse.obj U.unop) r.down)) := by
    intro U r
    have hL : (((Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction g).homEquiv A B)
        φ.structureMap).hom.app U r =
      ((toSheafify K (structurePresheaf Y)).app (F.op.obj U)) (γ (e.inverse.obj U.unop) r.down) := by
      have hadj : ((Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction g).homEquiv A B)
          φ.structureMap = _ :=
        Equiv.apply_symm_apply
          ((Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction g).homEquiv A B) _
      let _ : G.IsContinuous J₀ K :=
        openRestriction_isContinuous Y T G
          (NatIso.ofComponents (fun _ => Iso.refl _) (by intros; rfl))
      let _ : F.IsContinuous J K := Functor.isContinuous_comp e.inverse G J J₀ K
      have hδ := Classical.choose_spec (Sheaf.ringedDirectImage_precomposition F g rfl) B
      have hδ_app : ∀ s : B.obj.obj (F.op.obj U),
          ((Classical.choose (Sheaf.ringedDirectImage_precomposition F g rfl)).hom.app B).hom.app U s = s := by
        intro s
        exact ConcreteCategory.congr_hom (CC := fun X => X)
          (NatTrans.congr_app (congrArg InducedCategory.Hom.hom hδ) U) s
      have heval := ConcreteCategory.congr_hom
        (NatTrans.congr_app (congrArg InducedCategory.Hom.hom hadj) U) r
      exact heval.trans (hδ_app _)
    have hR : ((structureSheafComparison (schemeStack T)).inv.hom.app (F.op.obj U))
        (((toSheafify K (structurePresheaf Y ⋙ forget₂ CommRingCat RingCat)).app (F.op.obj U))
          (γ (e.inverse.obj U.unop) r.down)) =
      ((toSheafify K (structurePresheaf Y)).app (F.op.obj U))
        (γ (e.inverse.obj U.unop) r.down) := by
      dsimp only [structureSheafComparison, Iso.trans_inv, ObjectProperty.isoMk]
      have hcancel := ConcreteCategory.congr_hom
        (NatTrans.congr_app
          (CategoryTheory.isoSheafify K (structurePresheaf_isSheaf (schemeStack T))).hom_inv_id
          (F.op.obj U))
        (γ (e.inverse.obj U.unop) r.down)
      change (toSheafify K (structurePresheaf Y)).app (F.op.obj U)
        ((CategoryTheory.isoSheafify K (structurePresheaf_isSheaf (schemeStack T))).inv.app
          (F.op.obj U)
          (((toSheafify K (structurePresheaf Y ⋙ forget₂ CommRingCat RingCat)).app (F.op.obj U))
            (γ (e.inverse.obj U.unop) r.down))) = _
      exact congrArg ((toSheafify K (structurePresheaf Y)).app (F.op.obj U)) hcancel
    exact hL.trans hR.symm
  have hsmul : ∀ (U : (AsSmall.{u + 1} T.Opens)ᵒᵖ)
      (r : (TauCeti.SheafOfModules.ringCatSheaf A).obj.obj U)
      (x : E.val.obj (F.op.obj U)),
      @HSMul.hSMul
        ((TauCeti.SheafOfModules.ringCatSheaf A).obj.obj U)
        ((((Sheaf.moduleDirectImage φ).obj E).val).obj U)
        ((((Sheaf.moduleDirectImage φ).obj E).val).obj U)
        instHSMul r x =
      @HSMul.hSMul
        (T.ringCatSheaf.obj.obj (e.inverse.op.obj U))
        ((((zariskiRestriction Y T chart.v chart.isEtale).obj
          ((SheafOfModules.restrictScalars.{u + 1}
            (structureSheafComparison (schemeStack T)).inv).obj E)).val).obj
          (e.inverse.op.obj U))
        ((((zariskiRestriction Y T chart.v chart.isEtale).obj
          ((SheafOfModules.restrictScalars.{u + 1}
            (structureSheafComparison (schemeStack T)).inv).obj E)).val).obj
          (e.inverse.op.obj U))
        instHSMul r.down x := by
    intro U r x
    let X := (SheafOfModules.toSheaf (TauCeti.SheafOfModules.ringCatSheaf B) ⋙
      sheafCompose K (forget AddCommGrpCat.{u + 1})).obj E
    let SR := (sheafCompose K (forget CommRingCat.{u + 1})).obj B
    let s : B.obj.obj (F.op.obj U) :=
      (((Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction g).homEquiv A B)
        φ.structureMap).hom.app U r
    have h1 : (g.R.map (Sheaf.moduleSheafScalarAction B E)).hom.app U
        ((Functor.LaxMonoidal.μ g.R SR X).hom.app U (s, x)) = s • x := by
      rw [hμ SR X U s x]
      rfl
    exact h1.trans (congrArg (fun c : B.obj.obj (F.op.obj U) => c • x) (hring U r))
  refine ⟨PresheafOfModules.isoMk (fun U => ?_) (fun {U V} i => ?_)⟩
  · let W := e.inverse.op.obj U
    let homU : ((nativeZariskiPresheafLift T).obj M).obj U ⟶
        (((Sheaf.moduleDirectImage φ).obj E).val).obj U :=
      ModuleCat.ofHom
        (X := ((nativeZariskiPresheafLift T).obj M).obj U)
        (Y := (((Sheaf.moduleDirectImage φ).obj E).val).obj U)
        { toFun := fun x => (hM.hom.app W) x
          map_add' := fun x y =>
            (map_add (hM.hom.app W).hom x y).trans (hadd U _ _).symm
          map_smul' := fun r x =>
            ((hM.hom.app W).hom.map_smul r.down x).trans (hsmul U r _).symm }
    let invU : (((Sheaf.moduleDirectImage φ).obj E).val).obj U ⟶
        ((nativeZariskiPresheafLift T).obj M).obj U :=
      ModuleCat.ofHom
        (X := (((Sheaf.moduleDirectImage φ).obj E).val).obj U)
        (Y := ((nativeZariskiPresheafLift T).obj M).obj U)
        { toFun := fun y => (hM.inv.app W) y
          map_add' := fun y₁ y₂ =>
            (congrArg (hM.inv.app W) (hadd U y₁ y₂)).trans ((hM.inv.app W).hom.map_add' y₁ y₂)
          map_smul' := fun r y =>
            (congrArg (hM.inv.app W) (hsmul U r y)).trans
              ((hM.inv.app W).hom.map_smul r.down y) }
    exact
      { hom := homU
        inv := invU
        hom_inv_id := by
          apply ModuleCat.hom_ext
          apply LinearMap.ext
          intro x
          exact congrArg (fun f => (f.app W) x) hM.hom_inv_id
        inv_hom_id := by
          apply ModuleCat.hom_ext
          apply LinearMap.ext
          intro y
          exact congrArg (fun f => (f.app W) y) hM.inv_hom_id }
  · apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact ConcreteCategory.congr_hom (hM.hom.naturality (e.inverse.op.map i)) x

end HodgeAtoms.Stack
