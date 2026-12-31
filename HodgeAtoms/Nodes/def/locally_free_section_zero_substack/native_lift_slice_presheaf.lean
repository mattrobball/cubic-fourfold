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
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.PushforwardExact
import StacksFrontier.AlgebraicGeometry.StalkFreeBridge.StalkFree
import StacksFrontier.AlgebraicGeometry.Simplicial.ZariskiCoversTop
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Restriction
import TauCeti.Algebra.Category.ModuleCat.Sheaf.GeneratingSections
import TauCeti.Algebra.Category.ModuleCat.Sheaf.LocallyFree

import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.native_zariski_presheaf_lift_iso_direct_image
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_module_native.projective_bundle_test_module_large.api

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
  TauCeti.AlgebraicGeometry.Spaces Opposite HodgeAtoms.SchemeEtaleZariski
  _root_.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u
set_option backward.isDefEq.respectTransparency false in
/-- The presheaf-level native Zariski lift over a slice: reindex a module presheaf on the
slice over `U` along the slice-chart functor, lift its sections through `ULift`, and transport
scalars along the lifted ring equivalence. -/
noncomputable def nativeLiftSlicePresheaf (T : Scheme.{u}) (U : T.Opens) :
    PresheafOfModules.{u} (T.ringCatSheaf.over U).obj ⥤
    PresheafOfModules.{u + 1}
      ((ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T).1).over
        (AsSmall.equiv.functor.obj U)).obj :=
  let e : T.Opens ≌ AsSmall.{u + 1} T.Opens := AsSmall.equiv
      let E : Over (e.functor.obj U) ⥤ Over U :=
        { obj := fun W => Over.mk (e.inverse.map W.hom)
          map := fun {W₁ W₂} f => Over.homMk (e.inverse.map f.left)
            ((Functor.map_comp e.inverse f.left W₂.hom).symm.trans
              (congrArg e.inverse.map (Over.w f))) };
      { obj := fun P =>
          letI : ∀ W, Module
              (((ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T).1).over
                (e.functor.obj U)).obj.obj W)
              ((E.op ⋙ P.presheaf ⋙ AddCommGrpCat.uliftFunctor.{u + 1, u}).obj W) :=
            fun W => Module.compHom (ULift (P.obj (Opposite.op (E.obj W.unop)))) ULift.ringEquiv.toRingHom
          letI : ∀ Y : Over U, SMul (T.sheaf.obj.obj (Opposite.op Y.left))
              (P.obj (Opposite.op Y)) :=
            fun Y => inferInstanceAs (SMul ((T.ringCatSheaf.over U).obj.obj
              (Opposite.op Y)) (P.obj (Opposite.op Y)))
          PresheafOfModules.ofPresheaf
            (E.op ⋙ P.presheaf ⋙ AddCommGrpCat.uliftFunctor.{u + 1, u})
            (fun {W₁ W₂} f r m => by
              haveI : SMul (T.sheaf.obj.obj
                  (Opposite.op ((E.obj W₁.unop)).left))
                  (P.obj (Opposite.op ((E.obj W₁.unop)))) :=
                inferInstanceAs (SMul ((T.ringCatSheaf.over U).obj.obj
                  (Opposite.op ((E.obj W₁.unop))))
                  (P.obj (Opposite.op ((E.obj W₁.unop)))))
              exact congrArg ULift.up (P.map_smul (E.map f.unop).op r.down m.down))
        map := fun {P Q} h =>
          letI : ∀ Y : Over U, SMul (T.sheaf.obj.obj (Opposite.op Y.left))
              (P.obj (Opposite.op Y)) :=
            fun Y => inferInstanceAs (SMul ((T.ringCatSheaf.over U).obj.obj
              (Opposite.op Y)) (P.obj (Opposite.op Y)))
          letI : ∀ Y : Over U, SMul (T.sheaf.obj.obj (Opposite.op Y.left))
              (Q.obj (Opposite.op Y)) :=
            fun Y => inferInstanceAs (SMul ((T.ringCatSheaf.over U).obj.obj
              (Opposite.op Y)) (Q.obj (Opposite.op Y)))
          PresheafOfModules.homMk
            (Functor.whiskerLeft E.op (Functor.whiskerRight
              ((PresheafOfModules.toPresheaf _).map h) AddCommGrpCat.uliftFunctor.{u + 1, u}))
            (fun W r m => by
              exact congrArg ULift.up
                ((h.app (Opposite.op (E.obj W.unop))).hom.map_smul' r.down m.down))
        map_id := by intros; apply PresheafOfModules.hom_ext; intro W; apply ModuleCat.hom_ext; apply LinearMap.ext; intro x; obtain ⟨m⟩ := x; rfl
        map_comp := by intros; apply PresheafOfModules.hom_ext; intro W; apply ModuleCat.hom_ext; apply LinearMap.ext; intro x; obtain ⟨m⟩ := x; rfl }


set_option backward.isDefEq.respectTransparency false in
/-- The slice native Zariski presheaf lift preserves colimits of any finite discrete shape. -/
theorem nativeLiftSlicePresheaf_preservesColimitsOfShape (T : Scheme.{u})
    (ι : Type (u + 1)) [Finite ι] (U : T.Opens) :
    PreservesColimitsOfShape (Discrete ι) (nativeLiftSlicePresheaf T U) := by
  let e : T.Opens ≌ AsSmall.{u + 1} T.Opens := AsSmall.equiv
  refine ⟨fun {K} => ⟨fun {c} hc => ⟨?_⟩⟩⟩
  apply PresheafOfModules.evaluationJointlyReflectsColimits
  intro W
  haveI : (ModuleCat.restrictScalars (ULift.ringEquiv (R := (T.ringCatSheaf.over U).obj.obj (Opposite.op (Over.mk (e.inverse.map W.unop.hom))))).toRingHom).IsEquivalence :=
    (ModuleCat.restrictScalarsEquivalenceOfRingEquiv
      (R := ULift ((T.ringCatSheaf.over U).obj.obj (Opposite.op (Over.mk (e.inverse.map W.unop.hom)))))
      (S := (T.ringCatSheaf.over U).obj.obj (Opposite.op (Over.mk (e.inverse.map W.unop.hom))))
      ULift.ringEquiv).isEquivalence_functor
  exact isColimitOfPreserves
    (((PresheafOfModules.evaluation (T.ringCatSheaf.over U).obj
        (Opposite.op (Over.mk (e.inverse.map W.unop.hom)))) ⋙
      ModuleCat.uliftFunctor.{u + 1, u} _ ⋙
      ModuleCat.restrictScalars (ULift.ringEquiv.{u, u + 1}
        (R := (T.ringCatSheaf.over U).obj.obj
          (Opposite.op (Over.mk (e.inverse.map W.unop.hom))))).toRingHom)) hc


set_option backward.isDefEq.respectTransparency false in
/-- The free module on the lifted index type over the slice ring is isomorphic to the
restriction of the native Zariski lift of `GU` to the chart object, given a frame `σ` for
`GU` over `U` whose index type is in bijection with `Fin ρ`. -/
theorem nativeLiftSlicePresheaf_freeIso (T : Scheme.{u})
    (U : T.Opens) (GU : FiniteLocallyFreeSheaf T) (ρ : ℕ)
    (σ : (GU.obj.over U).GeneratingSections) [IsIso σ.π] [Finite σ.I]
    (hσI : Nonempty (σ.I ≃ Fin ρ)) :
    Nonempty (SheafOfModules.free
        (R := (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T).1).over
          (AsSmall.equiv.functor.obj U)) (ULift.{u + 1} σ.I) ≅
      ((nativeZariskiModuleLift T).obj GU.obj).over (AsSmall.equiv.functor.obj U)) := by
  classical
  let FU := (SheafOfModules.forget (T.ringCatSheaf.over U)) ⋙
    nativeLiftSlicePresheaf T U ⋙ PresheafOfModules.sheafification (𝟙 _)
  haveI : PreservesColimitsOfShape (Discrete (ULift.{u + 1} σ.I)) FU := by
    haveI : PreservesColimitsOfShape (Discrete (ULift.{u + 1} σ.I))
        (nativeLiftSlicePresheaf T U) :=
      nativeLiftSlicePresheaf_preservesColimitsOfShape T (ULift.{u + 1} σ.I) U
    haveI : PreservesColimitsOfShape (Discrete (ULift.{u + 1} σ.I))
        (SheafOfModules.forget (T.ringCatSheaf.over U)) := by infer_instance
    exact ⟨fun {K} => ⟨fun {c} hc =>
      ⟨isColimitOfPreserves (PresheafOfModules.sheafification (𝟙 _))
        (isColimitOfPreserves (nativeLiftSlicePresheaf T U)
          (isColimitOfPreserves (SheafOfModules.forget (T.ringCatSheaf.over U)) hc))⟩⟩⟩
  have hFUunit : Nonempty (FU.obj (SheafOfModules.unit (T.ringCatSheaf.over U)) ≅
      SheafOfModules.unit
        ((ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T).1).over
          (AsSmall.equiv.functor.obj U))) := by
    have hpre : Nonempty (((nativeLiftSlicePresheaf T U).obj (SheafOfModules.unit (T.ringCatSheaf.over U)).val) ≅
        (SheafOfModules.unit
          ((ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T).1).over
            (AsSmall.equiv.functor.obj U))).val) :=
      ⟨PresheafOfModules.isoMk (fun _ => eqToIso rfl) (fun _ _ _ => by
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro m
        rfl)⟩
    exact ⟨(PresheafOfModules.sheafification (𝟙 _)).mapIso hpre.some ≪≫
      TauCeti.SheafOfModules.sheafificationIso _ _⟩
  have αNat : (Discrete.functor fun _ : ULift.{u + 1} σ.I =>
        SheafOfModules.unit ((ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T).1).over
          (AsSmall.equiv.functor.obj U))) ≅
      (Discrete.functor fun _ : ULift.{u + 1} σ.I =>
        SheafOfModules.unit (T.ringCatSheaf.over U)) ⋙ FU :=
    NatIso.ofComponents (fun ⟨j⟩ => hFUunit.some.symm)
      (by
        intro j j' f
        obtain ⟨a⟩ := j
        obtain ⟨b⟩ := j'
        obtain rfl : a = b := f.eq
        show (𝟙 _) ≫ hFUunit.some.inv = hFUunit.some.inv ≫ FU.map (𝟙 _)
        simp)
  have e1 : SheafOfModules.free
        (R := (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T).1).over
          (AsSmall.equiv.functor.obj U)) (ULift.{u + 1} σ.I) ≅
      FU.obj
        (SheafOfModules.free (R := T.ringCatSheaf.over U)
          σ.I) :=
    (SheafOfModules.isColimitFreeCofan _).coconePointUniqueUpToIso
        (Limits.coproductIsCoproduct _) ≪≫
      Limits.HasColimit.isoOfNatIso αNat ≪≫
      (preservesColimitIso FU
        (Discrete.functor fun _ : ULift.{u + 1} σ.I =>
          SheafOfModules.unit (T.ringCatSheaf.over U))).symm ≪≫
      (FU).mapIso
        ((Limits.coproductIsCoproduct _).coconePointUniqueUpToIso
          ((Cofan.isColimitEquivOfEquiv Equiv.ulift
            (SheafOfModules.freeCofan σ.I))
            (SheafOfModules.isColimitFreeCofan _)) ≪≫
          ((SheafOfModules.isColimitFreeCofan _).coconePointUniqueUpToIso
            (Limits.coproductIsCoproduct _)).symm)
  have e2 : FU.obj
        (SheafOfModules.free (R := T.ringCatSheaf.over U)
          σ.I) ≅
      FU.obj (GU.obj.over U) :=
    (FU).mapIso (asIso σ.π)
  have e3 : FU.obj (GU.obj.over U) ≅
      ((nativeZariskiModuleLift T).obj GU.obj).over (AsSmall.equiv.functor.obj U) := by
    have hpreIso : (PresheafOfModules.pushforward
          (TauCeti.SheafOfModules.pushforwardRingIso
            (Over.forget (AsSmall.equiv.functor.obj U))
            (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T).1)).inv).obj
          ((nativeZariskiPresheafLift T).obj GU.obj) ≅
        (nativeLiftSlicePresheaf T U).obj ((GU.obj.over U).val) :=
      PresheafOfModules.isoMk (fun _ => eqToIso rfl) (fun _ _ _ => by
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        obtain ⟨m⟩ := x
        rfl)
    exact (PresheafOfModules.sheafification (𝟙 _)).mapIso hpreIso.symm ≪≫
      (TauCeti.SheafOfModules.pushforwardSheafificationIso
        (Over.forget (AsSmall.equiv.functor.obj U))
        (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T).1)
        ((nativeZariskiPresheafLift T).obj GU.obj)).symm ≪≫
      (SheafOfModules.overFunctor _ (AsSmall.equiv.functor.obj U)).mapIso
        (eqToIso (nativeZariskiModuleLift_obj T GU.obj).symm)
  exact ⟨e1 ≪≫ e2 ≪≫ e3⟩

end HodgeAtoms.Stack
