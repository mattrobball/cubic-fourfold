module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.projective_bundle_lifted_comparison_public.projectiveBundleLiftedComparison
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_etalePresheaf
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.etaleSiteHomToCoGroth
public import HodgeAtoms.Nodes.«def».stack_layer.represented_global_sections_evaluation
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.etale_test_pullback_initial_sections_equiv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.smooth_virtual_class.behrend_fantechi_open_restriction_datum.etale_postcomp_pullback_iso
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.etale_test_pullback_initial_sections_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.chart_section_pullback.laws
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.etale_test_pullback_initial_sections_natural
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.coherence_app
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_composite_section_pair_naturality.api
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.projective_bundle_lifted_comparison_public.projectiveBundleLiftedComparison.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dm_stack_nowhere_vanishing_section.api
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.PowerPresentationSequences
import HodgeAtoms.Nodes.«def».stack_layer.global_functions_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_direct_image.api.map_app
import HodgeAtoms.Nodes.«def».stack_layer.represented_global_sections_evaluation.api
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_module_native.projective_bundle_test_etale_pullback.api

public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open HodgeAtoms.SchemeEtaleZariski
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

open CategoryTheory.Limits

set_option quotPrecheck false in
local notation "chartTop " T:max => (zariskiRestrictionSiteFunctor (schemeStack T).toSchPseudofunctor T
  (((schemeEtaleComparisonFunctor T).obj (Scheme.Etale.mk (𝟙 T))).object).v
  (((schemeEtaleComparisonFunctor T).obj (Scheme.Etale.mk (𝟙 T))).object).isEtale).obj ⊤

set_option quotPrecheck false in
local notation "restrictL " Y:max L:max =>
  ((SheafOfModules.restrictScalars (structureSheafComparison Y).hom).obj L :
    SheafOfModules (ringCatSheaf (structureSheafCommRing (Y).toSchPseudofunctor)))

set_option quotPrecheck false in
local notation "TT" U:max j:max => (etaleElemToCoGroth U j).base

set_option quotPrecheck false in
local notation "gAt" U:max j:max => projectiveBundlePoint (etaleElemToCoGroth U j)

set_option backward.isDefEq.respectTransparency false in
/-- The structure sheaf comparison sends the commutative sheafification unit to the ring
sheafification unit, on sections over any étale object. -/
private theorem structureSheafComparison_toSheafify_app {Y : StackInGroupoids.{u}}
    (hY : IsDeligneMumford Y) (V : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
    (c : ↥((structurePresheaf Y.toSchPseudofunctor).obj (op V))) :
    ((structureSheafComparison Y).hom.hom.app (op V)).hom
        ((toSheafify (etaleTopology Y.toSchPseudofunctor)
          (structurePresheaf Y.toSchPseudofunctor)).app (op V) c) =
      ((toSheafify (etaleTopology Y.toSchPseudofunctor)
        (structurePresheaf Y.toSchPseudofunctor ⋙
          forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).app (op V)).hom c := by
  have hr := structurePresheaf_isSheaf Y
  have hc := Presheaf.isSheaf_of_isSheaf_comp (etaleTopology Y.toSchPseudofunctor)
    (structurePresheaf Y.toSchPseudofunctor) (forget₂ CommRingCat.{u + 1} RingCat.{u + 1}) hr
  let ir := isoSheafify _ hr
  let ic := isoSheafify _ hc
  rw [← isoSheafify_hom _ hc, ← isoSheafify_hom _ hr]
  apply (ConcreteCategory.bijective_of_isIso (ir.inv.app (op V))).injective
  refine (structureSheafComparison_hom_inv_app_apply hY hr hc V
    (ic.hom.app (op V) c)).trans ?_
  exact (Iso.hom_inv_id_apply (ic.app (op V)) c).trans
    (Iso.hom_inv_id_apply (ir.app (op V)) c).symm

set_option backward.isDefEq.respectTransparency false in
/-- Pulling the structure section `ρ` on `U` back along the chart isomorphism gives the
represented global section obtained from its evaluation at the initial element `j`. -/
private theorem initialChart_globalFunctionsMap_eq {Y : StackInGroupoids.{u}}
    (U : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor) (j : U.V.obj.Elements)
    (i : IsInitial j)
    (ρ : (structurePresheaf Y.toSchPseudofunctor ⋙ forget₂ CommRingCat RingCat.{u+1}).obj
      (op U)) :
    globalFunctionsMap (eqToHom (etalePostcompFunctor_obj_underlying (gAt U j)
        (initialPoint_etale U j i) (chartTop (TT U j))).symm ≫
        (initialChartIso U j i).hom.φ).hom ρ =
      (representedGlobalSectionsEvaluation (⊤ : (TT U j).Opens).toScheme).symm
        ((TT U j).restrictFunctorΓ.inv.app (op ⊤) (etaleGlobalEval U j ρ)) := by
  let T : Scheme.{u} := (etaleElemToCoGroth U j).base
  let θ := initialChartIso U j i
  have hunder := etalePostcompFunctor_obj_underlying (gAt U j) (initialPoint_etale U j i)
    (chartTop (TT U j))
  apply Subtype.ext
  funext k
  rw [globalFunctionsMap_apply_val]
  have hflat : (Scheme.Γ.map (k.val ≫ (⊤ : T.Opens).ι).op).hom (ρ.1 j) =
      ρ.1 ((NatTrans.mapElements (eqToHom hunder.symm ≫ θ.hom.φ).hom).obj k) := by
    have h := ρ.2 (j := j) (j' := (NatTrans.mapElements (eqToHom hunder.symm ≫ θ.hom.φ).hom).obj k)
      { hom := (k.val ≫ (⊤ : T.Opens).ι).op, map_val := (initialChartPair_φ_app U j i _ _).symm }
    exact h
  rw [← hflat]
  have hR := etaleZariskiDirectImage_function_apply T (⊤ : T.Opens)
    (show T.presheaf.obj (op (⊤ : T.Opens)) from etaleGlobalEval U j ρ) k
  exact (ConcreteCategory.congr_hom
    (Scheme.Hom.app_eq_appLE (k.val ≫ (⊤ : T.Opens).ι)) (ρ.1 j)).trans hR.symm

set_option backward.isDefEq.respectTransparency false in
/-- The scalar identity behind `initialSectionsEquivOf_smul`: transporting the sheafified
evaluation of `ρ` at `j` back to `Y` agrees with restricting the sheafification of `ρ` along
the chart isomorphism. -/
private theorem initialSections_scalar_eq {Y : StackInGroupoids.{u}} (hY : IsDeligneMumford Y)
    (U : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor) (j : U.V.obj.Elements)
    (i : IsInitial j)
    (ρ : (structurePresheaf Y.toSchPseudofunctor ⋙ forget₂ CommRingCat RingCat.{u+1}).obj
      (op U)) :
    letI := etalePostcomp_isContinuous hY (schemeStack_isDeligneMumford (TT U j)) (gAt U j)
      (initialPoint_etale U j i)
    ((structureSheafComparison Y).hom.hom.app
        (op ((etalePostcompFunctor (gAt U j) (initialPoint_etale U j i)).obj
          (chartTop (TT U j))))).hom
        (((etalePostcompRingCatIso hY (schemeStack_isDeligneMumford (TT U j)) (gAt U j)
            (initialPoint_etale U j i)).hom.hom.app (op (chartTop (TT U j)))).hom
          ((toSheafify (etaleTopology (schemeStack (TT U j)).toSchPseudofunctor)
            (structurePresheaf (schemeStack (TT U j)).toSchPseudofunctor)).app
            (op (chartTop (TT U j)))
            ((representedGlobalSectionsEvaluation (⊤ : (TT U j).Opens).toScheme).symm
              ((TT U j).restrictFunctorΓ.inv.app (op ⊤) (etaleGlobalEval U j ρ))))) =
      ((structureSheaf Y.toSchPseudofunctor).obj.map (initialChartIso U j i).hom.op).hom
        (((toSheafify (etaleTopology Y.toSchPseudofunctor)
          (structurePresheaf Y.toSchPseudofunctor ⋙
            forget₂ CommRingCat RingCat.{u+1})).app (op U)).hom ρ) := by
  letI := etalePostcomp_isContinuous hY (schemeStack_isDeligneMumford (TT U j)) (gAt U j)
    (initialPoint_etale U j i)
  let T : Scheme.{u} := (etaleElemToCoGroth U j).base
  let hT := schemeStack_isDeligneMumford T
  let g := gAt U j
  let hg := initialPoint_etale U j i
  let KT := chartTop T
  let θ := initialChartIso U j i
  let F := etalePostcompFunctor g hg
  let R0 : (AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)ᵒᵖ ⥤ RingCat.{u + 1} :=
    structurePresheaf Y.toSchPseudofunctor ⋙ forget₂ CommRingCat.{u + 1} RingCat.{u + 1}
  let α : R0 ⟶ (structureSheaf Y.toSchPseudofunctor).obj :=
    toSheafify (etaleTopology Y.toSchPseudofunctor) R0
  let preSigma := (representedGlobalSectionsEvaluation (⊤ : T.Opens).toScheme).symm
    (T.restrictFunctorΓ.inv.app (op ⊤) (etaleGlobalEval U j ρ))
  have hunder : (F.obj KT).V = KT.V := etalePostcompFunctor_obj_underlying g hg KT
  have hcoreK : globalFunctionsMap (eqToHom hunder.symm ≫ θ.hom.φ).hom ρ = preSigma :=
    initialChart_globalFunctionsMap_eq U j i ρ
  have hcmp := structureSheafComparison_toSheafify_app hY (F.obj KT)
  have hring := etalePostcompRingCatIso_hom_app_toSheafify hY hT g hg KT preSigma
  have hnatα : (α.app (op (F.obj KT))).hom (R0.map θ.hom.op ρ) =
      ((structureSheaf Y.toSchPseudofunctor).obj.map θ.hom.op).hom ((α.app (op U)).hom ρ) :=
    ConcreteCategory.congr_hom (α.naturality θ.hom.op) ρ
  have hgf : ∀ {V₁ V₂ W' : Spaces.AlgSpace.{u}} (h : V₁ = V₂) (ψ : V₁ ⟶ W')
      (e' : CommRingCat.of (globalFunctions V₂.obj) = CommRingCat.of (globalFunctions V₁.obj))
      (r : globalFunctions W'.obj),
      (eqToHom e').hom (globalFunctionsMap (eqToHom h.symm ≫ ψ).hom r) =
        globalFunctionsMap ψ.hom r := by
    intro V₁ V₂ W' h ψ e' r
    subst h
    simp
  have heqTo : ((eqToHom (etalePostcomp_structurePresheaf_obj g hg KT)).hom preSigma) =
      R0.map θ.hom.op ρ :=
    (congrArg (fun r => (eqToHom (etalePostcomp_structurePresheaf_obj g hg KT)).hom r)
      hcoreK.symm).trans (hgf hunder θ.hom.φ _ ρ)
  calc _ = ((structureSheafComparison Y).hom.hom.app (op (F.obj KT))).hom
          (((toSheafify (etaleTopology Y.toSchPseudofunctor)
            (structurePresheaf Y.toSchPseudofunctor)).app (op (F.obj KT))).hom
            ((eqToHom (etalePostcomp_structurePresheaf_obj g hg KT)).hom preSigma)) :=
        congrArg ((structureSheafComparison Y).hom.hom.app (op (F.obj KT))).hom hring
    _ = (α.app (op (F.obj KT))).hom
          ((eqToHom (etalePostcomp_structurePresheaf_obj g hg KT)).hom preSigma) :=
        hcmp _
    _ = (α.app (op (F.obj KT))).hom (R0.map θ.hom.op ρ) := congrArg _ heqTo
    _ = _ := hnatα

set_option backward.isDefEq.respectTransparency false in
set_option cleanup.letToHave false in
/-- Middle step of `initialSections_smul_core`: restricting the sheafified scalar product
along the chart isomorphism equals the transformed scalar times the restriction of the
section, read in the pushforward module. -/
private theorem initialSections_smul_mid {Y : StackInGroupoids.{u}} (hY : IsDeligneMumford Y)
    (L : SheafOfModules.{u+1} (structureSheaf Y.toSchPseudofunctor))
    (U : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor) (j : U.V.obj.Elements)
    (i : IsInitial j)
    (ρ : (structurePresheaf Y.toSchPseudofunctor ⋙ forget₂ CommRingCat RingCat.{u+1}).obj
      (op U)) (s : L.val.obj (op U)) :
    letI := etalePostcomp_isContinuous hY (schemeStack_isDeligneMumford (TT U j)) (gAt U j)
      (initialPoint_etale U j i)
    (restrictL Y L).val.map (initialChartIso U j i).hom.op
        (((toSheafify (etaleTopology Y.toSchPseudofunctor)
          (structurePresheaf Y.toSchPseudofunctor ⋙
            forget₂ CommRingCat RingCat.{u+1})).app (op U)).hom ρ • s) =
      ((toSheafify (etaleTopology (schemeStack (TT U j)).toSchPseudofunctor)
          (structurePresheaf (schemeStack (TT U j)).toSchPseudofunctor)).app
          (op (chartTop (TT U j)))
          ((representedGlobalSectionsEvaluation (⊤ : (TT U j).Opens).toScheme).symm
            ((TT U j).restrictFunctorΓ.inv.app (op ⊤) (etaleGlobalEval U j ρ)))) •
        (show ((SheafOfModules.pushforward.{u + 1}
            (F := etalePostcompFunctor (gAt U j) (initialPoint_etale U j i))
            (etalePostcompRingCatIso hY (schemeStack_isDeligneMumford (TT U j)) (gAt U j)
              (initialPoint_etale U j i)).hom).obj (restrictL Y L)).val.obj
            (op (chartTop (TT U j))) from
          (restrictL Y L).val.map (initialChartIso U j i).hom.op s) := by
  let T : Scheme.{u} := (etaleElemToCoGroth U j).base
  let hT := schemeStack_isDeligneMumford T
  let g := projectiveBundlePoint (etaleElemToCoGroth U j)
  let hg := initialPoint_etale U j i
  let KT := (zariskiRestrictionSiteFunctor (schemeStack T).toSchPseudofunctor T
    (((schemeEtaleComparisonFunctor T).obj (Scheme.Etale.mk (𝟙 T))).object).v
    (((schemeEtaleComparisonFunctor T).obj (Scheme.Etale.mk (𝟙 T))).object).isEtale).obj ⊤
  let θ := initialChartIso U j i
  let F := etalePostcompFunctor g hg
  letI := etalePostcomp_isContinuous hY hT g hg
  let ringIso := etalePostcompRingCatIso hY hT g hg
  let R0 : (AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)ᵒᵖ ⥤ RingCat.{u + 1} :=
    structurePresheaf Y.toSchPseudofunctor ⋙ forget₂ CommRingCat.{u + 1} RingCat.{u + 1}
  let α : R0 ⟶ (structureSheaf Y.toSchPseudofunctor).obj :=
    toSheafify (etaleTopology Y.toSchPseudofunctor) R0
  let preSigma := (representedGlobalSectionsEvaluation (⊤ : T.Opens).toScheme).symm
    (T.restrictFunctorΓ.inv.app (op ⊤) (etaleGlobalEval U j ρ))
  let σ : (ringCatSheaf (structureSheafCommRing (schemeStack T).toSchPseudofunctor)).obj.obj
      (op KT) :=
    (toSheafify (etaleTopology (schemeStack T).toSchPseudofunctor)
      (structurePresheaf (schemeStack T).toSchPseudofunctor)).app (op KT) preSigma
  have hstar : ((structureSheafComparison Y).hom.hom.app (op (F.obj KT))).hom
        ((ringIso.hom.hom.app (op KT)).hom σ) =
      ((structureSheaf Y.toSchPseudofunctor).obj.map θ.hom.op).hom ((α.app (op U)).hom ρ) :=
    initialSections_scalar_eq hY U j i ρ
  have hpush : σ • (show ((SheafOfModules.pushforward.{u + 1} (F := F)
        ringIso.hom).obj (restrictL Y L)).val.obj (op KT) from (restrictL Y L).val.map θ.hom.op s) =
      ((ringIso.hom.hom.app (op KT)).hom σ) • ((restrictL Y L).val.map θ.hom.op s) :=
    ModuleCat.restrictScalars.smul_def (ringIso.hom.hom.app (op KT)).hom σ
      ((restrictL Y L).val.map θ.hom.op s)
  have hLres : ((ringIso.hom.hom.app (op KT)).hom σ) • ((restrictL Y L).val.map θ.hom.op s) =
      (((structureSheafComparison Y).hom.hom.app (op (F.obj KT))).hom
        ((ringIso.hom.hom.app (op KT)).hom σ)) •
        (show ↑(L.val.obj (op (F.obj KT))) from (restrictL Y L).val.map θ.hom.op s) :=
    ModuleCat.restrictScalars.smul_def
      ((structureSheafComparison Y).hom.hom.app (op (F.obj KT))).hom
      ((ringIso.hom.hom.app (op KT)).hom σ) ((restrictL Y L).val.map θ.hom.op s)
  refine (PresheafOfModules.map_smul L.val θ.hom.op _ s).trans ?_
  refine Eq.trans ?_ (hpush.trans hLres).symm
  rw [hstar]
  rfl

set_option backward.isDefEq.respectTransparency false in
set_option cleanup.letToHave false in
/-- Step 5 of `initialSectionsEquivOf_smul`, stated on the explicit composite: the scalar
moves through the two comparison isomorphisms and the two scalar restrictions. -/
private theorem initialSections_smul_core {Y : StackInGroupoids.{u}} (hY : IsDeligneMumford Y)
    (L : SheafOfModules.{u+1} (structureSheaf Y.toSchPseudofunctor))
    (U : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor) (j : U.V.obj.Elements)
    (i : IsInitial j)
    (C : letI := (etalePostcomp_isContinuous hY (schemeStack_isDeligneMumford (etaleElemToCoGroth U j).base)
        (projectiveBundlePoint (etaleElemToCoGroth U j)) (initialPoint_etale U j i))
      Sheaf.modulePullback (structureSheafCommRing Y.toSchPseudofunctor)
        (structureSheafCommRing (schemeStack (etaleElemToCoGroth U j).base).toSchPseudofunctor)
        (inducedEtaleRingedToposMorphism (projectiveBundlePoint (etaleElemToCoGroth U j)) hY
          (schemeStack_isDeligneMumford (etaleElemToCoGroth U j).base)) ≅
        SheafOfModules.pushforward.{u + 1}
          (F := etalePostcompFunctor (projectiveBundlePoint (etaleElemToCoGroth U j))
            (initialPoint_etale U j i))
          (etalePostcompRingCatIso hY (schemeStack_isDeligneMumford (etaleElemToCoGroth U j).base)
            (projectiveBundlePoint (etaleElemToCoGroth U j)) (initialPoint_etale U j i)).hom) (ρ : (structurePresheaf Y.toSchPseudofunctor ⋙ forget₂ CommRingCat RingCat.{u+1}).obj
      (op U)) (s : L.val.obj (op U)) :
    letI := etalePostcomp_isContinuous hY (schemeStack_isDeligneMumford (TT U j)) (gAt U j)
      (initialPoint_etale U j i)
    (projectiveBundleTestEtalePullbackIso hY L (gAt U j)).inv.val.app (op (chartTop (TT U j)))
        ((C.inv.app (restrictL Y L)).val.app (op (chartTop (TT U j)))
          ((restrictL Y L).val.map (initialChartIso U j i).hom.op
            ((((toSheafify (etaleTopology Y.toSchPseudofunctor)
              (structurePresheaf Y.toSchPseudofunctor ⋙
                forget₂ CommRingCat RingCat.{u+1})).app (op U)).hom ρ) • s :
                L.val.obj (op U)))) =
      ((toSheafify (etaleTopology (schemeStack (TT U j)).toSchPseudofunctor)
          (structurePresheaf (schemeStack (TT U j)).toSchPseudofunctor)).app
          (op (chartTop (TT U j)))
          ((representedGlobalSectionsEvaluation (⊤ : (TT U j).Opens).toScheme).symm
            ((TT U j).restrictFunctorΓ.inv.app (op ⊤) (etaleGlobalEval U j ρ)))) •
        (projectiveBundleTestEtalePullbackIso hY L (gAt U j)).inv.val.app
          (op (chartTop (TT U j)))
          ((C.inv.app (restrictL Y L)).val.app (op (chartTop (TT U j)))
            ((restrictL Y L).val.map (initialChartIso U j i).hom.op s)) := by
  letI := etalePostcomp_isContinuous hY (schemeStack_isDeligneMumford (TT U j)) (gAt U j)
    (initialPoint_etale U j i)
  have hmid : (restrictL Y L).val.map (initialChartIso U j i).hom.op (((toSheafify (etaleTopology Y.toSchPseudofunctor)
              (structurePresheaf Y.toSchPseudofunctor ⋙
                forget₂ CommRingCat RingCat.{u+1})).app (op U)).hom ρ • s) =
      ((toSheafify (etaleTopology (schemeStack (TT U j)).toSchPseudofunctor)
          (structurePresheaf (schemeStack (TT U j)).toSchPseudofunctor)).app
          (op (chartTop (TT U j)))
          ((representedGlobalSectionsEvaluation (⊤ : (TT U j).Opens).toScheme).symm
            ((TT U j).restrictFunctorΓ.inv.app (op ⊤) (etaleGlobalEval U j ρ)))) • (show (((SheafOfModules.pushforward.{u + 1}
            (F := etalePostcompFunctor (gAt U j) (initialPoint_etale U j i))
            (etalePostcompRingCatIso hY (schemeStack_isDeligneMumford (TT U j)) (gAt U j)
              (initialPoint_etale U j i)).hom).obj (restrictL Y L))).val.obj (op (chartTop (TT U j))) from (restrictL Y L).val.map (initialChartIso U j i).hom.op s) :=
    initialSections_smul_mid hY L U j i ρ s
  have e2 : (C.inv.app (restrictL Y L)).val.app (op (chartTop (TT U j))) (((toSheafify (etaleTopology (schemeStack (TT U j)).toSchPseudofunctor)
          (structurePresheaf (schemeStack (TT U j)).toSchPseudofunctor)).app
          (op (chartTop (TT U j)))
          ((representedGlobalSectionsEvaluation (⊤ : (TT U j).Opens).toScheme).symm
            ((TT U j).restrictFunctorΓ.inv.app (op ⊤) (etaleGlobalEval U j ρ)))) • (show (((SheafOfModules.pushforward.{u + 1}
            (F := etalePostcompFunctor (gAt U j) (initialPoint_etale U j i))
            (etalePostcompRingCatIso hY (schemeStack_isDeligneMumford (TT U j)) (gAt U j)
              (initialPoint_etale U j i)).hom).obj (restrictL Y L))).val.obj (op (chartTop (TT U j))) from (restrictL Y L).val.map (initialChartIso U j i).hom.op s)) =
      ((toSheafify (etaleTopology (schemeStack (TT U j)).toSchPseudofunctor)
          (structurePresheaf (schemeStack (TT U j)).toSchPseudofunctor)).app
          (op (chartTop (TT U j)))
          ((representedGlobalSectionsEvaluation (⊤ : (TT U j).Opens).toScheme).symm
            ((TT U j).restrictFunctorΓ.inv.app (op ⊤) (etaleGlobalEval U j ρ)))) • (C.inv.app (restrictL Y L)).val.app (op (chartTop (TT U j))) (show (((SheafOfModules.pushforward.{u + 1}
            (F := etalePostcompFunctor (gAt U j) (initialPoint_etale U j i))
            (etalePostcompRingCatIso hY (schemeStack_isDeligneMumford (TT U j)) (gAt U j)
              (initialPoint_etale U j i)).hom).obj (restrictL Y L))).val.obj (op (chartTop (TT U j))) from (restrictL Y L).val.map (initialChartIso U j i).hom.op s) :=
    ((C.inv.app (restrictL Y L)).val.app (op (chartTop (TT U j)))).hom.map_smul _ _
  have e1 : (projectiveBundleTestEtalePullbackIso hY L (gAt U j)).inv.val.app (op (chartTop (TT U j))) (((toSheafify (etaleTopology (schemeStack (TT U j)).toSchPseudofunctor)
          (structurePresheaf (schemeStack (TT U j)).toSchPseudofunctor)).app
          (op (chartTop (TT U j)))
          ((representedGlobalSectionsEvaluation (⊤ : (TT U j).Opens).toScheme).symm
            ((TT U j).restrictFunctorΓ.inv.app (op ⊤) (etaleGlobalEval U j ρ)))) • (C.inv.app (restrictL Y L)).val.app (op (chartTop (TT U j))) (show (((SheafOfModules.pushforward.{u + 1}
            (F := etalePostcompFunctor (gAt U j) (initialPoint_etale U j i))
            (etalePostcompRingCatIso hY (schemeStack_isDeligneMumford (TT U j)) (gAt U j)
              (initialPoint_etale U j i)).hom).obj (restrictL Y L))).val.obj (op (chartTop (TT U j))) from (restrictL Y L).val.map (initialChartIso U j i).hom.op s)) =
      ((toSheafify (etaleTopology (schemeStack (TT U j)).toSchPseudofunctor)
          (structurePresheaf (schemeStack (TT U j)).toSchPseudofunctor)).app
          (op (chartTop (TT U j)))
          ((representedGlobalSectionsEvaluation (⊤ : (TT U j).Opens).toScheme).symm
            ((TT U j).restrictFunctorΓ.inv.app (op ⊤) (etaleGlobalEval U j ρ)))) • (projectiveBundleTestEtalePullbackIso hY L (gAt U j)).inv.val.app (op (chartTop (TT U j))) ((C.inv.app (restrictL Y L)).val.app (op (chartTop (TT U j))) (show (((SheafOfModules.pushforward.{u + 1}
            (F := etalePostcompFunctor (gAt U j) (initialPoint_etale U j i))
            (etalePostcompRingCatIso hY (schemeStack_isDeligneMumford (TT U j)) (gAt U j)
              (initialPoint_etale U j i)).hom).obj (restrictL Y L))).val.obj (op (chartTop (TT U j))) from (restrictL Y L).val.map (initialChartIso U j i).hom.op s)) :=
    ((projectiveBundleTestEtalePullbackIso hY L (gAt U j)).inv.val.app (op (chartTop (TT U j)))).hom.map_smul _ _
  rw [hmid, e2, e1]

set_option backward.isDefEq.respectTransparency false in
set_option cleanup.letToHave false in
/-- Multiplication by the sheafified structure section `ρ` on `U` corresponds under
`initialSectionsEquiv` to multiplication by the sheafification of its evaluation at `j`,
transported to the whole open and then to the represented space. -/
theorem initialSectionsEquivOf_smul {Y : StackInGroupoids.{u}} (hY : IsDeligneMumford Y)
    (L : SheafOfModules.{u+1} (structureSheaf Y.toSchPseudofunctor))
    (U : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor) (j : U.V.obj.Elements)
    (i : IsInitial j)
    (C : letI := (etalePostcomp_isContinuous hY (schemeStack_isDeligneMumford (etaleElemToCoGroth U j).base)
        (projectiveBundlePoint (etaleElemToCoGroth U j)) (initialPoint_etale U j i))
      Sheaf.modulePullback (structureSheafCommRing Y.toSchPseudofunctor)
        (structureSheafCommRing (schemeStack (etaleElemToCoGroth U j).base).toSchPseudofunctor)
        (inducedEtaleRingedToposMorphism (projectiveBundlePoint (etaleElemToCoGroth U j)) hY
          (schemeStack_isDeligneMumford (etaleElemToCoGroth U j).base)) ≅
        SheafOfModules.pushforward.{u + 1}
          (F := etalePostcompFunctor (projectiveBundlePoint (etaleElemToCoGroth U j))
            (initialPoint_etale U j i))
          (etalePostcompRingCatIso hY (schemeStack_isDeligneMumford (etaleElemToCoGroth U j).base)
            (projectiveBundlePoint (etaleElemToCoGroth U j)) (initialPoint_etale U j i)).hom) :
    let R₀ := structurePresheaf Y.toSchPseudofunctor ⋙ forget₂ CommRingCat RingCat.{u+1}
    let α : R₀ ⟶ (structureSheaf Y.toSchPseudofunctor).obj :=
      toSheafify (etaleTopology Y.toSchPseudofunctor) R₀
    ∀ (ρ : R₀.obj (op U)) (s : L.val.obj (op U)),
      let T := (etaleElemToCoGroth U j).base
      let X := (schemeStack T).toSchPseudofunctor
      let σ : (ringCatSheaf (structureSheafCommRing X)).obj.obj (op (chartTop T)) :=
        (toSheafify (etaleTopology X) (structurePresheaf X)).app (op (chartTop T))
          ((representedGlobalSectionsEvaluation (⊤ : T.Opens).toScheme).symm
            (T.restrictFunctorΓ.inv.app (op ⊤) (etaleGlobalEval U j ρ)))
      initialSectionsEquivOf hY L U j i C ((α.app (op U)).hom ρ • s) =
        σ • initialSectionsEquivOf hY L U j i C s := by
  intro R₀ α ρ s T₀ X₀ σ₀
  rw [initialSectionsEquivOf_apply, initialSectionsEquivOf_apply]
  exact initialSections_smul_core hY L U j i C ρ s

end HodgeAtoms.Stack
