module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.projective_bundle_lifted_comparison_public.projectiveBundleLiftedComparison
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_etalePresheaf
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.etaleSiteHomToCoGroth
public import HodgeAtoms.Nodes.«def».stack_layer.represented_global_sections_evaluation
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.etale_test_pullback_initial_sections_equiv
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.etale_test_pullback_initial_sections_bridge
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.smooth_virtual_class.behrend_fantechi_open_restriction_datum.etale_postcomp_pullback_iso
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.etale_test_pullback_initial_sections_chart
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.chart_section_pullback.laws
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
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

open CategoryTheory.Limits

set_option backward.isDefEq.respectTransparency false in
/-- Evaluating at a section pair after composing with the direct image of a module map is that
map applied to the evaluation. -/
private theorem etaleEval_comp_directImage_map {X X' : StackInGroupoids.{u}}
    (φ : StackInGroupoids.Hom X' X) (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    {M : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))}
    {P Q : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X'.toSchPseudofunctor))}
    (c : P ⟶ Q)
    (uM : M ⟶ (Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism φ hX hX')).obj P)
    (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (W : AlgebraicSpaceEtaleObject X'.toSchPseudofunctor)
    (s : (sectionPairPresheaf φ V hX hX').obj (op W))
    (x : ↥(M.val.obj (op V))) :
    etaleEval φ hX hX'
        (uM ≫ (Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism φ hX hX')).map c) V W s x =
      c.val.app (op W) (etaleEval φ hX hX' uM V W s x) := by
  rw [etaleEval_apply, etaleEval_apply]
  erw [Stacks.Root.SheafOfModules.comp_val_app_apply, Sheaf.moduleDirectImage_map_app]
  exact etaleDirectImage_map_app_hom φ hX hX' _ V _ W s

set_option backward.isDefEq.respectTransparency false in
/-- A section of the étale direct image, read as a map out of section pairs and evaluated at a
pair, is `etaleEval`. -/
private theorem directImage_section_eval_eq_etaleEval {X Y : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y) (g : StackInGroupoids.Hom Y X)
    {M : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))}
    {N : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor))}
    (uM : M ⟶ (Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism g hX hY)).obj N)
    (V : (AlgebraicSpaceEtaleObject X.toSchPseudofunctor)ᵒᵖ) (m : M.val.obj V)
    (W : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
    (p : ((sectionPairFunctor g hX hY).obj V.unop).obj.obj (op W)) :
    (uM.val.app V m).hom.app (op W) p = etaleEval g hX hY uM V.unop W p m := by
  rw [etaleEval_apply]

set_option backward.isDefEq.respectTransparency false in
/-- There is a comparison from étale module pullback along a representable étale map `g` to
pushforward along postcomposition with `g` that sends the section pullback of `s` along a
section pair to the restriction of `s` along the arrow of the pair. -/
theorem etalePostcompPullbackIso_exists_evalForm {X Y : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y) (g : StackInGroupoids.Hom Y X)
    (hg : IsRepresentableWith (HoldsViaSome @Etale) g)
    (hc : (etalePostcompFunctor g hg).IsContinuous (etaleTopology Y.toSchPseudofunctor)
      (etaleTopology X.toSchPseudofunctor)) :
    ∃ C : Sheaf.modulePullback (structureSheafCommRing X.toSchPseudofunctor)
      (structureSheafCommRing Y.toSchPseudofunctor)
      (inducedEtaleRingedToposMorphism g hX hY) ≅
      SheafOfModules.pushforward.{u + 1} (F := etalePostcompFunctor g hg)
        (etalePostcompRingCatIso hX hY g hg).hom,
      ∀ (M : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))
        (V' : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
        (W' : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
        (p : (sectionPairPresheaf g V' hX hY).obj (op W'))
        (s : M.val.obj (op V')),
        (C.hom.app M).val.app (op W') (etaleSectionPullback g hX hY M V' W' p s) =
        M.val.map (etalePostcompSectionPairToHom hX hY g hg p).op s := by
  obtain ⟨C, hP⟩ := etaleModulePullback_iso_pushforward_eval hX hY g hg
  refine ⟨C, fun M V' W' p s => ?_⟩
  have h2 := hP M (op V') s W' p
  rw [Adjunction.homEquiv_apply] at h2
  rw [directImage_section_eval_eq_etaleEval] at h2
  rw [etaleEval_comp_directImage_map] at h2
  rw [← etaleSectionPullback_eq_eval] at h2
  exact h2

set_option backward.isDefEq.respectTransparency false in
/-- Evaluating the adjoint of `φ` at a section pair is `φ` applied to the section pullback. -/
private theorem etaleEval_homEquiv {X Y : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y) (g : StackInGroupoids.Hom Y X)
    {A : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))}
    {B : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor))}
    (φ : (Sheaf.modulePullback.{u + 1} (structureSheafCommRing X.toSchPseudofunctor)
      (structureSheafCommRing Y.toSchPseudofunctor)
      (inducedEtaleRingedToposMorphism g hX hY)).obj A ⟶ B)
    (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (W : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
    (p : (sectionPairPresheaf g V hX hY).obj (op W)) (m : A.val.obj (op V)) :
    etaleEval g hX hY ((Sheaf.modulePullbackDirectImageAdjunction.{u + 1}
        (structureSheafCommRing X.toSchPseudofunctor)
        (structureSheafCommRing Y.toSchPseudofunctor)
        (inducedEtaleRingedToposMorphism g hX hY)).homEquiv A B φ) V W p m =
      φ.val.app (op W) (etaleSectionPullback g hX hY A V W p m) := by
  rw [Adjunction.homEquiv_apply, etaleEval_comp_directImage_map,
    ← etaleSectionPullback_eq_eval]

set_option backward.isDefEq.respectTransparency false in
/-- The adjoint of a map `φ` out of the étale module pullback, evaluated at a section and read
as a map of sheaves from the section-pair sheaf, sends a section pair to `φ` applied to the
section pullback along that pair. -/
theorem etaleHomEquiv_section_hom_app {X Y : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y) (g : StackInGroupoids.Hom Y X)
    {A : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))}
    {B : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor))}
    (φ : (Sheaf.modulePullback.{u + 1} (structureSheafCommRing X.toSchPseudofunctor)
      (structureSheafCommRing Y.toSchPseudofunctor)
      (inducedEtaleRingedToposMorphism g hX hY)).obj A ⟶ B)
    (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (W : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor) (m : A.val.obj (op V))
    (p : ((sectionPairFunctor g hX hY).obj V).obj.obj (op W)) :
    let w : (sectionPairFunctor g hX hY).obj V ⟶
        (SheafOfModules.toSheaf (ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor)) ⋙
          sheafCompose (etaleTopology Y.toSchPseudofunctor) (forget AddCommGrpCat.{u+1})).obj B :=
      ((Sheaf.modulePullbackDirectImageAdjunction (structureSheafCommRing X.toSchPseudofunctor)
        (structureSheafCommRing Y.toSchPseudofunctor)
        (inducedEtaleRingedToposMorphism g hX hY)).homEquiv A B φ).val.app (op V) m
    w.hom.app (op W) p = φ.val.app (op W) (etaleSectionPullback g hX hY A V W p m) := by
  intro w
  exact (etaleEval_apply g hX hY _ V W p m).symm.trans (etaleEval_homEquiv hX hY g φ V W p m)

set_option backward.isDefEq.respectTransparency false in
/-- The ordinary étale base change, written as the test-pullback identification, the two-cell
and composition comparisons and the inverse test-pullback identification, sends a section
pullback along an adjusted composite pair to the iterated section pullback. -/
private theorem baseChange_section_generic {X Y Z : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y) (hZ : IsDeligneMumford Z)
    (f : StackInGroupoids.Hom Y X) (g : StackInGroupoids.Hom Z Y)
    {φ₁ : Z.toSchPseudofunctor ⟶ X.toSchPseudofunctor} (γ : φ₁ ≅ g.vcomp f)
    (M : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))
    (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (U : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
    (W : AlgebraicSpaceEtaleObject Z.toSchPseudofunctor)
    (s : (sectionPairPresheaf f V hX hY).obj (op U))
    (t : (sectionPairPresheaf g U hY hZ).obj (op W)) (x : M.val.obj (op V))
    {N : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor))}
    {N' : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing Z.toSchPseudofunctor))}
    (I : N ≅ (Sheaf.modulePullback.{u + 1} _ _ (inducedEtaleRingedToposMorphism f hX hY)).obj M)
    (I' : N' ≅ (Sheaf.modulePullback.{u + 1} _ _ (inducedEtaleRingedToposMorphism φ₁ hX hZ)).obj M)
    (eU : N.val.obj (op U)) (eW : N'.val.obj (op W))
    (hU : etaleSectionPullback f hX hY M V U s x = I.hom.val.app (op U) eU)
    (hW : etaleSectionPullback φ₁ hX hZ M V W
      ⟨(etaleCompositeSectionPair f g hX hY hZ V U W s t).1,
        (etaleCompositeSectionPair f g hX hY hZ V U W s t).2 ≪≫
          Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) W.v γ.symm⟩ x =
      I'.hom.val.app (op W) eW) :
    (I' ≪≫ (Sheaf.modulePullbackTwoIso.{u + 1}
        ((etaleRingedToposTwoCellIso hX hZ γ).trans
          (etaleRingedToposCompositionIso f g hX hY hZ)) ≪≫
      Sheaf.modulePullbackCompIso.{u + 1} (inducedEtaleRingedToposMorphism f hX hY)
        (inducedEtaleRingedToposMorphism g hY hZ)).app M ≪≫
      (Sheaf.modulePullback _ _ (inducedEtaleRingedToposMorphism g hY hZ)).mapIso
        I.symm).hom.val.app (op W) eW =
      etaleSectionPullback g hY hZ N U W t eU := by
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, NatIso.trans_app, Iso.app_hom,
    Stacks.Root.SheafOfModules.comp_val_app_apply]
  rw [← hW]
  have key := Sheaf.modulePullbackTwoIso_trans_app (etaleRingedToposTwoCellIso hX hZ γ)
    (etaleRingedToposCompositionIso f g hX hY hZ) M
  rw [key, Stacks.Root.SheafOfModules.comp_val_app_apply]
  have h2 := etaleSectionPullback_twoIso hX hZ γ M V W
    (etaleCompositeSectionPair f g hX hY hZ V U W s t) x
  rw [h2]
  have h3 := etaleSectionPullback_comp f g hX hY hZ M V U W s t x
  dsimp only at h3
  rw [h3, hU]
  refine (etaleSectionPullback_naturality g hY hZ I.inv U W t _).symm.trans ?_
  rw [sheafOfModules_iso_hom_inv_apply I]


set_option quotPrecheck false in
local notation "chartTop " T:max => (zariskiRestrictionSiteFunctor (schemeStack T).toSchPseudofunctor T
  (((schemeEtaleComparisonFunctor T).obj (Scheme.Etale.mk (𝟙 T))).object).v
  (((schemeEtaleComparisonFunctor T).obj (Scheme.Etale.mk (𝟙 T))).object).isEtale).obj ⊤

set_option quotPrecheck false in
local notation "restrictL " Y:max L:max =>
  ((SheafOfModules.restrictScalars (structureSheafComparison Y).hom).obj L :
    SheafOfModules (ringCatSheaf (structureSheafCommRing (Y).toSchPseudofunctor)))

set_option backward.isDefEq.respectTransparency false in
/-- Restriction maps of a module with transported scalars compose like those of the module. -/
private theorem restrictL_map_comp_apply {Y : StackInGroupoids.{u}}
    (L : SheafOfModules.{u+1} (structureSheaf Y.toSchPseudofunctor))
    {A B C : (AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)ᵒᵖ} (i : A ⟶ B) (j : B ⟶ C)
    (s : L.val.obj A) :
    (restrictL Y L).val.map (i ≫ j) s = (restrictL Y L).val.map j (L.val.map i s) :=
  PresheafOfModules.map_comp_apply _ i j s

set_option backward.isDefEq.respectTransparency false in
set_option cleanup.letToHave false in
/-- The ordinary étale base change along the induced test arrow sends the chart section over `W`
of the restriction of `s` to the section pullback of the chart section of `s` over `U`. -/
theorem initialSectionsEquivOf_restrict_psi {Y : StackInGroupoids.{u}} (hY : IsDeligneMumford Y)
    (L : SheafOfModules.{u+1} (structureSheaf Y.toSchPseudofunctor))
    {W U : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor} (f : W ⟶ U)
    (k : W.V.obj.Elements) (l : IsInitial k) (j : U.V.obj.Elements) (i : IsInitial j)
    (CU : letI := (etalePostcomp_isContinuous hY (schemeStack_isDeligneMumford (etaleElemToCoGroth U j).base)
        (projectiveBundlePoint (etaleElemToCoGroth U j)) (initialPoint_etale U j i))
      Sheaf.modulePullback (structureSheafCommRing Y.toSchPseudofunctor)
        (structureSheafCommRing (schemeStack (etaleElemToCoGroth U j).base).toSchPseudofunctor)
        (inducedEtaleRingedToposMorphism (projectiveBundlePoint (etaleElemToCoGroth U j)) hY
          (schemeStack_isDeligneMumford (etaleElemToCoGroth U j).base)) ≅
        SheafOfModules.pushforward.{u + 1}
          (F := etalePostcompFunctor (projectiveBundlePoint (etaleElemToCoGroth U j))
            (initialPoint_etale U j i))
          (etalePostcompRingCatIso hY (schemeStack_isDeligneMumford (etaleElemToCoGroth U j).base)
            (projectiveBundlePoint (etaleElemToCoGroth U j)) (initialPoint_etale U j i)).hom)
    (CW : letI := (etalePostcomp_isContinuous hY (schemeStack_isDeligneMumford (etaleElemToCoGroth W k).base)
        (projectiveBundlePoint (etaleElemToCoGroth W k)) (initialPoint_etale W k l))
      Sheaf.modulePullback (structureSheafCommRing Y.toSchPseudofunctor)
        (structureSheafCommRing (schemeStack (etaleElemToCoGroth W k).base).toSchPseudofunctor)
        (inducedEtaleRingedToposMorphism (projectiveBundlePoint (etaleElemToCoGroth W k)) hY
          (schemeStack_isDeligneMumford (etaleElemToCoGroth W k).base)) ≅
        SheafOfModules.pushforward.{u + 1}
          (F := etalePostcompFunctor (projectiveBundlePoint (etaleElemToCoGroth W k))
            (initialPoint_etale W k l))
          (etalePostcompRingCatIso hY (schemeStack_isDeligneMumford (etaleElemToCoGroth W k).base)
            (projectiveBundlePoint (etaleElemToCoGroth W k)) (initialPoint_etale W k l)).hom)
    (hCU : ∀ (M : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor)))
      (V' : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
      (W' : AlgebraicSpaceEtaleObject (schemeStack (etaleElemToCoGroth U j).base).toSchPseudofunctor)
      (p : (sectionPairPresheaf (projectiveBundlePoint (etaleElemToCoGroth U j)) V' hY
        (schemeStack_isDeligneMumford (etaleElemToCoGroth U j).base)).obj (op W'))
      (s : M.val.obj (op V')),
      (CU.hom.app M).val.app (op W') (etaleSectionPullback (projectiveBundlePoint (etaleElemToCoGroth U j))
        hY (schemeStack_isDeligneMumford (etaleElemToCoGroth U j).base) M V' W' p s) =
      M.val.map (etalePostcompSectionPairToHom hY
        (schemeStack_isDeligneMumford (etaleElemToCoGroth U j).base)
        (projectiveBundlePoint (etaleElemToCoGroth U j)) (initialPoint_etale U j i) p).op s)
    (hCW : ∀ (M : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor)))
      (V' : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
      (W' : AlgebraicSpaceEtaleObject (schemeStack (etaleElemToCoGroth W k).base).toSchPseudofunctor)
      (p : (sectionPairPresheaf (projectiveBundlePoint (etaleElemToCoGroth W k)) V' hY
        (schemeStack_isDeligneMumford (etaleElemToCoGroth W k).base)).obj (op W'))
      (s : M.val.obj (op V')),
      (CW.hom.app M).val.app (op W') (etaleSectionPullback (projectiveBundlePoint (etaleElemToCoGroth W k))
        hY (schemeStack_isDeligneMumford (etaleElemToCoGroth W k).base) M V' W' p s) =
      M.val.map (etalePostcompSectionPairToHom hY
        (schemeStack_isDeligneMumford (etaleElemToCoGroth W k).base)
        (projectiveBundlePoint (etaleElemToCoGroth W k)) (initialPoint_etale W k l) p).op s)
    (s : L.val.obj (op U)) :
    let a := etaleSiteHomToCoGroth f k ≫
      etaleElemHomToCoGroth U (i.to ((NatTrans.mapElements f.φ.hom).obj k))
    let S := (etaleElemToCoGroth W k).base
    let T := (etaleElemToCoGroth U j).base
    let hS := schemeStack_isDeligneMumford S
    let hT := schemeStack_isDeligneMumford T
    ∀ t : (sectionPairPresheaf (schemeStackMap a.base) (chartTop T) hT hS).obj (op (chartTop S)),
      (projectiveBundleEtaleBaseChange hY L a).hom.val.app (op (chartTop S))
          (initialSectionsEquivOf hY L W k l CW (L.val.map f.op s)) =
        etaleSectionPullback (schemeStackMap a.base) hT hS
          (projectiveBundleTestEtalePullback hY L (projectiveBundlePoint (etaleElemToCoGroth U j)))
          (chartTop T) (chartTop S) t (initialSectionsEquivOf hY L U j i CU s) := by
  dsimp only
  intro t
  have hU := initialSectionsEquivOf_bridge hY L j i CU hCU (chartPairOfHom hY U j i) s s
    (by rw [chartPairOfHom_sectionPairToHom hY U j i])
  have hW := initialSectionsEquivOf_bridge hY L k l CW hCW
    ⟨(etaleCompositeSectionPair (projectiveBundlePoint (etaleElemToCoGroth U j))
        (schemeStackMap (etaleSiteHomToCoGroth f k ≫
      etaleElemHomToCoGroth U (i.to ((NatTrans.mapElements f.φ.hom).obj k))).base) hY
        (schemeStack_isDeligneMumford (etaleElemToCoGroth U j).base)
        (schemeStack_isDeligneMumford (etaleElemToCoGroth W k).base) U
        (chartTop (etaleElemToCoGroth U j).base) (chartTop (etaleElemToCoGroth W k).base)
        (chartPairOfHom hY U j i) t).1,
      (etaleCompositeSectionPair (projectiveBundlePoint (etaleElemToCoGroth U j))
        (schemeStackMap (etaleSiteHomToCoGroth f k ≫
      etaleElemHomToCoGroth U (i.to ((NatTrans.mapElements f.φ.hom).obj k))).base) hY
        (schemeStack_isDeligneMumford (etaleElemToCoGroth U j).base)
        (schemeStack_isDeligneMumford (etaleElemToCoGroth W k).base) U
        (chartTop (etaleElemToCoGroth U j).base) (chartTop (etaleElemToCoGroth W k).base)
        (chartPairOfHom hY U j i) t).2 ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u})
          (chartTop (etaleElemToCoGroth W k).base).v (projectiveBundlePointIso (etaleSiteHomToCoGroth f k ≫
      etaleElemHomToCoGroth U (i.to ((NatTrans.mapElements f.φ.hom).obj k)))).symm⟩
    s (L.val.map f.op s) (by
      rw [initialAdjPair_sectionPairToHom hY f l i t, op_comp]
      exact restrictL_map_comp_apply L f.op (initialChartIso W k l).hom.op s)
  rw [projectiveBundleEtaleBaseChange_def]
  exact baseChange_section_generic hY _ _ _ _ (projectiveBundlePointIso (etaleSiteHomToCoGroth f k ≫
      etaleElemHomToCoGroth U (i.to ((NatTrans.mapElements f.φ.hom).obj k)))) (restrictL Y L) U
    _ _ (chartPairOfHom hY U j i) t s _ _ _ _ hU hW

set_option cleanup.letToHave false in
/-- Restriction along `f : W ⟶ U` corresponds under `initialSectionsEquivOf` to applying the
adjoint of the inverse ordinary étale base change along the induced test arrow and evaluating
at any section pair. The schemes, the maps, the modules, the charts and the sections are free,
each tied to its value by its own equation, so that a caller that abbreviates them only has to
match them one at a time. -/
theorem initialSectionsEquivOf_restrict {Y : StackInGroupoids.{u}} (hY : IsDeligneMumford Y)
    (L : SheafOfModules.{u+1} (structureSheaf Y.toSchPseudofunctor))
    {W U : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor} (f : W ⟶ U)
    (k : W.V.obj.Elements) (l : IsInitial k) (j : U.V.obj.Elements) (i : IsInitial j)
    (CU : letI := (etalePostcomp_isContinuous hY (schemeStack_isDeligneMumford (etaleElemToCoGroth U j).base)
        (projectiveBundlePoint (etaleElemToCoGroth U j)) (initialPoint_etale U j i))
      Sheaf.modulePullback (structureSheafCommRing Y.toSchPseudofunctor)
        (structureSheafCommRing (schemeStack (etaleElemToCoGroth U j).base).toSchPseudofunctor)
        (inducedEtaleRingedToposMorphism (projectiveBundlePoint (etaleElemToCoGroth U j)) hY
          (schemeStack_isDeligneMumford (etaleElemToCoGroth U j).base)) ≅
        SheafOfModules.pushforward.{u + 1}
          (F := etalePostcompFunctor (projectiveBundlePoint (etaleElemToCoGroth U j))
            (initialPoint_etale U j i))
          (etalePostcompRingCatIso hY (schemeStack_isDeligneMumford (etaleElemToCoGroth U j).base)
            (projectiveBundlePoint (etaleElemToCoGroth U j)) (initialPoint_etale U j i)).hom)
    (CW : letI := (etalePostcomp_isContinuous hY (schemeStack_isDeligneMumford (etaleElemToCoGroth W k).base)
        (projectiveBundlePoint (etaleElemToCoGroth W k)) (initialPoint_etale W k l))
      Sheaf.modulePullback (structureSheafCommRing Y.toSchPseudofunctor)
        (structureSheafCommRing (schemeStack (etaleElemToCoGroth W k).base).toSchPseudofunctor)
        (inducedEtaleRingedToposMorphism (projectiveBundlePoint (etaleElemToCoGroth W k)) hY
          (schemeStack_isDeligneMumford (etaleElemToCoGroth W k).base)) ≅
        SheafOfModules.pushforward.{u + 1}
          (F := etalePostcompFunctor (projectiveBundlePoint (etaleElemToCoGroth W k))
            (initialPoint_etale W k l))
          (etalePostcompRingCatIso hY (schemeStack_isDeligneMumford (etaleElemToCoGroth W k).base)
            (projectiveBundlePoint (etaleElemToCoGroth W k)) (initialPoint_etale W k l)).hom)
    (hCU : ∀ (M : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor)))
      (V' : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
      (W' : AlgebraicSpaceEtaleObject (schemeStack (etaleElemToCoGroth U j).base).toSchPseudofunctor)
      (p : (sectionPairPresheaf (projectiveBundlePoint (etaleElemToCoGroth U j)) V' hY
        (schemeStack_isDeligneMumford (etaleElemToCoGroth U j).base)).obj (op W'))
      (s : M.val.obj (op V')),
      (CU.hom.app M).val.app (op W') (etaleSectionPullback (projectiveBundlePoint (etaleElemToCoGroth U j))
        hY (schemeStack_isDeligneMumford (etaleElemToCoGroth U j).base) M V' W' p s) =
      M.val.map (etalePostcompSectionPairToHom hY
        (schemeStack_isDeligneMumford (etaleElemToCoGroth U j).base)
        (projectiveBundlePoint (etaleElemToCoGroth U j)) (initialPoint_etale U j i) p).op s)
    (hCW : ∀ (M : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor)))
      (V' : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
      (W' : AlgebraicSpaceEtaleObject (schemeStack (etaleElemToCoGroth W k).base).toSchPseudofunctor)
      (p : (sectionPairPresheaf (projectiveBundlePoint (etaleElemToCoGroth W k)) V' hY
        (schemeStack_isDeligneMumford (etaleElemToCoGroth W k).base)).obj (op W'))
      (s : M.val.obj (op V')),
      (CW.hom.app M).val.app (op W') (etaleSectionPullback (projectiveBundlePoint (etaleElemToCoGroth W k))
        hY (schemeStack_isDeligneMumford (etaleElemToCoGroth W k).base) M V' W' p s) =
      M.val.map (etalePostcompSectionPairToHom hY
        (schemeStack_isDeligneMumford (etaleElemToCoGroth W k).base)
        (projectiveBundlePoint (etaleElemToCoGroth W k)) (initialPoint_etale W k l) p).op s)
    (s : L.val.obj (op U))
    (T : Scheme.{u}) (eT : T = (etaleElemToCoGroth U j).base)
    (S : Scheme.{u}) (eS : S = (etaleElemToCoGroth W k).base)
    (hT : IsDeligneMumford (schemeStack T)) (hS : IsDeligneMumford (schemeStack S))
    (b : S ⟶ T) (eb : HEq b (etaleSiteHomToCoGroth f k ≫
        etaleElemHomToCoGroth U (i.to ((NatTrans.mapElements f.φ.hom).obj k))).base)
    (P : (AlgebraicSpaceEtaleObject (schemeStack T).toSchPseudofunctor) ⥤
      Sheaf (etaleTopology (schemeStack S).toSchPseudofunctor) (Type (u + 1)))
    (eP : P = sectionPairFunctor (schemeStackMap b) hT hS)
    (g : Sheaf.RingedToposMorphism (structureSheafCommRing (schemeStack T).toSchPseudofunctor)
      (structureSheafCommRing (schemeStack S).toSchPseudofunctor))
    (eg : g = inducedEtaleRingedToposMorphism (schemeStackMap b) hT hS)
    (A : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing (schemeStack T).toSchPseudofunctor)))
    (eA : HEq A (projectiveBundleTestEtalePullback hY L (projectiveBundlePoint (etaleElemToCoGroth U j))))
    (B : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing (schemeStack S).toSchPseudofunctor)))
    (eB : HEq B (projectiveBundleTestEtalePullback hY L (projectiveBundlePoint (etaleElemToCoGroth W k))))
    (V : AlgebraicSpaceEtaleObject (schemeStack T).toSchPseudofunctor) (eV : HEq V (chartTop T))
    (V' : AlgebraicSpaceEtaleObject (schemeStack S).toSchPseudofunctor) (eV' : HEq V' (chartTop S))
    (m : A.val.obj (op V)) (em : HEq m (initialSectionsEquivOf hY L U j i CU s))
    (n : B.val.obj (op V')) (en : HEq n (initialSectionsEquivOf hY L W k l CW (L.val.map f.op s)))
    (φ : (Sheaf.modulePullback.{u + 1} (structureSheafCommRing (schemeStack T).toSchPseudofunctor)
        (structureSheafCommRing (schemeStack S).toSchPseudofunctor) g).obj A ⟶ B)
    (eφ : HEq φ (projectiveBundleEtaleBaseChange hY L (etaleSiteHomToCoGroth f k ≫
        etaleElemHomToCoGroth U (i.to ((NatTrans.mapElements f.φ.hom).obj k)))).inv)
    (d : A ⟶ (Sheaf.moduleDirectImage g).obj B)
    (ed : d = (Sheaf.modulePullbackDirectImageAdjunction
      (structureSheafCommRing (schemeStack T).toSchPseudofunctor)
      (structureSheafCommRing (schemeStack S).toSchPseudofunctor) g).homEquiv A B φ)
    (w : P.obj V ⟶
      (SheafOfModules.toSheaf (ringCatSheaf (structureSheafCommRing (schemeStack S).toSchPseudofunctor)) ⋙
        sheafCompose (etaleTopology (schemeStack S).toSchPseudofunctor) (forget AddCommGrpCat.{u+1})).obj B)
    (ew : HEq w (d.val.app (op V) m))
    (t : (P.obj V).obj.obj (op V')) :
    n = w.hom.app (op V') t := by
  subst eP eg ed
  obtain rfl := eq_of_heq ew
  have key := etaleHomEquiv_section_hom_app hT hS (schemeStackMap b) φ V V' m t
  refine Eq.trans ?_ key.symm
  clear key
  subst eT eS
  obtain rfl := eq_of_heq eb
  obtain rfl := eq_of_heq eA
  obtain rfl := eq_of_heq eB
  obtain rfl := eq_of_heq eV
  obtain rfl := eq_of_heq eV'
  obtain rfl := eq_of_heq em
  obtain rfl := eq_of_heq en
  obtain rfl := eq_of_heq eφ
  have hp := initialSectionsEquivOf_restrict_psi hY L f k l j i CU CW hCU hCW s t
  have hinv := sheafOfModules_iso_hom_inv_apply (projectiveBundleEtaleBaseChange hY L (etaleSiteHomToCoGroth f k ≫
        etaleElemHomToCoGroth U (i.to ((NatTrans.mapElements f.φ.hom).obj k))))
    (op (chartTop (etaleElemToCoGroth W k).base))
    (initialSectionsEquivOf hY L W k l CW (L.val.map f.op s))
  exact hinv.symm.trans (congrArg (fun y => (projectiveBundleEtaleBaseChange hY L (etaleSiteHomToCoGroth f k ≫
        etaleElemHomToCoGroth U (i.to ((NatTrans.mapElements f.φ.hom).obj k)))).inv.val.app
    (op (chartTop (etaleElemToCoGroth W k).base)) y) hp)

end HodgeAtoms.Stack
