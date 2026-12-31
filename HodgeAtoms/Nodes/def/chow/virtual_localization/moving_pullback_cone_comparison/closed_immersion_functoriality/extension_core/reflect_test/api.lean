module
import HodgeAtoms.Nodes.def.stack_layer.relative_perfect_obstruction_theory_public.smallEtaleHasDerivedCategory
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_d_exact
import all HodgeAtoms.Nodes.def.locally_free_section_zero_substack.stack_tautological_line_subbundle.stackProjectiveBundle_testModuleIsoPullbackCompatible
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.stack_finite_locally_free_to_etale_pullback_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.grr_etale_frames
import HodgeAtoms.Nodes.Concepts.character_weight_euler_factor.whitney.pullback
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ChangeOfRingsExactness
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_d_etale
public import HodgeAtoms.Nodes.«def».stack_finite_locally_free_module
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_trans
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stack_tautological_line_subbundle
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackProjectiveBundle_testModuleIsoPullbackCompatible
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_to_etale_map
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.stackFiniteLocallyFree_pullbackMap
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.LocallyFree
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.source_site_pullbacks
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_module_native.projective_bundle_test_etale_pullback.api
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.etale_finite_locally_free_zariski
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.etale_zariski_qc_equivalence_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_zariski_module_lift_fully_faithful
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_zariski_module_lift_exact
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_perfect_pullback_chart_model
import StacksFrontier.CategoryTheory.Abelian.SerreClass.IsoLocusOfNatTrans
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.DirectImageFullyFaithful
public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck
open scoped MonoidalCategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u


private theorem coneSpecialization_etaleBundle {X : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (M : StackFiniteLocallyFreeModule X) :
    SheafOfModules.isFiniteLocallyFree
      (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))
      ((SheafOfModules.restrictScalars (structureSheafComparison X).hom).obj
        (stackFiniteLocallyFree_toEtale M)) := by
  have : HasPullbacks (AlgebraicSpaceEtaleObject X.toSchPseudofunctor) :=
    etaleSite_hasPullbacks X.toSchPseudofunctor
  obtain ⟨q, hf, hfin⟩ := stackFiniteLocallyFree_toEtale_finiteLocalFrames hX M
  exact restrictScalarsIso_isFiniteLocallyFree (structureSheafComparison X)
    (stackFiniteLocallyFree_toEtale M) ⟨q.isLocallyFree, q.isFinitePresentation⟩

private theorem coneSpecialization_etaleTestMono {S : Scheme.{u}}
    (Y : StackOver S) (hY : IsDeligneMumford Y.X)
    (F' F L : StackFiniteLocallyFreeModule Y.X)
    (iF : F'.carrier ⟶ F.carrier) (qL : F.carrier ⟶ L.carrier)
    (hcomp : stackFiniteLocallyFree_toEtaleMap iF ≫ stackFiniteLocallyFree_toEtaleMap qL = 0)
    (hexact : (ShortComplex.mk (stackFiniteLocallyFree_toEtaleMap iF)
      (stackFiniteLocallyFree_toEtaleMap qL) hcomp).ShortExact)
    (x : Y.X.toSchPseudofunctor.CoGrothendieck) :
    Mono (stackFiniteLocallyFree_pullbackHom iF x).hom := by
  let i_x := (stackFiniteLocallyFree_pullbackHom iF x).hom
  let N_T := HodgeAtoms.SchemeEtaleZariski.nativeZariskiModuleLift x.base
  let adjT := Sheaf.modulePullbackDirectImageAdjunction.{u + 1}
    (HodgeAtoms.SchemeEtaleZariski.zariskiLiftedCommRingSheaf.{u, u + 1} x.base).1
    (structureSheafCommRing (schemeStack x.base).toSchPseudofunctor)
    (HodgeAtoms.SchemeEtaleZariski.etaleZariskiRingedToposMorphism x.base)
  let diT := Sheaf.moduleDirectImage
    (HodgeAtoms.SchemeEtaleZariski.etaleZariskiRingedToposMorphism x.base)
  let pbX := Sheaf.modulePullback (structureSheafCommRing Y.X.toSchPseudofunctor)
    (structureSheafCommRing (schemeStack x.base).toSchPseudofunctor)
    (inducedEtaleRingedToposMorphism (projectiveBundlePoint x) hY
      (schemeStack_isDeligneMumford x.base))
  let toComm := SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison Y.X).hom
  have hi (M : StackFiniteLocallyFreeModule Y.X) :
      IsIso (stackProjectiveBundle_etalePullbackToLiftPullback Y hY M x) :=
    stackProjectiveBundle_etalePullbackToLiftPullback_isIso Y hY M x
      (stackFiniteLocallyFree_etalePullbackComparison_iso _ _ _ _)
  have := hi F'
  have := hi F
  let δF' : diT.obj (pbX.obj (toComm.obj (stackFiniteLocallyFree_toEtale F'))) ≅
      N_T.obj (F'.pullback x).obj :=
    asIso (diT.map (projectiveBundleTestEtalePullbackIso hY (stackFiniteLocallyFree_toEtale F')
        (projectiveBundlePoint x)).inv ≫
      stackProjectiveBundle_etalePullbackToLiftPullback Y hY F' x)
  let δF : diT.obj (pbX.obj (toComm.obj (stackFiniteLocallyFree_toEtale F))) ≅
      N_T.obj (F.pullback x).obj :=
    asIso (diT.map (projectiveBundleTestEtalePullbackIso hY (stackFiniteLocallyFree_toEtale F)
        (projectiveBundlePoint x)).inv ≫
      stackProjectiveBundle_etalePullbackToLiftPullback Y hY F x)
  have hnat_i : diT.map (pbX.map (toComm.map (stackFiniteLocallyFree_toEtaleMap iF))) ≫ δF.hom =
      δF'.hom ≫ N_T.map i_x :=
    stackProjectiveBundle_etalePullbackToLiftPullback_naturality Y hY iF x
  have : N_T.Full := (HodgeAtoms.SchemeEtaleZariski.nativeZariskiModuleLift_full_and_faithful x.base).1
  have : N_T.Faithful := (HodgeAtoms.SchemeEtaleZariski.nativeZariskiModuleLift_full_and_faithful x.base).2
  have := smallEtaleHasDerivedCategory Y.X
  have := smallEtaleHasDerivedCategory (schemeStack x.base)
  have hAdd : pbX.Additive :=
    (Sheaf.modulePullback_preserves_kflat_and_quasi_iso _ _
      (inducedEtaleRingedToposMorphism (projectiveBundlePoint x) hY
        (schemeStack_isDeligneMumford x.base))).choose
  let C := ShortComplex.mk _ _ hcomp
  have hcomm : (C.map toComm).ShortExact :=
    Stacks.SheafOfModules.ChangeOfRings.shortExact_map_restrictScalars
      (structureSheafComparison Y.X).hom hexact
  have hpb : ((C.map toComm).map pbX).ShortExact :=
    modulePullback_shortExact_of_finiteLocallyFree_gen _ _ _ _ hcomm
      (coneSpecialization_etaleBundle hY F') (coneSpecialization_etaleBundle hY F)
      (coneSpecialization_etaleBundle hY L)
  have : Mono (pbX.map (toComm.map (stackFiniteLocallyFree_toEtaleMap iF))) := hpb.mono_f
  have : diT.IsRightAdjoint := adjT.isRightAdjoint
  change Mono i_x
  apply N_T.mono_of_mono_map
  have e : N_T.map i_x = δF'.inv ≫
      diT.map (pbX.map (toComm.map (stackFiniteLocallyFree_toEtaleMap iF))) ≫ δF.hom := by
    rw [hnat_i, Iso.inv_hom_id_assoc]
  rw [e]
  infer_instance

/-- Short exactness on the small étale site descends to the specified
scheme realizations at every test object, without fixing the ranks. -/
theorem coneSpecialization_testExact {S : Scheme.{u}}
    (Y : StackOver S) (hY : IsDeligneMumford Y.X)
    (F' F L : StackFiniteLocallyFreeModule Y.X)
    (iF : F'.carrier ⟶ F.carrier) (qL : F.carrier ⟶ L.carrier)
    (hz : iF ≫ qL = 0)
    (hcomp : stackFiniteLocallyFree_toEtaleMap iF ≫ stackFiniteLocallyFree_toEtaleMap qL = 0)
    (hexact : (ShortComplex.mk (stackFiniteLocallyFree_toEtaleMap iF)
      (stackFiniteLocallyFree_toEtaleMap qL) hcomp).ShortExact)
    (x : Y.X.toSchPseudofunctor.CoGrothendieck) :
    ∃ w : (stackFiniteLocallyFree_pullbackHom iF x).hom ≫
        (stackFiniteLocallyFree_pullbackHom qL x).hom = 0,
      (ShortComplex.mk (stackFiniteLocallyFree_pullbackHom iF x).hom
        (stackFiniteLocallyFree_pullbackHom qL x).hom w).ShortExact := by
  have hcomp_x : (stackFiniteLocallyFree_pullbackHom iF x).hom ≫
      (stackFiniteLocallyFree_pullbackHom qL x).hom = 0 := by
    have he := stackFiniteLocallyFree_pullbackHom_comp iF qL x
    rw [hz, stackFiniteLocallyFree_pullbackHom_zero] at he
    exact congrArg (fun m => m.hom) he.symm
  let i_x := (stackFiniteLocallyFree_pullbackHom iF x).hom
  let q_x := (stackFiniteLocallyFree_pullbackHom qL x).hom
  let N_T := HodgeAtoms.SchemeEtaleZariski.nativeZariskiModuleLift x.base
  let R_ZT := TauCeti.SheafOfModules.ringCatSheaf
    (HodgeAtoms.SchemeEtaleZariski.zariskiLiftedCommRingSheaf.{u, u + 1} x.base).1
  let adjT := Sheaf.modulePullbackDirectImageAdjunction.{u + 1}
    (HodgeAtoms.SchemeEtaleZariski.zariskiLiftedCommRingSheaf.{u, u + 1} x.base).1
    (structureSheafCommRing (schemeStack x.base).toSchPseudofunctor)
    (HodgeAtoms.SchemeEtaleZariski.etaleZariskiRingedToposMorphism x.base)
  let pbT := Sheaf.modulePullback
    (HodgeAtoms.SchemeEtaleZariski.zariskiLiftedCommRingSheaf.{u, u + 1} x.base).1
    (structureSheafCommRing (schemeStack x.base).toSchPseudofunctor)
    (HodgeAtoms.SchemeEtaleZariski.etaleZariskiRingedToposMorphism x.base)
  let diT := Sheaf.moduleDirectImage
    (HodgeAtoms.SchemeEtaleZariski.etaleZariskiRingedToposMorphism x.base)
  let pbX := Sheaf.modulePullback (structureSheafCommRing Y.X.toSchPseudofunctor)
    (structureSheafCommRing (schemeStack x.base).toSchPseudofunctor)
    (inducedEtaleRingedToposMorphism (projectiveBundlePoint x) hY
      (schemeStack_isDeligneMumford x.base))
  let toComm := SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison Y.X).hom
  have : toComm.IsEquivalence :=
    Stacks.SheafOfModules.RestrictScalars.isEquivalence (structureSheafComparison Y.X).hom
  have : toComm.IsLeftAdjoint := inferInstance
  have : pbX.IsLeftAdjoint :=
    (Sheaf.modulePullbackDirectImageAdjunction.{u + 1}
      (structureSheafCommRing Y.X.toSchPseudofunctor)
      (structureSheafCommRing (schemeStack x.base).toSchPseudofunctor)
      (inducedEtaleRingedToposMorphism (projectiveBundlePoint x) hY
        (schemeStack_isDeligneMumford x.base))).isLeftAdjoint
  have : toComm.PreservesZeroMorphisms := Functor.preservesZeroMorphisms_of_preserves_initial_object
  have : pbX.PreservesZeroMorphisms := Functor.preservesZeroMorphisms_of_preserves_initial_object
  have hq_cok_Y : IsColimit (CokernelCofork.ofπ (stackFiniteLocallyFree_toEtaleMap qL) hcomp) :=
    hexact.gIsCokernel
  have hq_cok_comm := cokernel_map_isColimit_of_leftAdjoint toComm hcomp hq_cok_Y
  have hq_cok_T := cokernel_map_isColimit_of_leftAdjoint pbX _ hq_cok_comm

  have hi (M : StackFiniteLocallyFreeModule Y.X) :
      IsIso (stackProjectiveBundle_etalePullbackToLiftPullback Y hY M x) :=
    stackProjectiveBundle_etalePullbackToLiftPullback_isIso Y hY M x
      (stackFiniteLocallyFree_etalePullbackComparison_iso _ _ _ _)
  have := hi F'
  have := hi F
  have := hi L
  let δF' : diT.obj (pbX.obj (toComm.obj (stackFiniteLocallyFree_toEtale F'))) ≅
      N_T.obj (F'.pullback x).obj :=
    asIso (diT.map (projectiveBundleTestEtalePullbackIso hY (stackFiniteLocallyFree_toEtale F')
        (projectiveBundlePoint x)).inv ≫
      stackProjectiveBundle_etalePullbackToLiftPullback Y hY F' x)
  let δF : diT.obj (pbX.obj (toComm.obj (stackFiniteLocallyFree_toEtale F))) ≅
      N_T.obj (F.pullback x).obj :=
    asIso (diT.map (projectiveBundleTestEtalePullbackIso hY (stackFiniteLocallyFree_toEtale F)
        (projectiveBundlePoint x)).inv ≫
      stackProjectiveBundle_etalePullbackToLiftPullback Y hY F x)
  let δL : diT.obj (pbX.obj (toComm.obj (stackFiniteLocallyFree_toEtale L))) ≅
      N_T.obj (L.pullback x).obj :=
    asIso (diT.map (projectiveBundleTestEtalePullbackIso hY (stackFiniteLocallyFree_toEtale L)
        (projectiveBundlePoint x)).inv ≫
      stackProjectiveBundle_etalePullbackToLiftPullback Y hY L x)
  have hnat_i : diT.map (pbX.map (toComm.map (stackFiniteLocallyFree_toEtaleMap iF))) ≫ δF.hom =
      δF'.hom ≫ N_T.map i_x :=
    stackProjectiveBundle_etalePullbackToLiftPullback_naturality Y hY iF x
  have hnat_q : diT.map (pbX.map (toComm.map (stackFiniteLocallyFree_toEtaleMap qL))) ≫ δL.hom =
      δF.hom ≫ N_T.map q_x :=
    stackProjectiveBundle_etalePullbackToLiftPullback_naturality Y hY qL x
  have hQC : ∀ M : StackFiniteLocallyFreeModule Y.X,
      SheafOfModules.isQuasicoherent
        (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing (schemeStack x.base).toSchPseudofunctor))
        (pbX.obj (toComm.obj (stackFiniteLocallyFree_toEtale M))) := by
    intro M
    have hFLF := coneSpecialization_etaleBundle hY M
    have hPB := HodgeAtoms.Stack.etalePullback_isFiniteLocallyFree hY
      (toComm.obj (stackFiniteLocallyFree_toEtale M)) hFLF x.base (projectiveBundlePoint x)
    have : (pbX.obj (toComm.obj (stackFiniteLocallyFree_toEtale M))).IsLocallyFree := hPB.1
    exact SheafOfModules.instIsQuasicoherentOfIsLocallyFree
      (pbX.obj (toComm.obj (stackFiniteLocallyFree_toEtale M)))
  have hCounitF' : IsIso (adjT.counit.app (pbX.obj (toComm.obj (stackFiniteLocallyFree_toEtale F')))) :=
    (HodgeAtoms.SchemeEtaleZariski.etaleZariskiQcEquivalenceData x.base).2.1 _ (hQC F')
  have hCounitF : IsIso (adjT.counit.app (pbX.obj (toComm.obj (stackFiniteLocallyFree_toEtale F)))) :=
    (HodgeAtoms.SchemeEtaleZariski.etaleZariskiQcEquivalenceData x.base).2.1 _ (hQC F)
  have hCounitL : IsIso (adjT.counit.app (pbX.obj (toComm.obj (stackFiniteLocallyFree_toEtale L)))) :=
    (HodgeAtoms.SchemeEtaleZariski.etaleZariskiQcEquivalenceData x.base).2.1 _ (hQC L)
  have hc_i := adj_counit_square adjT (N_T.map i_x)
    (pbX.map (toComm.map (stackFiniteLocallyFree_toEtaleMap iF))) δF' δF hCounitF' hCounitF hnat_i
  have hc_q := adj_counit_square adjT (N_T.map q_x)
    (pbX.map (toComm.map (stackFiniteLocallyFree_toEtaleMap qL))) δF δL hCounitF hCounitL hnat_q
  have : N_T.Full := (HodgeAtoms.SchemeEtaleZariski.nativeZariskiModuleLift_full_and_faithful x.base).1
  have : N_T.Faithful := (HodgeAtoms.SchemeEtaleZariski.nativeZariskiModuleLift_full_and_faithful x.base).2
  let d : cokernel i_x ⟶ (L.pullback x).obj := cokernel.desc i_x q_x hcomp_x
  have hExactN := HodgeAtoms.SchemeEtaleZariski.nativeZariskiModuleLift_exact x.base
  have : N_T.Additive := hExactN.1
  have : PreservesFiniteColimits N_T := hExactN.2.2
  have : pbT.IsLeftAdjoint := adjT.isLeftAdjoint
  have : pbT.PreservesZeroMorphisms := Functor.preservesZeroMorphisms_of_preserves_initial_object
  have hq_cok_TN : IsColimit (CokernelCofork.ofπ (pbT.map (N_T.map q_x))
      (by rw [← Functor.map_comp, ← Functor.map_comp, hcomp_x, Functor.map_zero, Functor.map_zero])) := by
    have hi' : pbX.map (toComm.map (stackFiniteLocallyFree_toEtaleMap iF)) ≫
        (pbT.mapIso δF.symm ≪≫ asIso (adjT.counit.app
          (pbX.obj (toComm.obj (stackFiniteLocallyFree_toEtale F))))).inv =
        (pbT.mapIso δF'.symm ≪≫ asIso (adjT.counit.app
          (pbX.obj (toComm.obj (stackFiniteLocallyFree_toEtale F'))))).inv ≫
          pbT.map (N_T.map i_x) := by
      rw [Iso.comp_inv_eq, Category.assoc, hc_i, Iso.inv_hom_id_assoc]
    have hq' : pbX.map (toComm.map (stackFiniteLocallyFree_toEtaleMap qL)) ≫
        (pbT.mapIso δL.symm ≪≫ asIso (adjT.counit.app
          (pbX.obj (toComm.obj (stackFiniteLocallyFree_toEtale L))))).inv =
        (pbT.mapIso δF.symm ≪≫ asIso (adjT.counit.app
          (pbX.obj (toComm.obj (stackFiniteLocallyFree_toEtale F))))).inv ≫
          pbT.map (N_T.map q_x) := by
      rw [Iso.comp_inv_eq, Category.assoc, hc_q, Iso.inv_hom_id_assoc]
    exact IsCokernel.ofIso (pbX.map (toComm.map (stackFiniteLocallyFree_toEtaleMap iF)))
      hq_cok_T _
      (pbT.mapIso δF'.symm ≪≫ asIso (adjT.counit.app
        (pbX.obj (toComm.obj (stackFiniteLocallyFree_toEtale F'))))).symm
      (pbT.mapIso δF.symm ≪≫ asIso (adjT.counit.app
        (pbX.obj (toComm.obj (stackFiniteLocallyFree_toEtale F))))).symm
      (pbT.mapIso δL.symm ≪≫ asIso (adjT.counit.app
        (pbX.obj (toComm.obj (stackFiniteLocallyFree_toEtale L))))).symm
      hi'.symm hq'.symm
  have hcok_N := cokernel_map_isColimit_of_finiteColimits N_T (cokernel.condition i_x)
    (cokernelIsCokernel i_x)
  have hcok_TN := cokernel_map_isColimit_of_leftAdjoint pbT _ hcok_N
  have hfac : pbT.map (N_T.map (cokernel.π i_x)) ≫ pbT.map (N_T.map d) =
      pbT.map (N_T.map q_x) := by
    rw [← Functor.map_comp, ← Functor.map_comp, cokernel.π_desc]
  have hIso_pb : IsIso (pbT.map (N_T.map d)) :=
    Stacks.CategoryTheory.isIso_of_isColimit_cokernelCoforks hcok_TN hq_cok_TN (𝟙 _) (𝟙 _)
      (by simp only [Category.comp_id, Category.id_comp, i_x]) (pbT.map (N_T.map d))
      (by simpa using hfac)
  have hCok_qc : SheafOfModules.isQuasicoherent R_ZT (N_T.obj (cokernel i_x)) :=
    nativeZariskiModuleLift_cokernel_isQuasicoherent (M' := F'.pullback x) (M := F.pullback x) i_x
  have hUnitCok : IsIso (adjT.unit.app (N_T.obj (cokernel i_x))) :=
    (HodgeAtoms.SchemeEtaleZariski.etaleZariskiQcEquivalenceData x.base).1 _ hCok_qc
  have hL_qc : SheafOfModules.isQuasicoherent R_ZT (N_T.obj (L.pullback x).obj) :=
    (SheafOfModules.isQuasicoherent R_ZT).prop_of_iso δL
      ((HodgeAtoms.SchemeEtaleZariski.etaleZariskiQcEquivalenceData x.base).2.2 _ (hQC L))
  have hUnitL : IsIso (adjT.unit.app (N_T.obj (L.pullback x).obj)) :=
    (HodgeAtoms.SchemeEtaleZariski.etaleZariskiQcEquivalenceData x.base).1 _ hL_qc
  have : IsIso (N_T.map d) :=
    isIso_of_adj_left_iso adjT (N_T.map d) hUnitCok hUnitL hIso_pb
  have : IsIso d := isIso_of_fully_faithful N_T d
  have hco : IsColimit (CokernelCofork.ofπ q_x hcomp_x) := IsColimit.ofIsoColimit (colimit.isColimit (parallelPair i_x 0))
    (Cofork.ext (asIso d) (cokernel.π_desc i_x q_x hcomp_x))


  have hmono := coneSpecialization_etaleTestMono Y hY F' F L iF qL hcomp hexact x
  have H := (ShortComplex.mk i_x q_x hcomp_x).exact_and_epi_g_iff_g_is_cokernel.mpr ⟨hco⟩
  exact ⟨hcomp_x, { exact := H.1, mono_f := hmono, epi_g := H.2 }⟩
end HodgeAtoms.Stack
