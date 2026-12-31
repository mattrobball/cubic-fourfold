module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_d_pullback
public import HodgeAtoms.Nodes.def.locally_free_section_zero_substack.stack_finite_locally_free_to_etale_map
public import HodgeAtoms.Nodes.def.stack_layer.stack_over
public import HodgeAtoms.Nodes.def.stack_layer.deligne_mumford_stack
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_d_exact
import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.epi_reflection
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.DirectImageFullyFaithful
import HodgeAtoms.Nodes.def.locally_free_section_zero_substack.stack_projective_bundle.etale_zariski_qc_equivalence_data
import HodgeAtoms.Nodes.def.locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_module_native.projective_bundle_test_etale_pullback.api
import HodgeAtoms.Nodes.def.locally_free_section_zero_substack.etale_finite_locally_free_zariski
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_zariski_module_lift_fully_faithful

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.SchemeEtaleZariski

namespace HodgeAtoms.Stack

universe u

/-- An étale epimorphism of bundles of constant ranks induces an epimorphism
on every scheme test. Compare the lifted cokernel with its étale pullback. -/
theorem stackFiniteLocallyFree_pullbackHom_epi_of_etale {S : Scheme.{u}}
    (Y : StackOver S) (hY : IsDeligneMumford Y.X)
    {F L : StackFiniteLocallyFreeModule Y.X} {r s : ℕ}
    (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (F.pullback x).rank t = r)
    (hL : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (L.pullback x).rank t = s)
    (qL : F.carrier ⟶ L.carrier) [Epi (stackFiniteLocallyFree_toEtaleMap qL)]
    (x : Y.X.toSchPseudofunctor.CoGrothendieck) :
    Epi (stackFiniteLocallyFree_pullbackHom qL x).hom := by
  let q_x := (stackFiniteLocallyFree_pullbackHom qL x).hom
  let N_T := nativeZariskiModuleLift x.base
  let adjT := Sheaf.modulePullbackDirectImageAdjunction.{u + 1}
    (zariskiLiftedCommRingSheaf.{u, u + 1} x.base).1
    (structureSheafCommRing (schemeStack x.base).toSchPseudofunctor)
    (etaleZariskiRingedToposMorphism x.base)
  let diT := Sheaf.moduleDirectImage
    (etaleZariskiRingedToposMorphism x.base)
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
  have := stackProjectiveBundle_etalePullbackToLiftPullback_isIso_of_rank Y hY F hF x
  have := stackProjectiveBundle_etalePullbackToLiftPullback_isIso_of_rank Y hY L hL x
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
  have hnat_q : diT.map (pbX.map (toComm.map (stackFiniteLocallyFree_toEtaleMap qL))) ≫ δL.hom =
      δF.hom ≫ N_T.map q_x :=
    stackProjectiveBundle_etalePullbackToLiftPullback_naturality Y hY qL x
  have hQC : ∀ (M : StackFiniteLocallyFreeModule Y.X) {r : ℕ},
      (∀ (z : Y.X.toSchPseudofunctor.CoGrothendieck) (t : z.base), (M.pullback z).rank t = r) →
      SheafOfModules.isQuasicoherent
        (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing (schemeStack x.base).toSchPseudofunctor))
        (pbX.obj (toComm.obj (stackFiniteLocallyFree_toEtale M))) := by
    intro M r hM
    have hFLF := etaleModuleHasRank_comm_isFiniteLocallyFree hY M r hM
    have hPB := HodgeAtoms.Stack.etalePullback_isFiniteLocallyFree hY
      (toComm.obj (stackFiniteLocallyFree_toEtale M)) hFLF x.base (projectiveBundlePoint x)
    have : (pbX.obj (toComm.obj (stackFiniteLocallyFree_toEtale M))).IsLocallyFree := hPB.1
    exact SheafOfModules.instIsQuasicoherentOfIsLocallyFree
      (pbX.obj (toComm.obj (stackFiniteLocallyFree_toEtale M)))
  have hCounitF : IsIso (adjT.counit.app (pbX.obj (toComm.obj (stackFiniteLocallyFree_toEtale F)))) :=
    (etaleZariskiQcEquivalenceData x.base).2.1 _ (hQC F hF)
  have hCounitL : IsIso (adjT.counit.app (pbX.obj (toComm.obj (stackFiniteLocallyFree_toEtale L)))) :=
    (etaleZariskiQcEquivalenceData x.base).2.1 _ (hQC L hL)

  have : N_T.Faithful := (nativeZariskiModuleLift_full_and_faithful x.base).2
  have hc := nativeZariskiModuleLift_cokernel_isQuasicoherent
    (M' := F.pullback x) (M := L.pullback x) q_x
  have : IsIso (adjT.unit.app (N_T.obj (cokernel q_x))) :=
    (etaleZariskiQcEquivalenceData x.base).1 _ hc
  have : toComm.PreservesEpimorphisms := Functor.preservesEpimorphisms_of_isLeftAdjoint toComm
  have : pbX.PreservesEpimorphisms := Functor.preservesEpimorphisms_of_isLeftAdjoint pbX
  have : Epi (toComm.map (stackFiniteLocallyFree_toEtaleMap qL)) :=
    Functor.map_epi toComm (stackFiniteLocallyFree_toEtaleMap qL)
  have : Epi (pbX.map (toComm.map (stackFiniteLocallyFree_toEtaleMap qL))) :=
    Functor.map_epi pbX (toComm.map (stackFiniteLocallyFree_toEtaleMap qL))
  exact epi_of_counit_square_cokernel N_T adjT q_x
    (pbX.map (toComm.map (stackFiniteLocallyFree_toEtaleMap qL))) δF.hom δL
    hnat_q inferInstance hCounitL inferInstance

end HodgeAtoms.Stack
