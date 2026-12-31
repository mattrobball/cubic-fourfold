module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_ends_public.normalChartEtaleModule
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtale
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comparison
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
public import TauCeti.AlgebraicGeometry.VectorBundle.FixedRank
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtale_hasRank
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_module_native
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_module_native.projective_bundle_test_etale_pullback.api
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.etale_zariski_qc_counit_is_iso

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.SchemeEtaleZariski

namespace HodgeAtoms.Stack

universe u

/-- Pulling a module represented by a rank-r Cartesian bundle back to any scheme
gives the étale realization of a rank-r vector bundle there. -/
theorem exists_fixedRank_model_of_stack_representation
    {Y : StackInGroupoids.{u}} (hY : IsDeligneMumford Y)
    (E : StackFiniteLocallyFreeModule Y) (r : ℕ)
    (hr : ∀ (y : Y.toSchPseudofunctor.CoGrothendieck) (t : y.base), (E.pullback y).rank t = r)
    {M : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor))}
    (he : Nonempty ((SheafOfModules.restrictScalars (structureSheafComparison Y).hom).obj
      (stackFiniteLocallyFree_toEtale E) ≅ M))
    {T : Scheme.{u}} (x : StackInGroupoids.Hom (schemeStack T) Y) :
    ∃ N : FiniteLocallyFreeSheaf.FixedRank T r,
      Nonempty ((normalChartEtaleModule T).obj N.obj.obj ≅
        (Sheaf.modulePullback _ _ (inducedEtaleRingedToposMorphism x hY
          (schemeStack_isDeligneMumford T))).obj M) := by
  obtain ⟨e⟩ := he
  let F := stackFiniteLocallyFree_toEtale E
  have hF := stackFiniteLocallyFree_toEtale_hasRank hY E r hr
  obtain ⟨D⟩ := projectiveBundleTestModule_native_exists hY F r hF x
  let G := projectiveBundleTestEtalePullback hY F x
  haveI : G.IsFinitePresentation :=
    (projectiveBundleTestEtalePullback_isFiniteLocallyFree hY F hF x).2
  haveI := etaleZariskiQcCounitIsIso T G (inferInstance : G.IsQuasicoherent)
  let L := Sheaf.modulePullback.{u + 1} _ _ (etaleZariskiRingedToposMorphism T)
  let P := Sheaf.modulePullback.{u + 1} _ _
    (inducedEtaleRingedToposMorphism x hY (schemeStack_isDeligneMumford T))
  refine ⟨⟨D.model, D.rank⟩, ⟨?_⟩⟩
  exact L.mapIso D.comparison ≪≫
    asIso ((Sheaf.modulePullbackDirectImageAdjunction _ _
      (etaleZariskiRingedToposMorphism T)).counit.app G) ≪≫
    projectiveBundleTestEtalePullbackIso hY F x ≪≫ P.mapIso e

end HodgeAtoms.Stack
