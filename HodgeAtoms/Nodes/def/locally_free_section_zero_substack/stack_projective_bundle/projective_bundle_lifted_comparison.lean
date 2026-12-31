module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Pullback

public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.projective_bundle_lifted_comparison_public.projectiveBundleLiftedComparison
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.projective_bundle_lifted_comparison_public.projectiveBundleLiftedComparison.api
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.etale_zariski_qc_equivalence_data
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.zariski_lifted_pullback_isQuasicoherent
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_module_native
import TauCeti.Algebra.Category.ModuleCat.Sheaf.LocallyFree

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open CategoryTheory.Bicategory
open HodgeAtoms.SchemeEtaleZariski
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

variable {Y : StackInGroupoids.{u}} (hY : IsDeligneMumford Y)
  (F : SheafOfModules.{u + 1} (structureSheaf Y.toSchPseudofunctor))



/-- The component at the finite locally free étale test module of the module mate of the
Zariski–étale square is invertible. The claim is made only at this test module, not for
all ordinary modules. -/
theorem projectiveBundleZariskiBaseChange_isIso {r : ℕ} (hF : EtaleModuleHasRank F r)
    {T' T : Scheme.{u}} (g : T' ⟶ T) (x : StackInGroupoids.Hom (schemeStack T) Y)
    (sq : Sheaf.RingedToposMorphism.Iso
      (Sheaf.RingedToposMorphism.comp
        (zariskiLiftedRingedToposMorphism.{u, u + 1} g)
        (etaleZariskiRingedToposMorphism T'))
      (Sheaf.RingedToposMorphism.comp (etaleZariskiRingedToposMorphism T)
        (inducedEtaleRingedToposMorphism (schemeStackMap g)
          (schemeStack_isDeligneMumford T) (schemeStack_isDeligneMumford T')))) :
    IsIso ((projectiveBundleZariskiBaseChange g sq).app
      (projectiveBundleTestEtalePullback hY F x)) := by
  have hfin := projectiveBundleTestEtalePullback_isFiniteLocallyFree hY F hF x
  have hqcE : SheafOfModules.isQuasicoherent
      (TauCeti.SheafOfModules.ringCatSheaf
        (structureSheafCommRing (schemeStack T).toSchPseudofunctor))
      (projectiveBundleTestEtalePullback hY F x) := by
    have hloc : (projectiveBundleTestEtalePullback hY F x).IsLocallyFree := hfin.1
    obtain ⟨q, hq⟩ := hloc.exists_isLocallyFreeData
    haveI := hq
    exact q.quasiCoherentData.isQuasicoherent
  obtain ⟨-, hcounitT, hdiT⟩ := etaleZariskiQcEquivalenceData T
  obtain ⟨hunitT', -, -⟩ := etaleZariskiQcEquivalenceData T'
  have hqcRT := hdiT _ hqcE
  have hqcMid := zariskiLiftedPullback_isQuasicoherent g hqcRT
  have hunit := hunitT' _ hqcMid
  have hcounit := hcounitT _ hqcE
  exact projectiveBundleZariskiBaseChange_app_isIso_of_unit_counit g sq hunit hcounit





end HodgeAtoms.Stack
