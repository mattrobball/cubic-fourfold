module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_ends_public.normalChartEtaleModule
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.LocallyFree
public import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.etale_finite_locally_free_zariski
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.etale_zariski_qc_counit_is_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf AlgebraicGeometry HodgeAtoms.SchemeEtaleZariski
open TauCeti.SheafOfModules (ringCatSheaf)
open TauCeti.AlgebraicGeometry

universe u

/-- A finite locally free module on the small étale site of a scheme comes from a finite locally
free module on the scheme. -/
@[blueprint "etale_finite_locally_free_has_zariski_model"]
theorem exists_normalChartEtaleModule_iso_of_isFiniteLocallyFree (T : Scheme.{u})
    (F : SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing (schemeStack T).toSchPseudofunctor)))
    (hF : SheafOfModules.isFiniteLocallyFree
      (ringCatSheaf (structureSheafCommRing (schemeStack T).toSchPseudofunctor)) F) :
    ∃ M : T.Modules, SheafOfModules.isFiniteLocallyFree T.ringCatSheaf M ∧
      Nonempty ((normalChartEtaleModule T).obj M ≅ F) := by
  obtain ⟨M, hM, ⟨e⟩⟩ := etaleFiniteLocallyFree_zariskiDirectImageIso T F hF
  have : F.IsFinitePresentation := hF.2
  have hqc : SheafOfModules.isQuasicoherent
      (ringCatSheaf (structureSheafCommRing (schemeStack T).toSchPseudofunctor)) F :=
    (inferInstance : F.IsQuasicoherent)
  have := etaleZariskiQcCounitIsIso T F hqc
  exact ⟨M, hM, ⟨(Sheaf.modulePullback.{u + 1} _ _ (etaleZariskiRingedToposMorphism T)).mapIso e ≪≫
    asIso ((modulePullbackDirectImageAdjunction _ _
      (etaleZariskiRingedToposMorphism T)).counit.app F)⟩⟩

end HodgeAtoms.Stack
