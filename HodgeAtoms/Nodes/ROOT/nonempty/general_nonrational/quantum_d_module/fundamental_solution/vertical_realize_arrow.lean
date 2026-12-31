module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.vertical_differential_model.api
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.etale_zariski_qc_counit_is_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_zariski_module_lift_fully_faithful

public noncomputable section

open CategoryTheory AlgebraicGeometry
open HodgeAtoms.SchemeEtaleZariski
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack
universe u
variable {U : Scheme.{u}} (N : U.Modules)
  (B : SheafOfModules.{u+1} (ringCatSheaf (structureSheafCommRing (schemeStack U).toSchPseudofunctor)))
  (l : (nativeZariskiModuleLift U).obj N ≅ (Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism U)).obj B)
local notation "adj" => Sheaf.modulePullbackDirectImageAdjunction _ _ (etaleZariskiRingedToposMorphism U)

/-- A prescribed identification with the direct image of a quasi-coherent étale module
lifts to a realization whose adjoint is the given identification. -/
theorem nativeRealization_of_directImageIso
    (hB : SheafOfModules.isQuasicoherent _ B) :
    ∃ θ : (normalChartEtaleModule U).obj N ≅ B,
      (adj).homEquiv ((nativeZariskiModuleLift U).obj N) B θ.hom = l.hom := by
  have := etaleZariskiQcCounitIsIso U B hB
  let θ := (Sheaf.modulePullback.{u+1} _ _ (etaleZariskiRingedToposMorphism U)).mapIso l ≪≫
    asIso ((adj).counit.app B)
  refine ⟨θ, ?_⟩
  exact ((adj).homEquiv _ _).apply_symm_apply l.hom

/-- Every map from a realized scheme module to the identified étale target
comes from a scheme map. Its adjoint is the lifted map followed by the identification. -/
theorem realizedArrow_of_adjoint_iso
    (θ : (normalChartEtaleModule U).obj N ≅ B)
    (hθ : (adj).homEquiv ((nativeZariskiModuleLift U).obj N) B θ.hom = l.hom)
    (M : U.Modules) (b : (normalChartEtaleModule U).obj M ⟶ B) :
    ∃ d : M ⟶ N, b = (normalChartEtaleModule U).map d ≫ θ.hom ∧
      (adj).homEquiv ((nativeZariskiModuleLift U).obj M) B b =
        (nativeZariskiModuleLift U).map d ≫ l.hom := by
  have hfull := (nativeZariskiModuleLift_full_and_faithful U).1
  obtain ⟨d, hd⟩ := hfull.map_surjective
    (((adj).homEquiv ((nativeZariskiModuleLift U).obj M) B b) ≫ l.inv)
  have he : (adj).homEquiv ((nativeZariskiModuleLift U).obj M) B b =
      (nativeZariskiModuleLift U).map d ≫ l.hom := by
    rw [hd, Category.assoc, l.inv_hom_id, Category.comp_id]
  refine ⟨d, ?_, he⟩
  apply ((adj).homEquiv ((nativeZariskiModuleLift U).obj M) B).injective
  refine he.trans ?_
  rw [← hθ]
  exact ((adj).homEquiv_naturality_left ((nativeZariskiModuleLift U).map d) θ.hom).symm

end HodgeAtoms.Stack
