module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.etale_zariski_ringed_topos_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.etale_zariski_qc_unit_is_iso
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.etale_zariski_qc_counit_is_iso
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.etale_zariski_qc_direct_image_preserves_qc

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Sheaf
open HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.SchemeEtaleZariski

universe u

/-- Ordinary quasi-coherent modules correspond under the étale–Zariski change of topology:
at a quasi-coherent module the unit and counit of the module pullback–direct image
adjunction for `etaleZariskiRingedToposMorphism` are invertible, and direct image along it
preserves quasi-coherence. -/
@[blueprint "etale_zariski_qc_equivalence_data"]
theorem etaleZariskiQcEquivalenceData (P : Scheme.{u}) :
    (∀ M : SheafOfModules.{u + 1} (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} P).1),
      SheafOfModules.isQuasicoherent (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} P).1) M →
        IsIso ((Sheaf.modulePullbackDirectImageAdjunction _ _
          (etaleZariskiRingedToposMorphism P)).unit.app M)) ∧
    (∀ E : SheafOfModules.{u + 1}
        (ringCatSheaf (structureSheafCommRing (schemeStack P).toSchPseudofunctor)),
      SheafOfModules.isQuasicoherent
        (ringCatSheaf (structureSheafCommRing (schemeStack P).toSchPseudofunctor)) E →
        IsIso ((Sheaf.modulePullbackDirectImageAdjunction _ _
          (etaleZariskiRingedToposMorphism P)).counit.app E)) ∧
    (∀ E : SheafOfModules.{u + 1}
        (ringCatSheaf (structureSheafCommRing (schemeStack P).toSchPseudofunctor)),
      SheafOfModules.isQuasicoherent
        (ringCatSheaf (structureSheafCommRing (schemeStack P).toSchPseudofunctor)) E →
        SheafOfModules.isQuasicoherent
          (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} P).1)
          ((Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism P)).obj E)) :=
  ⟨fun M hM => etaleZariskiQcUnitIsIso P M hM,
    fun E hE => etaleZariskiQcCounitIsIso P E hE,
    fun E hE => etaleZariskiQcDirectImagePreservesQc P E hE⟩

end HodgeAtoms.SchemeEtaleZariski
