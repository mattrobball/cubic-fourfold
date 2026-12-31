module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.schemeQuasicoherentDegreeOneQuotient
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.schemeTautologicalO1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.normalized_curve_degree.sheaf_toModules_iso
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Invertible
public import TauCeti.AlgebraicGeometry.IdealSheaf.Pullback
public import Hironaka.Scheme.ProjectiveBundle.BlowUp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.ordinary_exceptional_hyperplane_identity.required_data.line_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.normalized_curve_degree.sheaf_toModules_iso.api
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.schemeQuasicoherentDegreeOneQuotient.api
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.scheme_tautological_quotient_epi
import TauCeti.AlgebraicGeometry.LineBundle.Pullback

public section

open AlgebraicGeometry CategoryTheory Scheme.Modules
open TauCeti.AlgebraicGeometry (InvertibleSheaf QuasicoherentSheaf)

namespace HodgeAtoms

universe u

local notation "pback" => Scheme.Modules.pullback

/-- Blowup side of the exceptional bundle normalization: for an ideal datum `I` on `Y` with
quasi-coherent module and effective Cartier exceptional ideal, the exceptional ideal sheaf on the
blowup is isomorphic to the pullback of `O(1)` along the closed immersion of the blowup into the
projective bundle of `I`, compatibly with the two quotients of the pulled-back `I`: the ideal
pullback map and the pulled-back degree-one quotient. -/
theorem exceptionalBundleNormalizationBlowupLine {Y : Scheme.{u}} (Ic : Y.IdealSheafData)
    [hT : Ic.toModules.IsQuasicoherent] (hJ : (Ic.comap Ic.blowUpπ).IsEffectiveCartier) :
    ∃ β : (Ic.comap Ic.blowUpπ).sheaf ≅ (pback Ic.blowUpToProjectiveBundle).obj
        (Stack.schemeTautologicalO1 ⟨Ic.toModules, hT⟩).obj,
      ((pback Ic.blowUpπ).map (sheafToModulesIso Ic).inv ≫ Ic.pullbackSheafHom Ic.blowUpπ) ≫
          β.hom =
        (pullbackCongr Ic.blowUpToProjectiveBundle_π.symm).hom.app Ic.toModules ≫
          (pullbackComp Ic.blowUpToProjectiveBundle Ic.toModules.projectiveBundleπ).inv.app
            Ic.toModules ≫
          (pback Ic.blowUpToProjectiveBundle).map
            (Stack.schemeQuasicoherentDegreeOneQuotient ⟨Ic.toModules, hT⟩) := by
  have hcompat : (sheafToModulesIso Ic).inv ≫ Ic.sheafι =
      (Scheme.Modules.fullyFaithfulToPresheafOfModules.preimage Ic.toSubmodule.ι :
        Ic.toModules ⟶ SheafOfModules.unit Y.ringCatSheaf) := by
    calc (sheafToModulesIso Ic).inv ≫ Ic.sheafι
        = (sheafToModulesIso Ic).inv ≫
            ((sheafToModulesIso Ic).hom ≫
              (Scheme.Modules.fullyFaithfulToPresheafOfModules.preimage
                Ic.toSubmodule.ι :
                Ic.toModules ⟶ SheafOfModules.unit Y.ringCatSheaf)) :=
          congrArg ((sheafToModulesIso Ic).inv ≫ ·)
            (sheafToModulesIso_hom_idealIncl Ic).symm
      _ = ((sheafToModulesIso Ic).inv ≫ (sheafToModulesIso Ic).hom) ≫
            (Scheme.Modules.fullyFaithfulToPresheafOfModules.preimage
              Ic.toSubmodule.ι :
              Ic.toModules ⟶ SheafOfModules.unit Y.ringCatSheaf) :=
          (Category.assoc _ _ _).symm
      _ = (Scheme.Modules.fullyFaithfulToPresheafOfModules.preimage Ic.toSubmodule.ι :
            Ic.toModules ⟶ SheafOfModules.unit Y.ringCatSheaf) :=
          (congrArg (· ≫ _)
            (sheafToModulesIso Ic).inv_hom_id).trans (Category.id_comp _)
  have hqI : ((pback Ic.blowUpπ).map (sheafToModulesIso Ic).inv ≫
      Ic.pullbackSheafHom Ic.blowUpπ) ≫ (Ic.comap Ic.blowUpπ).sheafι =
      (pback Ic.blowUpπ).map
        ((Scheme.Modules.fullyFaithfulToPresheafOfModules.preimage Ic.toSubmodule.ι :
          Ic.toModules ⟶ SheafOfModules.unit Y.ringCatSheaf)) ≫
        (Scheme.Modules.pullbackObjUnitIso Ic.blowUpπ).hom := by
    calc ((pback Ic.blowUpπ).map (sheafToModulesIso Ic).inv ≫
          Ic.pullbackSheafHom Ic.blowUpπ) ≫ (Ic.comap Ic.blowUpπ).sheafι
        = (pback Ic.blowUpπ).map (sheafToModulesIso Ic).inv ≫
            (Ic.pullbackSheafHom Ic.blowUpπ ≫ (Ic.comap Ic.blowUpπ).sheafι) :=
          Category.assoc _ _ _
      _ = (pback Ic.blowUpπ).map (sheafToModulesIso Ic).inv ≫
            ((pback Ic.blowUpπ).map Ic.sheafι ≫ (Scheme.Modules.pullbackObjUnitIso Ic.blowUpπ).hom) :=
          congrArg _ (Scheme.IdealSheafData.pullbackSheafHom_sheafι Ic Ic.blowUpπ)
      _ = ((pback Ic.blowUpπ).map (sheafToModulesIso Ic).inv ≫ (pback Ic.blowUpπ).map Ic.sheafι) ≫
            (Scheme.Modules.pullbackObjUnitIso Ic.blowUpπ).hom :=
          (Category.assoc _ _ _).symm
      _ = (pback Ic.blowUpπ).map ((sheafToModulesIso Ic).inv ≫ Ic.sheafι) ≫
            (Scheme.Modules.pullbackObjUnitIso Ic.blowUpπ).hom :=
          congrArg (· ≫ _) ((pback Ic.blowUpπ).map_comp _ _).symm
      _ = (pback Ic.blowUpπ).map
            ((Scheme.Modules.fullyFaithfulToPresheafOfModules.preimage Ic.toSubmodule.ι :
              Ic.toModules ⟶ SheafOfModules.unit Y.ringCatSheaf)) ≫
            (Scheme.Modules.pullbackObjUnitIso Ic.blowUpπ).hom :=
          congrArg (· ≫ _) (congrArg (pback Ic.blowUpπ).map hcompat)
  have : Epi (Stack.schemeQuasicoherentDegreeOneQuotient ⟨Ic.toModules, hT⟩) :=
    Stack.schemeTautologicalQuotient_epi _
  have : Epi ((pullbackCongr Ic.blowUpToProjectiveBundle_π.symm).hom.app Ic.toModules ≫
      (pullbackComp Ic.blowUpToProjectiveBundle Ic.toModules.projectiveBundleπ).inv.app
        Ic.toModules ≫
      (pback Ic.blowUpToProjectiveBundle).map
        (Stack.schemeQuasicoherentDegreeOneQuotient ⟨Ic.toModules, hT⟩)) :=
    epi_comp' inferInstance (epi_comp' inferInstance
      (Stack.schemeModulesPullback_map_epi Ic.blowUpToProjectiveBundle _))
  exact existsPullbackIdealQuotientIso Ic.blowUpπ Ic hT hJ _ hqI _ _

end HodgeAtoms
