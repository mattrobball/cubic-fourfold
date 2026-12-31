module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.schemeQuasicoherentDegreeOneQuotient
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.schemeQuasicoherentDegreeOneQuotient.api
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.relProjDegreeOneQuotient_epi

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The degree-one generators surject onto the twisting line on a scheme projective bundle. -/
@[blueprint "scheme_tautological_quotient_epi"]
theorem schemeTautologicalQuotient_epi {T : Scheme.{u}} (D : QuasicoherentSheaf T) :
    Epi (schemeQuasicoherentDegreeOneQuotient D) := by
  haveI : Epi (relProjDegreeOneQuotient D) := relProjDegreeOneQuotient_epi D
  obtain ⟨i, hi⟩ := schemeQuasicoherentDegreeOneQuotient_comparison D
  rw [hi]
  refine epi_comp' ?_ (epi_comp' ?_ (epi_comp' ?_ ?_))
  · haveI : IsIso ((Scheme.Modules.pullbackCongr
        (projectiveBundleIsoRelativeProj_toBase D).symm).hom.app D.obj) :=
      inferInstanceAs (IsIso (((Scheme.Modules.pullbackCongr
        (projectiveBundleIsoRelativeProj_toBase D).symm).app D.obj).hom))
    infer_instance
  · haveI : IsIso ((Scheme.Modules.pullbackComp (projectiveBundleIsoRelativeProj D).hom
        ((gradedSymmetricAlgebra T).obj D).obj.relativeProjToBase).inv.app D.obj) :=
      inferInstanceAs (IsIso (((Scheme.Modules.pullbackComp
        (projectiveBundleIsoRelativeProj D).hom
        ((gradedSymmetricAlgebra T).obj D).obj.relativeProjToBase).app D.obj).inv))
    infer_instance
  · exact schemeModulesPullback_map_epi _ _
  · infer_instance

end HodgeAtoms.Stack
