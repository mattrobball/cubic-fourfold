module

public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stack_tautological_line_subbundle
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.schemeDegreeOneQuotientEqQuasicoherent
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.schemeTautologicalIncl.api
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.scheme_tautological_quotient_epi
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_b_taut.scheme_tautological_core

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Pulling back the scheme-level tautological inclusion `𝒪(-1) ⟶ π^* E` along any scheme
morphism `s : S ⟶ P(E^∨)` yields a map that is injective on global sections. -/
theorem schemeTautologicalIncl_pullback_app_injective
    {T S : Scheme.{u}} (E : FiniteLocallyFreeSheaf T)
    (s : S ⟶ Scheme.Modules.projectiveBundle ((dualQuasicoherent E).obj : T.Modules)) :
    Function.Injective
      (((Scheme.Modules.pullback s).map (schemeTautologicalIncl E)).val.app (op ⊤)) := by
  have hq : schemeDegreeOneQuotient E =
      schemeQuasicoherentDegreeOneQuotient (dualQuasicoherent E) :=
    schemeDegreeOneQuotient_eq_quasicoherent E
  have hepi : Epi (schemeDegreeOneQuotient E) :=
    hq.symm ▸ schemeTautologicalQuotient_epi (dualQuasicoherent E)
  exact @incl_pullback_app_injective_core T _ S _ s E
    (schemeTautologicalO1 (dualQuasicoherent E))
    (schemeDegreeOneQuotient E) hepi
    (schemeTautologicalIncl E) (schemeTautologicalIncl_def E)

end HodgeAtoms.Stack
