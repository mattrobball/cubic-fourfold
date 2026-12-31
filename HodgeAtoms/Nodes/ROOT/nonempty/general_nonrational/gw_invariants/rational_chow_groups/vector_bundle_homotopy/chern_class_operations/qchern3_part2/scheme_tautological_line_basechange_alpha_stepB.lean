module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stack_tautological_line_subbundle
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.schemeTautologicalIncl.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.flf_dual_pullback_helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.projective_bundle_line_trans_coherence
public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped MonoidalCategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u
/-- Second dual step of the scheme tautological line base-change computation:
dualizing the pullback congruence along equal scheme morphisms and composing
with the inverse dual pullback comparison gives the other inverse dual
pullback comparison followed by the symmetric pullback congruence on duals. -/
@[blueprint "scheme_tautological_line_basechange_alpha_step_b"]
theorem schemeTautologicalLineBaseChange_alphaStepB
    {S T : Scheme.{u}} {u v : S ⟶ T} (h : u = v) (E : FiniteLocallyFreeSheaf T) :
    FiniteLocallyFreeSheaf.dualFunctor.map
          (finiteLocallyFreePullbackCongr h E).hom.op ≫
        (FiniteLocallyFreeSheaf.pullbackDualIso u E).inv =
      (FiniteLocallyFreeSheaf.pullbackDualIso v E).inv ≫
        (finiteLocallyFreePullbackCongr h.symm (FiniteLocallyFreeSheaf.dual E)).hom := by
  subst h
  simp [finiteLocallyFreePullbackCongr_eq_eqToIso]
  exact Category.id_comp _

end HodgeAtoms.Stack
