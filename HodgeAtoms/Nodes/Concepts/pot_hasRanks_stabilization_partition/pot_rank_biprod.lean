module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.pot_hasRanks_stabilization_partition.pot_rank_biprod_comm
public import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.hasRanks
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.source_site_pullbacks
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_module_native.etale_module_has_rank
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.smooth_virtual_class.behrend_fantechi_open_restriction_datum.etale_module_pullback_rank

import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_module_native.etale_module_has_rank.api

public section

open CategoryTheory Limits TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false in
/-- The étale rank of a binary biproduct on a stack is the sum of the étale ranks of its two
summands. -/
theorem pot_rank_biprod (Y : StackInGroupoids.{u})
    (A M : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor)))
    (r s : ℕ)
    (hA : EtaleModuleHasRank
      ((SheafOfModules.restrictScalars.{u + 1}
        (structureSheafComparison Y).inv).obj A) r)
    (hM : EtaleModuleHasRank
      ((SheafOfModules.restrictScalars.{u + 1}
        (structureSheafComparison Y).inv).obj M) s) :
    EtaleModuleHasRank
      ((SheafOfModules.restrictScalars.{u + 1}
        (structureSheafComparison Y).inv).obj (A ⊞ M)) (r + s) := by
  classical
  obtain ⟨qA, hqA, hrA⟩ := EtaleModuleHasRank.exists_frames hA
  obtain ⟨qA', hqA', hrA'⟩ :=
    HodgeAtoms.Stack.rankData_of_restrictScalars_cancel
      (structureSheafComparison Y) A r qA hqA hrA
  obtain ⟨qM, hqM, hrM⟩ := EtaleModuleHasRank.exists_frames hM
  obtain ⟨qM', hqM', hrM'⟩ :=
    HodgeAtoms.Stack.rankData_of_restrictScalars_cancel
      (structureSheafComparison Y) M s qM hqM hrM
  haveI : HasPullbacks (AlgebraicSpaceEtaleObject Y.toSchPseudofunctor) :=
    etaleSite_hasPullbacks Y.toSchPseudofunctor
  obtain ⟨q, hq, hr⟩ := HodgeAtoms.Stack.pot_rank_biprod_comm
    (R := ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor))
    qA' hqA' hrA' qM' hqM' hrM'
  obtain ⟨q', hq', hr'⟩ :=
    transport_rank_scalars (structureSheafComparison Y).symm (A ⊞ M) (r + s) q hq hr
  exact EtaleModuleHasRank.intro q' hq' hr'

end HodgeAtoms.Stack
