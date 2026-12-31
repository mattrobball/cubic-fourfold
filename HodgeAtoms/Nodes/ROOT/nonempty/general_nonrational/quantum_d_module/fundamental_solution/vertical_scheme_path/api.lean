module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.locally_free_section_zero_substack.stack_projective_bundle.projective_bundle_induced_etale_comp_iso.api
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.api
import all HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.comp_etale.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleModuleCompIso.api

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack
universe u
set_option backward.isDefEq.respectTransparency false
local notation "D[" A "]" => schemeStack_isDeligneMumford A
local notation "S[" f "]" => schemeStackMap f

unseal dmModulePullback in
/-- The scheme étale comparison along a composite is the inverse of the
DM pullback comparison after identifying the composite of scheme stack maps. -/
theorem schemeStackPullbackPath {A B C : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C) :
    projectiveBundleInducedEtaleCompIso f g =
      dmModulePullbackCongr (D[C]) (D[A]) (schemeStackMap_comp_eq f g) ≪≫
      (dmModulePullbackComp (S[f]) (S[g]) (D[A]) (D[B]) (D[C])).symm := by
  rw [projectiveBundleInducedEtaleCompIso_def, dmModulePullbackComp_eq_etaleModuleCompIso,
    etaleModuleCompIso_eq, dmModulePullbackCongr_def]
  rfl

end HodgeAtoms.Stack
