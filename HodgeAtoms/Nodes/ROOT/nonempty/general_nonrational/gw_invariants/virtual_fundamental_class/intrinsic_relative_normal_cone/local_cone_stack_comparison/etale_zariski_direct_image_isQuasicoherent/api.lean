module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.etale_zariski_direct_image_isQuasicoherent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.etale_affine_sections_base_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.etale_zariski_ringed_topos_morphism.module_sections
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dm_stack_nowhere_vanishing_section.api
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.structure_presheaf_is_sheaf
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.structure_sheaf.api
public import HodgeAtoms.Nodes.«def».stack_layer.represented_global_sections_evaluation.api
public import HodgeAtoms.Nodes.«def».stack_layer.global_functions_map.api
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.etale_zariski_direct_image_isQuasicoherent

public section

open CategoryTheory AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- The value of `etaleZariskiRingEquiv`: restrict to the open, take the represented section, and
apply the sheafification unit at `G(W)`. -/
theorem etaleZariskiRingEquiv_apply (P : Scheme.{u}) (W : P.Opens) (x : Γ(P, W)) :
    let Y := (schemeStack P).toSchPseudofunctor
    let chart := ((schemeEtaleComparisonFunctor P).obj (Scheme.Etale.mk (𝟙 P))).object
    let G := zariskiRestrictionSiteFunctor Y P chart.v chart.isEtale
    etaleZariskiRingEquiv P W x =
      (toSheafify (etaleTopology Y) (structurePresheaf Y)).app (op (G.obj W))
        ((representedGlobalSectionsEvaluation W.toScheme).symm
          (P.restrictFunctorΓ.inv.app (op W) x)) := by
  intro Y chart G
  exact schemeEtaleRingEquiv_apply P W.ι _

end HodgeAtoms.Stack
