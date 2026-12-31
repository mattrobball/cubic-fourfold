module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.api
public import HodgeAtoms.Nodes.def.stack_finite_locally_free_module
public import HodgeAtoms.Nodes.def.locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtale
public import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.structure_sheaf_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.grr_etale_frames
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.finite_locally_free_dual_tensor_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_perfect_pullback_chart_model
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.monoidal_internal_dual_comparison_is_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child3
import TauCeti.CategoryTheory.Monoidal.Rigid.OfClosed
import StacksFrontier.CategoryTheory.Sites.Modules.Colimits

public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data_public.DifferentialStackModules
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.rank_stabilization.linearization_laws.api
public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false


/-- Pullback along a map of DM stacks commutes with dualizing a finite
locally free module on the small etale site, by its exact pairing. -/
theorem bigJFixed_flf_dual_pullback {X Z : StackInGroupoids.{0}}
    (w : StackInGroupoids.Hom X Z) (hZ : IsDeligneMumford Z) (hX : IsDeligneMumford X)
    (M : DifferentialStackModules Z)
    (hJZ : SheafOfModules.isFiniteLocallyFree
      (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing Z.toSchPseudofunctor)) M) :
    Nonempty ((dmModulePullback w hZ hX).obj M.dual ≅
      ((dmModulePullback w hZ hX).obj M).dual) := by
  have := HodgeAtoms.Stack.etaleSite_hasPullbacks Z.toSchPseudofunctor
  have : ∀ (W : AlgebraicSpaceEtaleObject Z.toSchPseudofunctor) (V : Over W),
      HasSheafify (((etaleTopology Z.toSchPseudofunctor).over W).over V)
        AddCommGrpCat.{1} :=
    fun W V => Stacks.AlgebraicGeometry.SheafOfModules.hasSheafify_of_locallyBijective
  have : IsIso (TauCeti.dualTensorIhom M) :=
    isIso_dualTensorIhom_of_isFiniteLocallyFree
      (R := structureSheafCommRing Z.toSchPseudofunctor) _ hJZ
  let : ExactPairing M.dual M := TauCeti.exactPairingOfIsIsoDualTensorIhom
  let := dmModulePullback_monoidal w hZ hX
  have := monoidalInternalDualComparison_isIso (dmModulePullback w hZ hX) M M.dual
  exact ⟨asIso (monoidalInternalDualComparison (dmModulePullback w hZ hX) M)⟩

end HodgeAtoms
