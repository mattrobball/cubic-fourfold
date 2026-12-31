module
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.vertical_point_chart.model_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.frame_unit
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.chart_section_pullback.stack_coherence
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.comp_etale.api
public section
open CategoryTheory CategoryTheory.Sheaf TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
set_option quotPrecheck false
local notation "St" X:max => StackInGroupoids.toSchPseudofunctor X
local notation "P[" f "," h "," k "]" => modulePullback.{1} _ _ (inducedEtaleRingedToposMorphism f h k)

unseal dmModulePullback in
/-- Reversing the chart cell inverts the corresponding module
pullback comparison. -/
theorem bigJFixed_frame_reverse {N W : StackInGroupoids.{0}}
    (hN : IsDeligneMumford N) (hW : IsDeligneMumford W)
    {f g : St W ⟶ St N} (α : f ≅ g) :
    etaleModuleTwoIso α.symm hN hW = (etaleModuleTwoIso α hN hW).symm := by
  apply Iso.ext
  apply NatTrans.ext
  funext M
  have h := etalePullbackTwoIso_symm_hom_app hN hW α M
  rw [etalePullbackTwoIso_eq, etalePullbackTwoIso_eq] at h
  rw [Iso.symm_hom, etaleModuleTwoIso_eq, etaleModuleTwoIso_eq]
  exact h

end HodgeAtoms
