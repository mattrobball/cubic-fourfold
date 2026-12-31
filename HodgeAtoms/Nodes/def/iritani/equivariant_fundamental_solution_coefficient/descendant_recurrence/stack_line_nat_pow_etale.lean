module

public import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.descendant_recurrence.stack_line_nat_pow
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtale
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comparison
public import HodgeAtoms.Nodes.«def».ringed_space_module_symmetric_power.tensor_sheaf_components.n_fold_sheaf_tensor_power
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Basic
import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.descendant_recurrence.stack_line_nat_pow.api
import HodgeAtoms.Nodes.«def».stack_layer.first_chern_pullback_trivial
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_pullback_tensor
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_to_etale_tensor
import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks.whitney_formula.segre_divisor.first_chern_on_integral
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.child2.sheaf_equivalence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.stack_finite_locally_free_to_etale_unit_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.trivial_line_twist.push_unit

public noncomputable section

open CategoryTheory TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

/-- Pulling back `stackLineNatPow P n` along `q : Z ⟶ Q` to a Deligne–Mumford stack `Z` and
restricting to the small étale site identifies (after scalar transport along
`structureSheafComparison Z`) with the `n`-fold sheaf tensor power of the small étale restriction
of `q^* P`. -/
theorem stackFiniteLocallyFree_toEtale_pullback_stackLineNatPow_iso
    {Z Q : StackInGroupoids.{0}} (hZ : IsDeligneMumford Z)
    (q : StackInGroupoids.Hom Z Q) (P : StackFiniteLocallyFreeModule Q) :
    ∀ n : ℕ,
      let toComm := _root_.SheafOfModules.restrictScalars.{1} (structureSheafComparison Z).hom
      let fromComm := _root_.SheafOfModules.restrictScalars.{1} (structureSheafComparison Z).inv
      Nonempty (stackFiniteLocallyFree_toEtale
          (stackFiniteLocallyFree_pullback q (stackLineNatPow P n)) ≅
        fromComm.obj (TauCeti.SheafOfModules.nFoldSheafTensorPower
          (structureSheafCommRing Z.toSchPseudofunctor)
          (toComm.obj (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback q P))) n).1)
  | 0 => by
      intro toComm fromComm
      rw [stackLineNatPow_zero]
      obtain ⟨hpb⟩ := stackFiniteLocallyFree_pullback_iso_unit q (stackFiniteLocallyFree_unit Q)
        (Iso.refl _)
      obtain ⟨het⟩ := stackFiniteLocallyFree_toEtale_nonempty_iso hpb
      obtain ⟨hu⟩ := stackFiniteLocallyFree_toEtale_unit_iso (Y := Z)
      obtain ⟨hru⟩ := restrictScalars_unit_of_iso (structureSheafComparison Z).symm
      exact ⟨het ≪≫ hu ≪≫ hru.symm⟩
  | 1 => by
      intro toComm fromComm
      rw [stackLineNatPow_succ, stackLineNatPow_zero]
      obtain ⟨hpt⟩ := stackFiniteLocallyFree_pullback_tensor_carrierIso q
        (stackFiniteLocallyFree_unit Q) P
      obtain ⟨het⟩ := stackFiniteLocallyFree_toEtale_nonempty_iso hpt
      obtain ⟨ht⟩ := stackFiniteLocallyFree_toEtale_tensor hZ
        (stackFiniteLocallyFree_pullback q (stackFiniteLocallyFree_unit Q))
        (stackFiniteLocallyFree_pullback q P)
      obtain ⟨hpb0⟩ := stackFiniteLocallyFree_pullback_iso_unit q (stackFiniteLocallyFree_unit Q)
        (Iso.refl _)
      obtain ⟨het0⟩ := stackFiniteLocallyFree_toEtale_nonempty_iso hpb0
      obtain ⟨hu⟩ := stackFiniteLocallyFree_toEtale_unit_iso (Y := Z)
      obtain ⟨hru⟩ := restrictScalars_unit_of_iso (structureSheafComparison Z)
      have hunitComm : toComm.obj (stackFiniteLocallyFree_toEtale
            (stackFiniteLocallyFree_pullback q (stackFiniteLocallyFree_unit Q))) ≅
          _root_.SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf
            (structureSheafCommRing Z.toSchPseudofunctor)) :=
        toComm.mapIso (het0 ≪≫ hu) ≪≫ hru
      exact ⟨het ≪≫ ht ≪≫ fromComm.mapIso
        (TauCeti.SheafOfModules.tensorProductCongrLeft
          (structureSheafCommRing Z.toSchPseudofunctor) hunitComm ≪≫
          TauCeti.SheafOfModules.tensorProductUnitIsoLeft
            (structureSheafCommRing Z.toSchPseudofunctor) _)⟩
  | n + 2 => by
      intro toComm fromComm
      rw [stackLineNatPow_succ]
      obtain ⟨hpt⟩ := stackFiniteLocallyFree_pullback_tensor_carrierIso q
        (stackLineNatPow P (n + 1)) P
      obtain ⟨het⟩ := stackFiniteLocallyFree_toEtale_nonempty_iso hpt
      obtain ⟨ht⟩ := stackFiniteLocallyFree_toEtale_tensor hZ
        (stackFiniteLocallyFree_pullback q (stackLineNatPow P (n + 1)))
        (stackFiniteLocallyFree_pullback q P)
      obtain ⟨hih⟩ := stackFiniteLocallyFree_toEtale_pullback_stackLineNatPow_iso hZ q P (n + 1)
      have hcomm : toComm.obj (stackFiniteLocallyFree_toEtale
            (stackFiniteLocallyFree_pullback q (stackLineNatPow P (n + 1)))) ≅
          (TauCeti.SheafOfModules.nFoldSheafTensorPower
            (structureSheafCommRing Z.toSchPseudofunctor)
            (toComm.obj (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback q P)))
            (n + 1)).1 :=
        toComm.mapIso hih ≪≫
          (sheafRestrictEquiv (structureSheafComparison Z)).counitIso.app _
      exact ⟨het ≪≫ ht ≪≫ fromComm.mapIso
        (TauCeti.SheafOfModules.tensorProductComm
          (structureSheafCommRing Z.toSchPseudofunctor) _ _ ≪≫
          TauCeti.SheafOfModules.tensorProductCongrRight
            (structureSheafCommRing Z.toSchPseudofunctor) hcomm)⟩

end HodgeAtoms.Stack
