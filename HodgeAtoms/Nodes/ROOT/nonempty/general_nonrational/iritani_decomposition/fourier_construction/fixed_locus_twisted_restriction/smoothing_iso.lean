module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.tensor_assoc
public import HodgeAtoms.Nodes.def.chow.virtual_localization.resolved_pot_localization.weight_sum_dual
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_c2_line.dual_tensor_carrier
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.stack_finite_locally_free_dual_to_etale_of_carrier_iso
import HodgeAtoms.Nodes.def.chow.torus_character_line.dual_iso
import HodgeAtoms.Nodes.def.stack_layer.stack_action_quotient_unit_square
import HodgeAtoms.Nodes.def.locally_free_section_zero_substack.stack_finite_locally_free_pullback_tensor
import HodgeAtoms.Nodes.def.chow.equivariant_chern_operations_compatible.split_modules
import HodgeAtoms.Nodes.def.locally_free_section_zero_substack.to_etale_iso_of_carrier_iso
public import Mathlib.Analysis.Complex.Basic

public section
open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
set_option quotPrecheck false
local notation "Tgrp" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "Quo[" F "]" => stackActionQuotient Tgrp (F).stack (F).action
local notation "PB" => stackFiniteLocallyFree_pullback
local notation "Tens" => stackFiniteLocallyFree_tensor
local notation "Dual" => stackFiniteLocallyFree_dual
local notation "Line" => torusCharacterLine (splitTorusOverSpecIso ℂ (ULift (Fin 1))).symm

/-- Dualizing a smoothing tensor negates its character and dualizes the ordinary tensor. -/
theorem bigJFixed_smoothing_iso (X : AffineEquivariantDMStack ℂ 1)
    {Y : StackInGroupoids.{0}} (q : StackInGroupoids.Hom (Quo[X]).X Y)
    (V U : StackFiniteLocallyFreeModule (Quo[X]).X)
    (D B : StackFiniteLocallyFreeModule Y) (χ : ULift.{0} (Fin 1) →₀ ℤ)
    (eV : Nonempty (V.carrier ≅ (PB q D).carrier))
    (eU : Nonempty (U.carrier ≅ (Tens (PB q B)
      (PB (stackActionQuotientForget Tgrp X.stack X.action).left (Line χ))).carrier)) :
    Nonempty ((Tens (PB q (Dual (Tens D B)))
      (PB (stackActionQuotientForget Tgrp X.stack X.action).left (Line (-χ)))).carrier ≅
        (Dual (Tens V U)).carrier) := by
  let r := (stackActionQuotientForget Tgrp X.stack X.action).left
  let L := PB r (Line χ)
  obtain ⟨e⟩ := stackFiniteLocallyFree_tensor_carrierIso_of_carrierIso eV eU
  obtain ⟨a⟩ := bigJFixed_tensor_assoc (PB q D) (PB q B) L
  obtain ⟨b⟩ := stackFiniteLocallyFree_tensor_carrierIso_of_carrierIso
    (N := L) (N' := L) (stackFiniteLocallyFree_pullback_tensor_carrierIso q D B) ⟨Iso.refl _⟩
  obtain ⟨φ,hφ⟩ := stackFiniteLocallyFree_pullbackIso_of_carrier_iso
    (M₀ := Tens V U) (M₁ := Tens (PB q (Tens D B)) L) (e ≪≫ a.symm ≪≫ b.symm)
  obtain ⟨d⟩ := stackFiniteLocallyFree_dual_carrierIso_of_pullbackIso
    (M₀ := Tens V U) (M₁ := Tens (PB q (Tens D B)) L) φ hφ
  obtain ⟨w⟩ := stackFiniteLocallyFree_dual_tensor_pullback_carrierIso q r (Tens D B) (Line χ)
  obtain ⟨-, t, -, ht⟩ := stackActionQuotient_unit_isTwoCartesian Tgrp X.stack X.action
  obtain ⟨ed⟩ := torusCharacterLine_dual_carrierIso ℂ t ht χ
  have er := stackFiniteLocallyFree_pullbackCarrierIso r ed
  obtain ⟨j⟩ := stackFiniteLocallyFree_tensor_carrierIso_of_carrierIso
    (M := PB q (Dual (Tens D B))) ⟨Iso.refl _⟩ ⟨er⟩
  exact ⟨(d ≪≫ w ≪≫ j).symm⟩
end HodgeAtoms
