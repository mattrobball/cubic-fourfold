module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.smoothing_stage
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.smoothing_iso
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_surjective.below_rank_cycle_trivial_bundle_localization_trivializing_open_finite_over_open
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.to_etale_iso_of_carrier_iso
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_pullback_comp_iso
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_pullback
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_pullback_tensor
import HodgeAtoms.Nodes.«def».chow.virtual_localization.resolved_pot_localization.weight_sum_dual
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_map_forget.map_forget.api
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_injective.chart_hyperplane_section.etale_retraction_bridge

public section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry HodgeAtoms.Stack Opposite
open scoped MonObj Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
set_option quotPrecheck false
local notation "Tgrp" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "Quo[" F "]" => stackActionQuotient Tgrp (F).stack (F).action

/-- The reweighted arm line on the ordered tuple pulls back to the twist of
the ordinary marked line. The character is unchanged along this quotient map. -/
theorem bigJFixed_arm_twist_pull (X Q : AffineEquivariantDMStack ℂ 1)
    {Y Z : StackInGroupoids.{0}} (q : StackInGroupoids.Hom (Quo[X]).X Y)
    (π : StackInGroupoids.Hom (Quo[Q]).X Z) (inc : StackInGroupoids.Hom Y Z)
    (i : X.action.action ⟶ Q.action.action)
    (sq : @Iso _ Pseudofunctor.StrongTrans.homCategory (q.vcomp inc)
      ((equivariantQuotientMap X Q i).vcomp π))
    (D : StackFiniteLocallyFreeModule Z) (hD : ∀ x t, (D.pullback x).rank t = 1)
    (b : ULift.{0} (Fin 1) →₀ ℤ) (κ : Fin 1 →₀ ℤ)
    (hb : Finsupp.embDomain (Equiv.ulift.symm.toEmbedding : Fin 1 ↪ ULift.{0} (Fin 1)) κ = b) :
    let χ := Finsupp.embDomain (Equiv.ulift.symm.toEmbedding : Fin 1 ↪ ULift.{0} (Fin 1)) κ
    let UQ := stackFiniteLocallyFree_tensor (stackFiniteLocallyFree_pullback π D)
      (stackFiniteLocallyFree_pullback (stackActionQuotientForget Tgrp Q.stack Q.action).left
        (torusCharacterLine (splitTorusOverSpecIso ℂ (ULift (Fin 1))).symm b))
    let B := stackFiniteLocallyFree_pullback inc D
    let U := stackFiniteLocallyFree_pullback (equivariantQuotientMap X Q i) UQ
    (∀ x t, (B.pullback x).rank t = 1) ∧
      Nonempty (U.carrier ≅ (stackFiniteLocallyFree_tensor (stackFiniteLocallyFree_pullback q B)
        (stackFiniteLocallyFree_pullback (stackActionQuotientForget Tgrp X.stack X.action).left
          (torusCharacterLine (splitTorusOverSpecIso ℂ (ULift (Fin 1))).symm χ))).carrier) := by
  subst b
  intro χ UQ B U
  let p := equivariantQuotientMap X Q i
  let f := (stackActionQuotientForget Tgrp Q.stack Q.action).left
  let L := torusCharacterLine (splitTorusOverSpecIso ℂ (ULift (Fin 1))).symm χ
  obtain ⟨s⟩ := pullback_carrier_iso_of_modification sq D
  obtain ⟨t⟩ := stackActionQuotientMap_forget_iso Tgrp X.stack Q.stack X.action Q.action i
  obtain ⟨v⟩ := pullback_carrier_iso_of_modification t.symm L
  obtain ⟨j⟩ := stackFiniteLocallyFree_pullback_tensor_carrierIso p
    (stackFiniteLocallyFree_pullback π D) (stackFiniteLocallyFree_pullback f L)
  refine ⟨stackFiniteLocallyFree_pullback_rank inc D 1 hD, ⟨j ≪≫ ?_⟩⟩
  exact (stackFiniteLocallyFree_tensor_carrierIso_of_carrierIso
    ⟨stackFiniteLocallyFree_pullbackCompIso p π D ≪≫ s ≪≫
      (stackFiniteLocallyFree_pullbackCompIso q inc D).symm⟩
    ⟨stackFiniteLocallyFree_pullbackCompIso p f L ≪≫ v⟩).some

end HodgeAtoms
