module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.smoothing_weight
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.arm_twist_pull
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
namespace HodgeAtoms.BigJAssembly
set_option quotPrecheck false
local notation "Tgrp" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "Quo[" F "]" => stackActionQuotient Tgrp (F).stack (F).action
local notation "Twist[" X ", " L ", " V ", " χ "]" =>
  (List.map (fun i => stackFiniteLocallyFree_tensor (V i)
    (stackFiniteLocallyFree_pullback (stackActionQuotientForget Tgrp (X).stack (X).action).left
      (torusCharacterLine (splitTorusOverSpecIso ℂ (ULift (Fin 1))).symm (χ i)))) L).foldr
        stackFiniteLocallyFree_biprod (stackFiniteLocallyFree_zero _)

local notation "Idx" => (Fin 1 →₀ ℤ)

/-- On the common slice the two tower lines determine a single smoothing weight. -/
theorem smoothingTower (X Q : AffineEquivariantDMStack ℂ 1)
    {Y Z : StackInGroupoids.{0}} (q : StackInGroupoids.Hom (Quo[X]).X Y)
    (π : StackInGroupoids.Hom (Quo[Q]).X Z) (inc : StackInGroupoids.Hom Y Z)
    (i : X.action.action ⟶ Q.action.action)
    (sq : @Iso _ Pseudofunctor.StrongTrans.homCategory (q.vcomp inc)
      ((equivariantQuotientMap X Q i).vcomp π))
    (C D : StackFiniteLocallyFreeModule Z) (hC : ∀ x t, (C.pullback x).rank t = 1)
    (hD : ∀ x t, (D.pullback x).rank t = 1)
    (b : ULift.{0} (Fin 1) →₀ ℤ) (κ : Idx) (hk : κ ≠ 0)
    (hb : Finsupp.embDomain (Equiv.ulift.symm.toEmbedding : Fin 1 ↪ ULift.{0} (Fin 1)) κ = b) :
    let V := stackFiniteLocallyFree_pullback (equivariantQuotientMap X Q i)
      (stackFiniteLocallyFree_pullback π C)
    let A := stackFiniteLocallyFree_pullback inc C
    let UQ := stackFiniteLocallyFree_tensor (stackFiniteLocallyFree_pullback π D)
      (stackFiniteLocallyFree_pullback (stackActionQuotientForget Tgrp Q.stack Q.action).left
        (torusCharacterLine (splitTorusOverSpecIso ℂ (ULift (Fin 1))).symm b))
    let B := stackFiniteLocallyFree_pullback inc D
    let U := stackFiniteLocallyFree_pullback (equivariantQuotientMap X Q i) UQ
    let wt := fun i : Idx => Finsupp.embDomain
      (Equiv.ulift.symm.toEmbedding : Fin 1 ↪ ULift.{0} (Fin 1)) (-i)
    let S := fun i : Idx => if i = κ then stackFiniteLocallyFree_dual (stackFiniteLocallyFree_tensor A B) else stackFiniteLocallyFree_zero Y
    let s := fun i : Idx => if i = κ then 1 else 0
    let T := stackFiniteLocallyFree_dual (stackFiniteLocallyFree_tensor V U)
    0 ∉ [κ] ∧ (∀ i x t, ((S i).pullback x).rank t = s i) ∧ (∀ i ∉ [κ], s i = 0) ∧
    ∀ L : List Idx, L.Nodup → κ ∈ L → (L.map s).sum = 1 ∧
      Nonempty (Twist[X, L, (fun i => stackFiniteLocallyFree_pullback q (S i)), wt].carrier ≅
        T.carrier) := by
  intro V A UQ B U
  obtain ⟨hr, hu⟩ := bigJFixed_arm_twist_pull X Q q π inc i sq D hD b κ hb
  obtain ⟨s⟩ := pullback_carrier_iso_of_modification sq C
  exact bigJFixed_smoothing_weight X q V U A B
    (stackFiniteLocallyFree_pullback_rank inc C 1 hC) hr κ hk
    ⟨stackFiniteLocallyFree_pullbackCompIso (equivariantQuotientMap X Q i) π C ≪≫ s ≪≫
      (stackFiniteLocallyFree_pullbackCompIso q inc C).symm⟩ hu

end HodgeAtoms.BigJAssembly
