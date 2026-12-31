module
public import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».trivial_action_euler.assembly.api
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_pullback
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».moving_weight_bundle.api
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».moving_weight_bundle.rank
import HodgeAtoms.Nodes.«def».chow.virtual_localization.localized_rankwise_top_chern_cap.carrier_iso
import HodgeAtoms.Nodes.«def».chow.virtual_localization.resolved_pot_localization.weight_sum_dual
import HodgeAtoms.Nodes.«def».chow.virtual_localization.resolved_pot_localization.split_sum
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_pullback_tensor
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_pullback_comp_iso.two_iso
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_map_forget.map_forget.api
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_injective.chart_hyperplane_section.etale_retraction_bridge
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_d_pullback_map_id
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_pullback_exact

import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.atlas_weight_factors
public section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry HodgeAtoms.Stack Opposite
open scoped MonObj Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
set_option quotPrecheck false
local notation "Tgrp" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "Quo[" F "]" => stackActionQuotient Tgrp (F).stack (F).action
local notation "Twist[" X ", " L ", " V ", " χ "]" =>
  (List.map (fun i => stackFiniteLocallyFree_tensor (V i)
    (stackFiniteLocallyFree_pullback (stackActionQuotientForget Tgrp (X).stack (X).action).left
      (torusCharacterLine (splitTorusOverSpecIso ℂ (ULift (Fin 1))).symm (χ i)))) L).foldr
        stackFiniteLocallyFree_biprod (stackFiniteLocallyFree_zero _)

/-- The twisted normal sum on the matching stack pulls back along the
quotient square to the twists of the ordinary pulled back summands. -/
theorem bigJFixed_normal_sum_pullback
    (X Q : AffineEquivariantDMStack ℂ 1) (f : X.action.action ⟶ Q.action.action)
    {U Y : StackInGroupoids.{0}} (q : StackInGroupoids.Hom (Quo[X]).X U)
    (π : StackInGroupoids.Hom (Quo[Q]).X Y) (inc : StackInGroupoids.Hom U Y)
    (cell : @Iso _ Pseudofunctor.StrongTrans.homCategory (q.vcomp inc)
      ((equivariantQuotientMap X Q f).vcomp π))
    {I : Type} (l : List I) (B : I → StackFiniteLocallyFreeModule Y)
    (χ : I → ULift.{0} (Fin 1) →₀ ℤ) :
    let R := Twist[Q, l, (fun i => stackFiniteLocallyFree_pullback π (B i)), χ]
    let N := fun i => stackFiniteLocallyFree_pullback inc (B i)
    Nonempty (Twist[X, l, (fun i => stackFiniteLocallyFree_pullback q (N i)), χ].carrier ≅
      (stackFiniteLocallyFree_pullback (equivariantQuotientMap X Q f) R).carrier) := by
  intro R N
  let p := equivariantQuotientMap X Q f
  have sums {U V : StackInGroupoids.{0}} (g : StackInGroupoids.Hom U V)
      {idx : Type} (l : List idx) (M : idx → StackFiniteLocallyFreeModule V)
      (N : idx → StackFiniteLocallyFreeModule U)
      (e : ∀ i, Nonempty ((stackFiniteLocallyFree_pullback g (M i)).carrier ≅ (N i).carrier)) :
      Nonempty ((stackFiniteLocallyFree_pullback g ((l.map M).foldr stackFiniteLocallyFree_biprod
        (stackFiniteLocallyFree_zero V))).carrier ≅
        ((l.map N).foldr stackFiniteLocallyFree_biprod (stackFiniteLocallyFree_zero U)).carrier) := by
    induction l with
    | nil =>
      have hp : IsZero (stackFiniteLocallyFree_pullback g (stackFiniteLocallyFree_zero V)).carrier := by
        apply (IsZero.iff_id_eq_zero _).mpr
        rw [← stackFiniteLocallyFree_pullbackMap_id, (stackFiniteLocallyFree_zero_isZero_carrier V).eq_of_src (𝟙 _) 0,
          stackFiniteLocallyFree_pullbackMap_zero]
      exact ⟨hp.iso (stackFiniteLocallyFree_zero_isZero_carrier U)⟩
    | cons i l ih =>
      simp only [List.map_cons, List.foldr_cons]
      exact ⟨(stackFiniteLocallyFree_pullback_biprod g _ _).some ≪≫
        (stackFiniteLocallyFree_biprod_carrierIso_of_carrierIso (e i) ih).some⟩
  apply Nonempty.map Iso.symm
  refine sums p l _ _ ?_
  intro i
  refine ⟨(stackFiniteLocallyFree_pullback_tensor_carrierIso p _ _).some ≪≫
    (stackFiniteLocallyFree_tensor_carrierIso_of_carrierIso ?_ ?_).some⟩
  · exact ⟨(stackFiniteLocallyFree_pullback_pullback_iso_of_twoIso p π _ cell.symm (B i)).some ≪≫
      (stackFiniteLocallyFree_pullback_pullback_iso_of_twoIso q inc _ (Iso.refl _) (B i)).some.symm⟩
  · exact stackFiniteLocallyFree_pullback_pullback_iso_of_twoIso p _ _
      (stackActionQuotientMap_forget_iso Tgrp X.stack Q.stack X.action Q.action f).some _
end HodgeAtoms
