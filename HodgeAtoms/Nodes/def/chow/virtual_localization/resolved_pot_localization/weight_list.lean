module

public import HodgeAtoms.Nodes.def.vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.stackFiniteLocallyFree_pullbackMap
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».moving_weight_bundle
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors_public.moduleWeightProjector
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.is_labelled_quotient_module_linearization
public import HodgeAtoms.Nodes.«def».stack_layer.trivial_action_quotient_projection_public.trivialActionQuotientProjection
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».moving_weight_bundle.api
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».moving_weight_bundle.rank
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.trivial_coherent_action_public.trivialDmStackGroupAction.api
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.faces_support
import HodgeAtoms.Nodes.«def».chow.equivariant_chern_operations_compatible.padding_chern
import HodgeAtoms.Nodes.«def».chow.virtual_localization.is_labelled_quotient_module_linearization.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.atlas_map_descent
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.padding_retraction
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.quotient_cover
import HodgeAtoms.Nodes.«def».chow.virtual_localization.resolved_pot_localization.atlas_section
import HodgeAtoms.Nodes.«def».chow.virtual_localization.resolved_pot_localization.bundle_projectors
import HodgeAtoms.Nodes.«def».chow.virtual_localization.resolved_pot_localization.cell_projector
import HodgeAtoms.Nodes.«def».chow.virtual_localization.resolved_pot_localization.descended_factor
import HodgeAtoms.Nodes.«def».chow.virtual_localization.resolved_pot_localization.foldr_biprod
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.section_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_pullback_exact
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_d_pullback_map_id

/-! # A moving bundle on a trivial torus quotient is a summand of a sum of twists -/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "OnBase" X:max => StackOver.ofSlice (X).val (X).property.1 (X).property.2

/-- Restricting maps of bundles along a map of stacks is additive. -/
theorem stackFiniteLocallyFree_pullbackMap_list_sum {W Z : StackInGroupoids.{0}}
    (p : StackInGroupoids.Hom W Z) {D D' : StackFiniteLocallyFreeModule Z} {Idx : Type*} (l : List Idx)
    (g : Idx → (D.carrier ⟶ D'.carrier)) :
    stackFiniteLocallyFree_pullbackMap p (l.map g).sum =
      (l.map fun i => stackFiniteLocallyFree_pullbackMap p (g i)).sum := by
  have h0 : stackFiniteLocallyFree_pullbackMap p (0 : D.carrier ⟶ D'.carrier) = 0 :=
    stackFiniteLocallyFree_pullbackMap_zero p
  have hadd (a b : D.carrier ⟶ D'.carrier) : stackFiniteLocallyFree_pullbackMap p (a + b) =
      stackFiniteLocallyFree_pullbackMap p a + stackFiniteLocallyFree_pullbackMap p b := by
    apply SheafOfModules.hom_ext
    rw [SheafOfModules.add_val, stackFiniteLocallyFree_pullbackMap_val,
      stackFiniteLocallyFree_pullbackMap_val, stackFiniteLocallyFree_pullbackMap_val,
      SheafOfModules.add_val]
    rfl
  induction l with
  | nil => exact h0
  | cons a l ih => rw [List.map_cons, List.sum_cons, hadd, ih, List.map_cons, List.sum_cons]

/-- A sum of twists of one bundle by the lines of the characters in a list. -/
theorem movingWeightBundle_const_eq {k : Type} [Field k] (X : AffineEquivariantDMStack k 1)
    {Z : StackInGroupoids.{0}}
    (p : StackInGroupoids.Hom (stackActionQuotient
      (TauCeti.SplitTorus.groupScheme k (ULift (Fin 1))) X.stack X.action).X Z)
    {Idx : Type*} (l : List Idx) (χ : Idx → (Fin 1 →₀ ℤ)) (E : StackFiniteLocallyFreeModule Z) :
    movingWeightBundle X p (l.map χ) (fun _ => E) =
      (l.map fun i => stackFiniteLocallyFree_tensor (stackFiniteLocallyFree_pullback p E)
        (stackFiniteLocallyFree_pullback (stackActionQuotientForget
            (TauCeti.SplitTorus.groupScheme k (ULift (Fin 1))) X.stack X.action).left
          (torusCharacterLine (splitTorusOverSpecIso k (ULift (Fin 1))).symm
            (Finsupp.embDomain (Equiv.ulift.symm.toEmbedding : Fin 1 ↪ ULift.{0} (Fin 1))
              (-χ i))))).foldr stackFiniteLocallyFree_biprod
        (stackFiniteLocallyFree_zero _) := by
  rw [movingWeightBundle_eq]
  let W (c : Fin 1 →₀ ℤ) := stackFiniteLocallyFree_tensor (stackFiniteLocallyFree_pullback p E)
    (stackFiniteLocallyFree_pullback (stackActionQuotientForget
        (TauCeti.SplitTorus.groupScheme k (ULift (Fin 1))) X.stack X.action).left
      (torusCharacterLine (splitTorusOverSpecIso k (ULift (Fin 1))).symm
        (Finsupp.embDomain (Equiv.ulift.symm.toEmbedding : Fin 1 ↪ ULift.{0} (Fin 1)) (-c))))
  have h : (l.map χ).attach.map (fun c => W c.val) = l.map fun i => W (χ i) :=
    (List.attach_map_val (l := l.map χ) (f := W)).trans List.map_map
  exact congrArg (fun m => List.foldr stackFiniteLocallyFree_biprod
    (stackFiniteLocallyFree_zero _) m) h

end HodgeAtoms
