module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.cone_presentation_partition
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.smallEtaleHasDerivedCategory
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.representable_flat_induces_ringed_topos_flat
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_pullback_flat
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.derived_pullback_structures
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.well_nigh_affine_coarse_among_spaces_local_factorization
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.representable_open_immersion.api.iff

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] smallEtaleHasDerivedCategory

variable {S : Scheme.{u}} {X : StackOver S} {ι : Type}

/-- The open-immersion predicate in the presentation form used by the general
property-transfer lemma. -/
theorem pot_piece_openImmersionPresentation
    {Y Z : StackInGroupoids.{u}} (j : StackInGroupoids.Hom Y Z)
    (hj : representableOpenImmersion Z.toSchPseudofunctor Y.toSchPseudofunctor j) :
    IsRepresentableWith
      (fun Y T (r : Y ⟶ yoneda.obj T) =>
        ∃ (W : Scheme.{u}) (e : yoneda.obj W ≅ Y) (p : W ⟶ T),
          e.hom ≫ r = yoneda.map p ∧ AlgebraicGeometry.IsOpenImmersion p) j := by
  have h := (representableOpenImmersion_iff (X := Z.toSchPseudofunctor)
    (Y := Y.toSchPseudofunctor) j).1 hj
  refine ⟨h.1, h.2.1, fun T t => ?_⟩
  obtain ⟨R, W, e, he⟩ := h.2.2 T t
  exact ⟨R, W, e.symm, yoneda.preimage (e.inv ≫ R.toBase),
    by rw [Iso.symm_hom, yoneda.map_preimage], he⟩

end HodgeAtoms.Stack
