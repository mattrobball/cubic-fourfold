module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.frame_product
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.homological_degree_component.component_empty_case
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.homological_degree_component.component_frame_case
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.standard_projective_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.smooth_projective_grothendieck_projective_compatibility
import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.frame_connected
import HodgeAtoms.Nodes.change.«4dc3bda2fc2f17511ff14076».stack_empty_fibre_contractible
import HodgeAtoms.Nodes.«def».stack_layer.strong_trans_iso_of_map_iso
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.SmoothConnected
import TauCeti.AlgebraicGeometry.Group.Cartier

public import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion.api
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.base_change_comparison_closed_immersion.closed_immersion_fibrewise_fully_faithful
import StacksFrontier.CategoryTheory.FiberedCategory.CoGrothendieckMapEquivalence
import HodgeAtoms.Nodes.«def».chow.stack_deformation_base_change.centre_ideal
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.first_order.labelled_cancel
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.image_sieve_fibre
public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans MonObj
open Pseudofunctor.CoGrothendieck

namespace HodgeAtoms
open Stack

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
local notation "Base" => Spec (CommRingCat.of ℂ)

/-- The source of a total arrow into an image object belongs to the image up to a vertical isomorphism. -/
theorem qrrClosedRestriction {X Y : StackInGroupoids.{0}} (i : StackInGroupoids.Hom X Y)
    (x : X.toSchPseudofunctor.CoGrothendieck) (y : Y.toSchPseudofunctor.CoGrothendieck)
    (f : y ⟶ (map i).obj x) :
    ∃ (a : X.toSchPseudofunctor.CoGrothendieck) (e : (map i).obj a ≅ y),
      Nonempty (Arrow.mk f.base ≅ Arrow.mk (e.hom ≫ f).base) := by
  obtain ⟨a,⟨j⟩⟩ := (coGrothendieck_image_sieve i Y.isGroupoid ((map i).obj x) y.base
    f.base).mpr ⟨x,𝟙 _,f.base,Category.comp_id _⟩
  have := Y.isGroupoid y.base
  have : IsIso f.fiber := IsGroupoid.all_isIso _
  let e := (Pseudofunctor.CoGrothendieck.ι Y.toSchPseudofunctor y.base).mapIso (j ≪≫ (asIso f.fiber).symm)
  refine ⟨⟨y.base,a⟩,e,⟨eqToIso ?_⟩⟩
  change Arrow.mk f.base = Arrow.mk (𝟙 y.base ≫ f.base)
  rw [Category.id_comp]

end HodgeAtoms
