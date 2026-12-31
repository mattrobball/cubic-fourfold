module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.small_sections
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.global_transport
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.global_unit_mul


import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.scheme_stack_arrows
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.map_comp_cartesianLift
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.effective_descent.cartesian_lift_comp_iota_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.scalar_action.composite_app
import StacksFrontier.AlgebraicGeometry.Spaces.Groupoids.QuotientStackSquares.FunctorialityComparisonFullness
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.small_vertical_arrow

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.small_unit_vertical
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.small_unit_restriction

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry
open scoped MonoidalCategory Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Cones
open Pseudofunctor.CoGrothendieck (ι cartesianLift)

namespace HodgeAtoms.Stack

set_option quotPrecheck false in
local notation "R(" B ")" =>
  (commRingSheafUniverseLift.{1, 0, 0, 1} (Scheme.bigStructureSheaf B)).obj
set_option quotPrecheck false in
local notation "CG(" a ")" => Pseudofunctor.CoGrothendieck.map a
set_option quotPrecheck false in
local notation "pr(" P ")" => Pseudofunctor.CoGrothendieck.forget P

variable {Base : Scheme.{0}} {X N : StackInGroupoids.{0}}
    (π : StackInGroupoids.Hom N X) (b : StackInGroupoids.Hom X (schemeStack Base))
    (α : actionDomain X N π b ⟶ N.toSchPseudofunctor)

set_option quotPrecheck false in
local notation "A(" T ", " s ")" =>
  (scalarSectionOnTest π b T s ⋙ (α.app ⟨op T⟩).toFunctor)


set_option quotPrecheck false in
local notation "M(" z ", " r ")" =>
  (⟨(z).base, (A((z).base, r)).obj (z).fiber⟩ : N.toSchPseudofunctor.CoGrothendieck)
set_option quotPrecheck false in
local notation "arrow(" f ", " r ", " x ", " y ")" =>
  (show M(x, (f).base.appTop r) ⟶ M(y, r) from
    ⟨(f).base, (A((x).base, (f).base.appTop r)).map (f).fiber ≫
      scalarActionPullbackAt π b α (f).base r
        (scalarSectionRestrictionIso X N π b (f).base r) (y).fiber⟩)

set_option backward.isDefEq.respectTransparency false in
/-- A natural vertical family of unit arrows descends to a fibrewise isomorphism
compatible with scalar restriction. -/
theorem normalSmallUnitFibre
    (u : ∀ z : N.toSchPseudofunctor.CoGrothendieck, z ⟶ M(z, 1))
    (hb : ∀ z, (u z).base = 𝟙 z.base)
    (nat : ∀ {x y : N.toSchPseudofunctor.CoGrothendieck} (f : x ⟶ y),
      f ≫ u y = u x ≫ eqToHom (congrArg (fun a => M(x, a)) (map_one f.base.appTop.hom).symm) ≫
        arrow(f, 1, x, y)) :
    ∃ i : ∀ T : Scheme.{0}, 𝟭 (N.toSchPseudofunctor.obj ⟨op T⟩) ≅ A(T, 1),
      coherentUnitRestrict X N π b α i
        (fun f s => scalarSectionRestrictionIso X N π b f s) ∧
      ∀ T z, (ι N.toSchPseudofunctor T).map ((i T).hom.app z) = u ⟨T, z⟩ := by
  have hf (T : Scheme.{0}) (z : N.toSchPseudofunctor.obj ⟨op T⟩) :
      ∃ g : z ⟶ (A(T, 1)).obj z, (ι N.toSchPseudofunctor T).map g = u ⟨T, z⟩ :=
    exists_ι_map_of_base_eq_id (u ⟨T, z⟩) (hb _)
  choose g hg using hf
  let i (T : Scheme.{0}) : 𝟭 (N.toSchPseudofunctor.obj ⟨op T⟩) ≅ A(T, 1) := by
    let _ := N.isGroupoid T
    exact NatIso.ofComponents (fun z => asIso (g T z)) (fun f => normalSmallUnitVertical π b α u @nat g hg T f)
  exact ⟨i, fun f z => normalSmallUnitRestriction π b α u @nat g hg f z, hg⟩

end HodgeAtoms.Stack
