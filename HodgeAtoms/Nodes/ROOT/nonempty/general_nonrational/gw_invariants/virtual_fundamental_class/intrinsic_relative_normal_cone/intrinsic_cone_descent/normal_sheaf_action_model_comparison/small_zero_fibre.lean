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

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.small_zero_vertical
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.small_zero_restriction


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
    (δ : X.toSchPseudofunctor ⟶ N.toSchPseudofunctor)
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
/-- Vertical total zero arrows descend to a natural zero isomorphism compatible with restriction. -/
theorem normalSmallZeroFibre
    (o : ∀ z : N.toSchPseudofunctor.CoGrothendieck, M(z, 0) ⟶ CG(π ≫ δ).obj z)
    (hb : ∀ z, (o z).base = 𝟙 z.base)
    (nat : ∀ {x y : N.toSchPseudofunctor.CoGrothendieck} (f : x ⟶ y),
      (eqToHom (congrArg (fun a => M(x, a)) (map_zero f.base.appTop.hom).symm) ≫
        arrow(f, 0, x, y)) ≫ o y = o x ≫ CG(π ≫ δ).map f) :
    ∃ i : ∀ T : Scheme.{0}, A(T, 0) ≅ ((π.app ⟨op T⟩).toFunctor ⋙ (δ.app ⟨op T⟩).toFunctor),
      coherentZeroRestrict X N π b δ α i
        (fun f s => scalarSectionRestrictionIso X N π b f s) ∧
      ∀ T z, (ι N.toSchPseudofunctor T).map ((i T).hom.app z) = o ⟨T, z⟩ := by
  have hf (T : Scheme.{0}) (z : N.toSchPseudofunctor.obj ⟨op T⟩) :
      ∃ g : (A(T, 0)).obj z ⟶ ((π.app ⟨op T⟩).toFunctor ⋙ (δ.app ⟨op T⟩).toFunctor).obj z,
        (ι N.toSchPseudofunctor T).map g = o ⟨T, z⟩ :=
    exists_ι_map_of_base_eq_id (o ⟨T, z⟩) (hb _)
  choose g hg using hf
  let i (T : Scheme.{0}) : A(T, 0) ≅ ((π.app ⟨op T⟩).toFunctor ⋙ (δ.app ⟨op T⟩).toFunctor) := by
    let _ := N.isGroupoid T
    exact NatIso.ofComponents (fun z => asIso (g T z)) (fun f => normalSmallZeroVertical π b (π ≫ δ) α o @nat g hg T f)
  exact ⟨i, fun f z => normalSmallZeroRestriction π b (π ≫ δ) α o @nat g hg f z, hg⟩

end HodgeAtoms.Stack
