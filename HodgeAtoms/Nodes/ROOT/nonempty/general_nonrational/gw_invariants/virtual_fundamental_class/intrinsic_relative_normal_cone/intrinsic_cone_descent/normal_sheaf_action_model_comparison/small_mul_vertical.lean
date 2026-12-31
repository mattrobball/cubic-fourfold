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



public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.small_mul_descent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.small_mul_fibre_law

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.small_mul_replace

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
/-- Scaling an arrow equal to an included fibre map agrees after transport with scaling in the fibre. -/
theorem normalSmallMulVerticalCast (T : Scheme.{0}) (s : Γ(T, ⊤))
    {x y : N.toSchPseudofunctor.obj ⟨op T⟩} (f : x ⟶ y)
    (q : (ι N.toSchPseudofunctor T).obj x ⟶ (ι N.toSchPseudofunctor T).obj y)
    (hq : q = (ι N.toSchPseudofunctor T).map f) (hs : q.base.appTop s = s) :
    let I := ι N.toSchPseudofunctor T
    eqToHom (congrArg (fun a => M(I.obj x, a)) hs.symm) ≫
      arrow(q, s, I.obj x, I.obj y) = I.map ((A(T, s)).map f) := by
  subst q
  exact normalSmallVerticalArrowCast π b α T s f hs

set_option backward.isDefEq.respectTransparency false in
/-- Two successive scalar actions on an included arrow give the included twice-scaled map. -/
theorem normalSmallMulVerticalTwice
    (T : Scheme.{0}) (s t : Γ(T, ⊤)) {x y : N.toSchPseudofunctor.obj ⟨op T⟩} (f : x ⟶ y) :
    arrow(arrow((ι N.toSchPseudofunctor T).map f, t,
        (ι N.toSchPseudofunctor T).obj x, (ι N.toSchPseudofunctor T).obj y), s,
        M((ι N.toSchPseudofunctor T).obj x, t), M((ι N.toSchPseudofunctor T).obj y, t)) =
      (ι N.toSchPseudofunctor T).map ((A(T, s)).map ((A(T, t)).map f)) := by
  exact (Category.id_comp _).symm.trans
    (normalSmallMulVerticalCast π b α T s ((A(T, t)).map f) _
      (normalSmallVerticalArrow π b α T t f) rfl)

set_option backward.isDefEq.respectTransparency false in
theorem normalSmallMulVertical : normalSmallMulVerticalLaw π b α := by
  intro a nat g hg T s t x y f
  apply (Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.ι_faithful
    (F := N.toSchPseudofunctor) T).map_injective
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
  exact normalSmallMulReplace π b α a nat ((ι N.toSchPseudofunctor T).map f) s t
    ((Category.id_comp _).trans (normalSmallVerticalArrow π b α T (s * t) f))
    (hg T s t y) (hg T s t x) (normalSmallMulVerticalTwice π b α T s t f)

end HodgeAtoms.Stack
