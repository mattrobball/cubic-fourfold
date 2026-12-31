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

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_quotient_stack_algebraic.slice_action_map_inclusion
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
    (w : N.toSchPseudofunctor ⟶ N.toSchPseudofunctor)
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
/-- Pulling a scalar along a vertical arrow induces the usual fibre map after transport. -/
theorem normalSmallVerticalArrowCast (T : Scheme.{0}) (s : Γ(T, ⊤))
    {x y : N.toSchPseudofunctor.obj ⟨op T⟩} (f : x ⟶ y)
    (h : ((ι N.toSchPseudofunctor T).map f).base.appTop s = s) :
    let I := ι N.toSchPseudofunctor T
    eqToHom (congrArg (fun a => M(I.obj x, a)) h.symm) ≫
      arrow(I.map f, s, I.obj x, I.obj y) = I.map ((A(T, s)).map f) := by
  exact (Category.id_comp _).trans (normalSmallVerticalArrow π b α T s f)

set_option backward.isDefEq.respectTransparency false in
/-- Total zero naturality on vertical arrows gives fibrewise naturality. -/
theorem normalSmallZeroVertical
    (o : ∀ z : N.toSchPseudofunctor.CoGrothendieck, M(z, 0) ⟶ CG(w).obj z)
    (nat : ∀ {x y : N.toSchPseudofunctor.CoGrothendieck} (f : x ⟶ y),
      (eqToHom (congrArg (fun a => M(x, a)) (map_zero f.base.appTop.hom).symm) ≫
        arrow(f, 0, x, y)) ≫ o y = o x ≫ CG(w).map f)
    (g : ∀ T : Scheme.{0}, ∀ z : N.toSchPseudofunctor.obj ⟨op T⟩,
      (A(T, 0)).obj z ⟶ ((w).app ⟨op T⟩).toFunctor.obj z)
    (hg : ∀ T z, (ι N.toSchPseudofunctor T).map (g T z) = o ⟨T, z⟩)
    (T : Scheme.{0}) {x y : N.toSchPseudofunctor.obj ⟨op T⟩} (f : x ⟶ y) :
    (A(T, 0)).map f ≫ g T y = g T x ≫ ((w).app ⟨op T⟩).toFunctor.map f := by
  apply (Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.ι_faithful (F := N.toSchPseudofunctor) T).map_injective
  have hn := nat ((ι N.toSchPseudofunctor T).map f)
  have hv := normalSmallVerticalArrowCast π b α T 0 f (map_zero ((ι N.toSchPseudofunctor T).map f).base.appTop.hom)
  let I := ι N.toSchPseudofunctor T
  refine (I.map_comp _ _).trans (Eq.trans ?_ (Eq.trans hn (Eq.trans ?_ (I.map_comp _ _).symm)))
  · exact congrArg₂ (fun p q => p ≫ q) hv.symm (hg T y)
  · exact congrArg₂ (fun p q => p ≫ q) (hg T x).symm (coGrothendieck_map_ι_map w T f)

end HodgeAtoms.Stack
