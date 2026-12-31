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



import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.small_mul_lift_arrows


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

/-- The product scalar action followed by the target component represents the given arrow. -/
abbrev normalSmallMulLeftPath
    {x y : N.toSchPseudofunctor.CoGrothendieck} (f : x ⟶ y) (s t : Γ(y.base, ⊤))
    (q : M(y, s * t) ⟶ M(M(y, t), s))
    (w : M(x, f.base.appTop s * f.base.appTop t) ⟶ M(M(y, t), s)) : Prop :=
  w = (eqToHom (congrArg (fun c => M(x, c)) (map_mul f.base.appTop.hom s t).symm) ≫
    arrow(f, s * t, x, y)) ≫ q

set_option backward.isDefEq.respectTransparency false in
/-- The iterated scalar action on an arrow is represented by the given morphism. -/
abbrev normalSmallMulRightPath
    {x y : N.toSchPseudofunctor.CoGrothendieck} (f : x ⟶ y) (s t : Γ(y.base, ⊤))
    (u : M(M(x, f.base.appTop t), f.base.appTop s) ⟶ M(M(y, t), s)) : Prop :=
  arrow(arrow(f, t, x, y), s, M(x, f.base.appTop t), M(y, t)) = u

set_option backward.isDefEq.respectTransparency false in
/-- The total square identifies any two composites represented by its paths after substituting the fibre maps and double action. -/
theorem normalSmallMulNatSimple
    (a : ∀ (z : N.toSchPseudofunctor.CoGrothendieck) (s t : Γ(z.base, ⊤)), M(z, s * t) ⟶ M(M(z, t), s))
    (hn : normalSmallMulFibreLaw π b α a)
    {x y : N.toSchPseudofunctor.CoGrothendieck} (f : x ⟶ y) (s t : Γ(y.base, ⊤))
    {w : M(x, f.base.appTop s * f.base.appTop t) ⟶ M(M(y, t), s)}
    {q : M(y, s * t) ⟶ M(M(y, t), s)}
    {r : M(x, f.base.appTop s * f.base.appTop t) ⟶ M(M(x, f.base.appTop t), f.base.appTop s)}
    {u : M(M(x, f.base.appTop t), f.base.appTop s) ⟶ M(M(y, t), s)}
    (hw : normalSmallMulLeftPath π b α f s t q w)
    (hq : q = a y s t)
    (hr : r = a x (f.base.appTop s) (f.base.appTop t))
    (hu : normalSmallMulRightPath π b α f s t u) :
    r ≫ u = w := by
  unfold normalSmallMulLeftPath at hw
  unfold normalSmallMulRightPath at hu
  subst q r u w
  exact (hn f s t).symm

set_option backward.isDefEq.respectTransparency false in
/-- The lifted square with the source component separated from the double scalar action. -/
abbrev normalSmallMulLiftSquare
    (g : ∀ (T : Scheme.{0}) (s t : Γ(T, ⊤)) (z : N.toSchPseudofunctor.obj ⟨op T⟩),
      (A(T, s * t)).obj z ⟶ (A(T, s)).obj ((A(T, t)).obj z))
    {T R : Scheme.{0}} (f : R ⟶ T) (s t : Γ(T, ⊤))
    (z : N.toSchPseudofunctor.obj ⟨op T⟩) : Prop :=
    (ι N.toSchPseudofunctor R).map
        (g R (f.appTop s) (f.appTop t)
            (((N.toSchPseudofunctor.map f.op.toLoc).toFunctor).obj z)) ≫
        (ι N.toSchPseudofunctor R).map
          ((A(R, f.appTop s)).map
              (scalarActionPullbackAt π b α f t (scalarSectionRestrictionIso X N π b f t) z) ≫
            scalarActionPullbackAt π b α f s (scalarSectionRestrictionIso X N π b f s)
              ((A(T, t)).obj z)) ≫
        cartesianLift (F := N.toSchPseudofunctor)
          ((A(T, s)).obj ((A(T, t)).obj z)) f =
      (ι N.toSchPseudofunctor R).map
        (eqToHom (congrArg
            (fun c => (A(R, c)).obj
              (((N.toSchPseudofunctor.map f.op.toLoc).toFunctor).obj z))
            (map_mul f.appTop.hom s t).symm) ≫
          scalarActionPullbackAt π b α f (s * t)
            (scalarSectionRestrictionIso X N π b f (s * t)) z ≫
          ((N.toSchPseudofunctor.map f.op.toLoc).toFunctor).map (g T s t z)) ≫
        cartesianLift (F := N.toSchPseudofunctor)
          ((A(T, s)).obj ((A(T, t)).obj z)) f

set_option backward.isDefEq.respectTransparency false in

/-- The included product restriction composite realizes the product path on a cartesian lift. -/
theorem normalSmallMulLiftLeft
    (g : ∀ (T : Scheme.{0}) (s t : Γ(T, ⊤)) (z : N.toSchPseudofunctor.obj ⟨op T⟩),
      (A(T, s * t)).obj z ⟶ (A(T, s)).obj ((A(T, t)).obj z))
    {T R : Scheme.{0}} (f : R ⟶ T) (s t : Γ(T, ⊤))
    (z : N.toSchPseudofunctor.obj ⟨op T⟩) :
    normalSmallMulLeftPath π b α
      (x := ⟨R, ((N.toSchPseudofunctor.map f.op.toLoc).toFunctor).obj z⟩)
      (y := ⟨T, z⟩) (cartesianLift (F := N.toSchPseudofunctor) z f) s t
      ((ι N.toSchPseudofunctor T).map (g T s t z))
      ((ι N.toSchPseudofunctor R).map
        (eqToHom (congrArg
            (fun c => (A(R, c)).obj
              (((N.toSchPseudofunctor.map f.op.toLoc).toFunctor).obj z))
            (map_mul f.appTop.hom s t).symm) ≫
          scalarActionPullbackAt π b α f (s * t)
            (scalarSectionRestrictionIso X N π b f (s * t)) z ≫
          ((N.toSchPseudofunctor.map f.op.toLoc).toFunctor).map (g T s t z)) ≫
        cartesianLift (F := N.toSchPseudofunctor)
          ((A(T, s)).obj ((A(T, t)).obj z)) f) :=
  normalSmallMulRestrictionCore π b α g f s t z

set_option backward.isDefEq.respectTransparency false in

/-- The iterated restriction followed by a cartesian lift realizes the double scalar action. -/
theorem normalSmallMulLiftRight
    {T R : Scheme.{0}} (f : R ⟶ T) (s t : Γ(T, ⊤))
    (z : N.toSchPseudofunctor.obj ⟨op T⟩) :
    normalSmallMulRightPath π b α
      (x := ⟨R, ((N.toSchPseudofunctor.map f.op.toLoc).toFunctor).obj z⟩)
      (y := ⟨T, z⟩) (cartesianLift (F := N.toSchPseudofunctor) z f) s t
      ((ι N.toSchPseudofunctor R).map
          ((A(R, f.appTop s)).map
              (scalarActionPullbackAt π b α f t (scalarSectionRestrictionIso X N π b f t) z) ≫
            scalarActionPullbackAt π b α f s (scalarSectionRestrictionIso X N π b f s)
              ((A(T, t)).obj z)) ≫
        cartesianLift (F := N.toSchPseudofunctor)
          ((A(T, s)).obj ((A(T, t)).obj z)) f) :=
  normalSmallMulInnerArrow π b α f s t z

set_option backward.isDefEq.respectTransparency false in
/-- The two multiplication restriction composites agree after fibre inclusion and postcomposition with the cartesian lift. -/
theorem normalSmallMulRestrictionMapped
    (a : ∀ (z : N.toSchPseudofunctor.CoGrothendieck) (s t : Γ(z.base, ⊤)),
      M(z, s * t) ⟶ M(M(z, t), s))
    (nat : normalSmallMulFibreLaw π b α a)
    (g : ∀ (T : Scheme.{0}) (s t : Γ(T, ⊤)) (z : N.toSchPseudofunctor.obj ⟨op T⟩),
      (A(T, s * t)).obj z ⟶ (A(T, s)).obj ((A(T, t)).obj z))
    (hg : ∀ T s t z, (ι N.toSchPseudofunctor T).map (g T s t z) = a ⟨T, z⟩ s t)
    {T R : Scheme.{0}} (f : R ⟶ T) (s t : Γ(T, ⊤))
    (z : N.toSchPseudofunctor.obj ⟨op T⟩) :
    normalSmallMulLiftSquare π b α g f s t z := by
  exact normalSmallMulNatSimple π b α a nat
    (x := ⟨R, ((N.toSchPseudofunctor.map f.op.toLoc).toFunctor).obj z⟩)
    (y := ⟨T, z⟩)
    (cartesianLift (F := N.toSchPseudofunctor) z f) s t
    (normalSmallMulLiftLeft π b α g f s t z)
    (hg T s t z)
    (hg R (f.appTop s) (f.appTop t) (((N.toSchPseudofunctor.map f.op.toLoc).toFunctor).obj z))
    (normalSmallMulLiftRight π b α f s t z)

end HodgeAtoms.Stack
