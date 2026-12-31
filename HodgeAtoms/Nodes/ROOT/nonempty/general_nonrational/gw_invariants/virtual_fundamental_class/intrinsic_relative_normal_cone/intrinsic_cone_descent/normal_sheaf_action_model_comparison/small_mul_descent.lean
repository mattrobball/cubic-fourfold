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



public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.small_mul_fibre_law
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.small_mul_fibre_iso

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
/-- Total naturality implies fibre naturality when tested on arrows in each fibre. -/
abbrev normalSmallMulVerticalLaw : Prop := ∀
    (a : ∀ (z : N.toSchPseudofunctor.CoGrothendieck) (s t : Γ(z.base, ⊤)),
      M(z, s * t) ⟶ M(M(z, t), s))
    (_nat : normalSmallMulFibreLaw π b α a)
    (g : ∀ (T : Scheme.{0}) (s t : Γ(T, ⊤)) (z : N.toSchPseudofunctor.obj ⟨op T⟩),
      (A(T, s * t)).obj z ⟶ (A(T, s)).obj ((A(T, t)).obj z))
    (_hg : ∀ T s t z, (ι N.toSchPseudofunctor T).map (g T s t z) = a ⟨T, z⟩ s t)
    (T : Scheme.{0}) (s t : Γ(T, ⊤)) {x y : N.toSchPseudofunctor.obj ⟨op T⟩} (f : x ⟶ y),
    (A(T, s * t)).map f ≫ g T s t y = g T s t x ≫ (A(T, s)).map ((A(T, t)).map f)

set_option backward.isDefEq.respectTransparency false in
/-- Total naturality implies the multiplication restriction law when tested on cartesian arrows. -/
abbrev normalSmallMulPullbackLaw : Prop := ∀
    (a : ∀ (z : N.toSchPseudofunctor.CoGrothendieck) (s t : Γ(z.base, ⊤)),
      M(z, s * t) ⟶ M(M(z, t), s))
    (_nat : normalSmallMulFibreLaw π b α a)
    (g : ∀ (T : Scheme.{0}) (s t : Γ(T, ⊤)) (z : N.toSchPseudofunctor.obj ⟨op T⟩),
      (A(T, s * t)).obj z ⟶ (A(T, s)).obj ((A(T, t)).obj z))
    (_hg : ∀ T s t z, (ι N.toSchPseudofunctor T).map (g T s t z) = a ⟨T, z⟩ s t)
    {T R : Scheme.{0}} (f : R ⟶ T) (s t : Γ(T, ⊤)) (z : N.toSchPseudofunctor.obj ⟨op T⟩),
    let u := (N.toSchPseudofunctor.map f.op.toLoc).toFunctor
    let p := fun r : Γ(T, ⊤) => scalarActionPullbackAt π b α f r (scalarSectionRestrictionIso X N π b f r)
    g R (f.appTop s) (f.appTop t) (u.obj z) ≫ (A(R, f.appTop s)).map (p t z) ≫ p s ((A(T, t)).obj z) =
      eqToHom (congrArg (fun c => (A(R, c)).obj (u.obj z)) (map_mul f.appTop.hom s t).symm) ≫
        p (s * t) z ≫ u.map (g T s t z)

set_option backward.isDefEq.respectTransparency false in
/-- A natural total multiplication family with fibre representatives induces multiplication isomorphisms compatible with restriction. -/
abbrev normalSmallMulOnTests : Prop := ∀
    (a : ∀ (z : N.toSchPseudofunctor.CoGrothendieck) (s t : Γ(z.base, ⊤)),
      M(z, s * t) ⟶ M(M(z, t), s))
    (_hn : normalSmallMulFibreLaw π b α a)
    (g : ∀ (T : Scheme.{0}) (s t : Γ(T, ⊤)) (z : N.toSchPseudofunctor.obj ⟨op T⟩),
      (A(T, s * t)).obj z ⟶ (A(T, s)).obj ((A(T, t)).obj z))
    (_hg : ∀ T s t z, (ι N.toSchPseudofunctor T).map (g T s t z) = a ⟨T, z⟩ s t),
    ∃ i : ∀ (T : Scheme.{0}) (s t : Γ(T, ⊤)), A(T, s * t) ≅ A(T, t) ⋙ A(T, s),
      coherentMulRestrict X N π b α i
        (fun f s => scalarSectionRestrictionIso X N π b f s) ∧
      ∀ T s t z, (ι N.toSchPseudofunctor T).map ((i T s t).hom.app z) = a ⟨T, z⟩ s t

set_option backward.isDefEq.respectTransparency false in
/-- Vertical and cartesian naturality give a multiplication isomorphism on each test, compatible with restriction. -/
theorem normalSmallMulDescend (hv : normalSmallMulVerticalLaw π b α) (hr : normalSmallMulPullbackLaw π b α) : normalSmallMulOnTests π b α := by
  intro a hn g hg
  obtain ⟨i, hp, hi⟩ := normalSmallMulFibreIso π b α g
    (fun T s t {_ _} f => hv a hn g hg T s t f)
    (fun f s t z => hr a hn g hg f s t z)
  exact ⟨i, hp, fun T s t z => (congrArg (ι N.toSchPseudofunctor T).map (hi T s t z)).trans (hg T s t z)⟩



end HodgeAtoms.Stack
