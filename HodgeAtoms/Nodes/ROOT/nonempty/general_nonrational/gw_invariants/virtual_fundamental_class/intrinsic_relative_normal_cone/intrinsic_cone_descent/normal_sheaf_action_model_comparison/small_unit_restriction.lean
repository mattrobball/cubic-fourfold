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
/-- Total unit naturality on cartesian lifts implies the restriction equation for the fibre components. -/
theorem normalSmallUnitRestriction
    (u : ∀ z : N.toSchPseudofunctor.CoGrothendieck, z ⟶ M(z, 1))
    (nat : ∀ {x y : N.toSchPseudofunctor.CoGrothendieck} (f : x ⟶ y),
      f ≫ u y = u x ≫ eqToHom (congrArg (fun a => M(x, a)) (map_one f.base.appTop.hom).symm) ≫
        arrow(f, 1, x, y))
    (g : ∀ T : Scheme.{0}, ∀ z : N.toSchPseudofunctor.obj ⟨op T⟩, z ⟶ (A(T, 1)).obj z)
    (hg : ∀ T z, (ι N.toSchPseudofunctor T).map (g T z) = u ⟨T, z⟩)
    {T R : Scheme.{0}} (f : R ⟶ T) (z : N.toSchPseudofunctor.obj ⟨op T⟩) :
    let x := (N.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj z
    g R x ≫ eqToHom (congrArg (fun c => (A(R, c)).obj x) (map_one f.appTop.hom).symm) ≫
      scalarActionPullbackAt π b α f 1 (scalarSectionRestrictionIso X N π b f 1) z =
        (N.toSchPseudofunctor.map f.op.toLoc).toFunctor.map (g T z) := by
    let x := (N.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj z
    let k := cartesianLift (F := N.toSchPseudofunctor) z f
    have hn := nat k
    let p := scalarActionPullbackAt π b α f 1 (scalarSectionRestrictionIso X N π b f 1) z
    let e := congrArg (fun c => (A(R, c)).obj x) (map_one f.appTop.hom).symm
    have eq : (ι N.toSchPseudofunctor R).map (g R x ≫ eqToHom e ≫ p) ≫ cartesianLift ((A(T, 1)).obj z) f =
        (ι N.toSchPseudofunctor R).map ((N.toSchPseudofunctor.map f.op.toLoc).toFunctor.map (g T z)) ≫
          cartesianLift ((A(T, 1)).obj z) f := by
      rw [← cartesianLift_comp_ι_map, hg, Functor.map_comp, Category.assoc, hg,
        Functor.map_comp, Category.assoc, eqToHom_map, ι_map_comp_cartesianLift]
      refine Eq.trans ?_ hn.symm
      refine congrArg (fun q => u ⟨R, x⟩ ≫ eqToHom (congrArg (ι N.toSchPseudofunctor R).obj e) ≫ q) ?_
      refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl ?_
      change p = ((A(R, f.appTop 1)).map (𝟙 x) ≫ p) ≫ 𝟙 _
      rw [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
    rw [ι_map_comp_cartesianLift, ι_map_comp_cartesianLift] at eq
    exact eq_of_heq (Pseudofunctor.CoGrothendieck.Hom.mk.inj eq).2

end HodgeAtoms.Stack
