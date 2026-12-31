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
/-- Total zero naturality on cartesian lifts gives compatibility with restriction. -/
theorem normalSmallZeroRestriction
    (o : ∀ z : N.toSchPseudofunctor.CoGrothendieck, M(z, 0) ⟶ CG(w).obj z)
    (nat : ∀ {x y : N.toSchPseudofunctor.CoGrothendieck} (f : x ⟶ y),
      (eqToHom (congrArg (fun a => M(x, a)) (map_zero f.base.appTop.hom).symm) ≫
        arrow(f, 0, x, y)) ≫ o y = o x ≫ CG(w).map f)
    (g : ∀ T : Scheme.{0}, ∀ z : N.toSchPseudofunctor.obj ⟨op T⟩,
      (A(T, 0)).obj z ⟶ ((w).app ⟨op T⟩).toFunctor.obj z)
    (hg : ∀ T z, (ι N.toSchPseudofunctor T).map (g T z) = o ⟨T, z⟩)
    {T R : Scheme.{0}} (f : R ⟶ T) (z : N.toSchPseudofunctor.obj ⟨op T⟩) :
    let x := (N.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj z
    eqToHom (congrArg (fun c => (A(R, c)).obj x) (map_zero f.appTop.hom).symm) ≫
      scalarActionPullbackAt π b α f 0 (scalarSectionRestrictionIso X N π b f 0) z ≫
        (N.toSchPseudofunctor.map f.op.toLoc).toFunctor.map (g T z) =
      g R x ≫ ((w).naturality f.op.toLoc).hom.toNatTrans.app z := by
  let x := (N.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj z
  let k := cartesianLift (F := N.toSchPseudofunctor) z f
  let p := scalarActionPullbackAt π b α f 0 (scalarSectionRestrictionIso X N π b f 0) z
  let e := congrArg (fun c => (A(R, c)).obj x) (map_zero f.appTop.hom).symm
  let a := (w.naturality f.op.toLoc).hom.toNatTrans.app z
  let l := cartesianLift (F := N.toSchPseudofunctor) ((w.app ⟨op T⟩).toFunctor.obj z) f
  have hw : CG(w).map k = (ι N.toSchPseudofunctor R).map a ≫ l := by
    unfold l
    rw [ι_map_comp_cartesianLift]
    refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl ?_
    change (w.app ⟨op R⟩).toFunctor.map (𝟙 x) ≫ a = a ≫ 𝟙 _
    rw [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
  have eq : (ι N.toSchPseudofunctor R).map (eqToHom e ≫ p ≫
      (N.toSchPseudofunctor.map f.op.toLoc).toFunctor.map (g T z)) ≫ l =
      (ι N.toSchPseudofunctor R).map (g R x ≫ a) ≫ l := by
    rw [← Category.assoc (eqToHom e), Functor.map_comp, Category.assoc]
    unfold l
    rw [← cartesianLift_comp_ι_map, hg, ← Category.assoc, Functor.map_comp _ (g R x),
      Category.assoc _ _ (cartesianLift _ f), hg, ← hw, Functor.map_comp,
      Category.assoc _ _ (cartesianLift _ f),
      eqToHom_map, ι_map_comp_cartesianLift]
    refine Eq.trans ?_ (nat k)
    refine congrArg (fun q => (eqToHom (congrArg (ι N.toSchPseudofunctor R).obj e) ≫ q) ≫ o ⟨T,z⟩) ?_
    refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl ?_
    change p = ((A(R, f.appTop 0)).map (𝟙 x) ≫ p) ≫ 𝟙 _
    rw [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
  unfold l at eq
  rw [ι_map_comp_cartesianLift, ι_map_comp_cartesianLift] at eq
  exact eq_of_heq (Pseudofunctor.CoGrothendieck.Hom.mk.inj eq).2

end HodgeAtoms.Stack
