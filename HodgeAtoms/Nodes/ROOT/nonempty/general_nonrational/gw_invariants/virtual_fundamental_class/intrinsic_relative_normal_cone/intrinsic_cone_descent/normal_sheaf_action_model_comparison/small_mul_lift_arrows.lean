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
/-- Scaling a cartesian lift gives the arrow represented by scalar pullback. -/
theorem normalSmallMulOuterArrow
    {T R : Scheme.{0}} (f : R ⟶ T) (r : Γ(T, ⊤))
    (z : N.toSchPseudofunctor.obj ⟨op T⟩) :
    Pseudofunctor.CoGrothendieck.Hom.mk
      (X := (⟨R, (A(R, f.appTop r)).obj
        (((N.toSchPseudofunctor.map f.op.toLoc).toFunctor).obj z)⟩ :
          N.toSchPseudofunctor.CoGrothendieck))
      (Y := (⟨T, (A(T, r)).obj z⟩ : N.toSchPseudofunctor.CoGrothendieck))
      f (scalarActionPullbackAt π b α f r
        (scalarSectionRestrictionIso X N π b f r) z) =
      arrow(cartesianLift (F := N.toSchPseudofunctor) z f, r,
        (⟨R, ((N.toSchPseudofunctor.map f.op.toLoc).toFunctor).obj z⟩ :
          N.toSchPseudofunctor.CoGrothendieck),
        (⟨T, z⟩ : N.toSchPseudofunctor.CoGrothendieck)) := by
  refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl ?_
  change scalarActionPullbackAt π b α f r (scalarSectionRestrictionIso X N π b f r) z =
    ((A(R, f.appTop r)).map
        (𝟙 (((N.toSchPseudofunctor.map f.op.toLoc).toFunctor).obj z)) ≫
      scalarActionPullbackAt π b α f r (scalarSectionRestrictionIso X N π b f r) z) ≫ 𝟙 _
  rw [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
/-- Two successive scalings of a cartesian lift factor through the fibre composite and a cartesian lift. -/
theorem normalSmallMulInnerArrow
    {T R : Scheme.{0}} (f : R ⟶ T) (s t : Γ(T, ⊤))
    (z : N.toSchPseudofunctor.obj ⟨op T⟩) :
    arrow(
        arrow(cartesianLift (F := N.toSchPseudofunctor) z f, t,
          (⟨R, ((N.toSchPseudofunctor.map f.op.toLoc).toFunctor).obj z⟩ :
            N.toSchPseudofunctor.CoGrothendieck),
          (⟨T, z⟩ : N.toSchPseudofunctor.CoGrothendieck)),
        s,
        M((⟨R, ((N.toSchPseudofunctor.map f.op.toLoc).toFunctor).obj z⟩ :
            N.toSchPseudofunctor.CoGrothendieck),
          (cartesianLift (F := N.toSchPseudofunctor) z f).base.appTop t),
        M((⟨T, z⟩ : N.toSchPseudofunctor.CoGrothendieck), t)) =
      (ι N.toSchPseudofunctor R).map
        ((A(R, f.appTop s)).map
            (scalarActionPullbackAt π b α f t (scalarSectionRestrictionIso X N π b f t) z) ≫
          scalarActionPullbackAt π b α f s (scalarSectionRestrictionIso X N π b f s)
            ((A(T, t)).obj z)) ≫
        cartesianLift (F := N.toSchPseudofunctor)
          ((A(T, s)).obj ((A(T, t)).obj z)) f := by
  rw [ι_map_comp_cartesianLift]
  refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl ?_
  change (A(R, f.appTop s)).map
      ((A(R, f.appTop t)).map
          (𝟙 (((N.toSchPseudofunctor.map f.op.toLoc).toFunctor).obj z)) ≫
        scalarActionPullbackAt π b α f t (scalarSectionRestrictionIso X N π b f t) z) ≫
      scalarActionPullbackAt π b α f s (scalarSectionRestrictionIso X N π b f s)
        ((A(T, t)).obj z) =
    ((A(R, f.appTop s)).map
        (scalarActionPullbackAt π b α f t (scalarSectionRestrictionIso X N π b f t) z) ≫
      scalarActionPullbackAt π b α f s (scalarSectionRestrictionIso X N π b f s)
        ((A(T, t)).obj z)) ≫ 𝟙 _
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id,
    CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
/-- The product scalar pullback followed by the restricted fibre map represents the transported total composite. -/
theorem normalSmallMulRestrictionCore
    {T R : Scheme.{0}}
    (g : ∀ (T : Scheme.{0}) (s t : Γ(T, ⊤)) (z : N.toSchPseudofunctor.obj ⟨op T⟩),
      (A(T, s * t)).obj z ⟶ (A(T, s)).obj ((A(T, t)).obj z))
    (f : R ⟶ T) (s t : Γ(T, ⊤)) (z : N.toSchPseudofunctor.obj ⟨op T⟩) :
    (ι N.toSchPseudofunctor R).map
        (eqToHom (congrArg
            (fun c => (A(R, c)).obj
              (((N.toSchPseudofunctor.map f.op.toLoc).toFunctor).obj z))
            (map_mul f.appTop.hom s t).symm) ≫
          scalarActionPullbackAt π b α f (s * t)
            (scalarSectionRestrictionIso X N π b f (s * t)) z ≫
          ((N.toSchPseudofunctor.map f.op.toLoc).toFunctor).map (g T s t z)) ≫
        cartesianLift (F := N.toSchPseudofunctor)
          ((A(T, s)).obj ((A(T, t)).obj z)) f =
      (eqToHom (congrArg
          (fun r => M((⟨R, ((N.toSchPseudofunctor.map f.op.toLoc).toFunctor).obj z⟩ :
            N.toSchPseudofunctor.CoGrothendieck), r))
          (map_mul f.appTop.hom s t).symm) ≫
        arrow(cartesianLift (F := N.toSchPseudofunctor) z f, s * t,
          (⟨R, ((N.toSchPseudofunctor.map f.op.toLoc).toFunctor).obj z⟩ :
            N.toSchPseudofunctor.CoGrothendieck),
          (⟨T, z⟩ : N.toSchPseudofunctor.CoGrothendieck))) ≫
        (ι N.toSchPseudofunctor T).map (g T s t z) := by
  let p := fun r : Γ(T, ⊤) =>
    scalarActionPullbackAt π b α f r (scalarSectionRestrictionIso X N π b f r)
  let x := ((N.toSchPseudofunctor.map f.op.toLoc).toFunctor).obj z
  let k := cartesianLift (F := N.toSchPseudofunctor) z f
  let l := cartesianLift (F := N.toSchPseudofunctor)
    ((A(T, s)).obj ((A(T, t)).obj z)) f
  let emul := congrArg (fun c => (A(R, c)).obj x) (map_mul f.appTop.hom s t).symm
  change (ι N.toSchPseudofunctor R).map
        (eqToHom emul ≫ p (s * t) z ≫
          ((N.toSchPseudofunctor.map f.op.toLoc).toFunctor).map (g T s t z)) ≫ l =
      (eqToHom (congrArg
          (fun r => M((⟨R, x⟩ : N.toSchPseudofunctor.CoGrothendieck), r))
          (map_mul f.appTop.hom s t).symm) ≫
        arrow(k, s * t, (⟨R, x⟩ : N.toSchPseudofunctor.CoGrothendieck),
          (⟨T, z⟩ : N.toSchPseudofunctor.CoGrothendieck))) ≫
        (ι N.toSchPseudofunctor T).map (g T s t z)
  have hcart : cartesianLift (F := N.toSchPseudofunctor) ((A(T, s * t)).obj z) f ≫
      (ι N.toSchPseudofunctor T).map (g T s t z) =
      (ι N.toSchPseudofunctor R).map
        (((N.toSchPseudofunctor.map f.op.toLoc).toFunctor).map (g T s t z)) ≫
        cartesianLift (F := N.toSchPseudofunctor)
          ((A(T, s)).obj ((A(T, t)).obj z)) f := by
    exact cartesianLift_comp_ι_map (G := N.toSchPseudofunctor) f (g T s t z)
  unfold l
  have hleft : (ι N.toSchPseudofunctor R).map
        (eqToHom emul ≫ p (s * t) z ≫
          ((N.toSchPseudofunctor.map f.op.toLoc).toFunctor).map (g T s t z)) ≫
        cartesianLift (F := N.toSchPseudofunctor)
          ((A(T, s)).obj ((A(T, t)).obj z)) f =
      (ι N.toSchPseudofunctor R).map (eqToHom emul ≫ p (s * t) z) ≫
        (cartesianLift (F := N.toSchPseudofunctor) ((A(T, s * t)).obj z) f ≫
          (ι N.toSchPseudofunctor T).map (g T s t z)) := by
    rw [← Category.assoc (eqToHom emul), CategoryTheory.Functor.map_comp,
      Category.assoc, ← hcart]
  rw [hleft, ← Category.assoc]
  have hcore : (ι N.toSchPseudofunctor R).map (eqToHom emul ≫ p (s * t) z) ≫
        cartesianLift (F := N.toSchPseudofunctor) ((A(T, s * t)).obj z) f =
      eqToHom (congrArg
          (fun r => M((⟨R, x⟩ : N.toSchPseudofunctor.CoGrothendieck), r))
          (map_mul f.appTop.hom s t).symm) ≫
        arrow(k, s * t, (⟨R, x⟩ : N.toSchPseudofunctor.CoGrothendieck),
          (⟨T, z⟩ : N.toSchPseudofunctor.CoGrothendieck)) := by
    rw [CategoryTheory.Functor.map_comp, Category.assoc, eqToHom_map,
      ι_map_comp_cartesianLift]
    rw [normalSmallMulOuterArrow (π := π) (b := b) (α := α)
      (f := f) (r := s * t) (z := z)]
  rw [hcore]

set_option backward.isDefEq.respectTransparency false in
/-- Postcomposing included fibre arrows with a cartesian lift reflects equality. -/
theorem normalSmallMulLiftCancel
    {T R : Scheme.{0}} (f : R ⟶ T)
    {a : N.toSchPseudofunctor.obj ⟨op R⟩}
    {y : N.toSchPseudofunctor.obj ⟨op T⟩}
    {u₁ u₂ : a ⟶ ((N.toSchPseudofunctor.map f.op.toLoc).toFunctor).obj y}
    (h : (ι N.toSchPseudofunctor R).map u₁ ≫
          cartesianLift (F := N.toSchPseudofunctor) y f =
        (ι N.toSchPseudofunctor R).map u₂ ≫
          cartesianLift (F := N.toSchPseudofunctor) y f) :
    u₁ = u₂ := by
  rw [ι_map_comp_cartesianLift, ι_map_comp_cartesianLift] at h
  exact eq_of_heq (Pseudofunctor.CoGrothendieck.Hom.mk.inj h).2

end HodgeAtoms.Stack
