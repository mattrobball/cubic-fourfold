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


set_option backward.isDefEq.respectTransparency false in

/-- Natural component maps respecting restriction give the multiplication isomorphisms in the groupoid fibres. -/
theorem normalSmallMulFibreIso
    (g : ∀ (T : Scheme.{0}) (s t : Γ(T, ⊤)) (z : N.toSchPseudofunctor.obj ⟨op T⟩),
      (A(T, s * t)).obj z ⟶ (A(T, s)).obj ((A(T, t)).obj z))
    (hv : ∀ (T : Scheme.{0}) (s t : Γ(T, ⊤)) {x y : N.toSchPseudofunctor.obj ⟨op T⟩} (f : x ⟶ y),
    (A(T, s * t)).map f ≫ g T s t y = g T s t x ≫ (A(T, s)).map ((A(T, t)).map f))
    (hr : ∀ {T R : Scheme.{0}} (f : R ⟶ T) (s t : Γ(T, ⊤)) (z : N.toSchPseudofunctor.obj ⟨op T⟩),
    let u := (N.toSchPseudofunctor.map f.op.toLoc).toFunctor
    let p := fun r : Γ(T, ⊤) => scalarActionPullbackAt π b α f r (scalarSectionRestrictionIso X N π b f r)
    g R (f.appTop s) (f.appTop t) (u.obj z) ≫ (A(R, f.appTop s)).map (p t z) ≫ p s ((A(T, t)).obj z) =
      eqToHom (congrArg (fun c => (A(R, c)).obj (u.obj z)) (map_mul f.appTop.hom s t).symm) ≫
        p (s * t) z ≫ u.map (g T s t z)) :
    ∃ i : ∀ (T : Scheme.{0}) (s t : Γ(T, ⊤)), A(T, s * t) ≅ A(T, t) ⋙ A(T, s),
      coherentMulRestrict X N π b α i
        (fun f s => scalarSectionRestrictionIso X N π b f s) ∧
      ∀ T s t z, (i T s t).hom.app z = g T s t z := by
  let i (T : Scheme.{0}) (s t : Γ(T, ⊤)) : A(T, s * t) ≅ A(T, t) ⋙ A(T, s) := by
    let _ := N.isGroupoid T
    exact NatIso.ofComponents (fun z => asIso (g T s t z)) (fun f => hv T s t f)
  exact ⟨i, fun f s t z => hr f s t z, fun _ _ _ _ => rfl⟩


end HodgeAtoms.Stack
