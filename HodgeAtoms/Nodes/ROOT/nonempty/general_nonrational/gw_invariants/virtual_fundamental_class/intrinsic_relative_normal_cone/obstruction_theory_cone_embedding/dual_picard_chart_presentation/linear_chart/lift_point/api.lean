module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.trivial_quotient_atlas.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.chart_slice_abelian_quotient_algebraic.universe_lift.api
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.chart_slice_abelian_quotient_algebraic.universe_lift.api
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.chart_slice_abelian_quotient_algebraic.universe_lift
import HodgeAtoms.Nodes.Concepts.bf_cone_points_surjective_over_base.quotient_object_section_iso

public section
open CategoryTheory Opposite
open scoped Bicategory
namespace HodgeAtoms.Stack
universe u v w

set_option backward.isDefEq.respectTransparency false

/-- A point of the torsor above a prescribed section identifies the corresponding
trivial object with the given quotient object. -/
theorem chartTrivialIsoOfSection {C : Type u} [Category.{v} C]
    {J : GrothendieckTopology C} {A B : Sheaf J AddCommGrpCat.{w}} {d : A ⟶ B}
    {U : C} (x : sliceQuotientObjects J A B d U)
    (b : (B.over U).obj.obj (op (Over.mk (𝟙 U))))
    (p : x.torsor.sheaf.obj.obj (op (Over.mk (𝟙 U))))
    (h : x.toB (Over.mk (𝟙 U)) p = b) :
    Nonempty (trivialQuotientObject J A B d U b ≅ x) := by
  subst b
  exact quotientObject_nonempty_iso_of_trivialization x p
    ⟨Iso.refl _, trivialQuotientObject_toB J A B d U _⟩

attribute [local instance] CategoryTheory.uliftCategory

/-- The comparison to the quotient of the universe-lifted sheaves preserves the
trivial object at the lifted section. -/
theorem chartLiftTrivialSection {C : Type 1} [Category.{0} C]
    {J : GrothendieckTopology C} {A B : Sheaf J AddCommGrpCat.{0}} (d : A ⟶ B)
    (U : C) (b : (B.over U).obj.obj (op (Over.mk (𝟙 U)))) :
    let L := Stacks.Sheaves.UniverseLift.uliftSheafFunctor.{1} J
    Nonempty (trivialQuotientObject J (L.obj A) (L.obj B) (L.map d) U (ULift.up b) ≅
      ((csaUniverseLiftMap (d := d)).app ⟨op U⟩).toFunctor.obj
        (ULift.up (trivialQuotientObject J A B d U b))) := by
  intro L
  let W := Over.mk (𝟙 U)
  let p := abelianSheafToGrpSheafObjEquiv (A.over U) (op W) (Multiplicative.ofAdd 0)
  refine chartTrivialIsoOfSection _ _ (ULift.up p) ?_
  change ULift.up ((trivialQuotientObject J A B d U b).toB W p) = ULift.up b
  have hw : (Over.homMk W.hom (by simp) : W ⟶ Over.mk (𝟙 U)) = 𝟙 W := by
    apply Over.OverMorphism.ext
    rfl
  rw [trivialQuotientObject_toB J A B d U b W 0, hw, op_id, CategoryTheory.Functor.map_id,
    map_zero, zero_add]
  rfl
end HodgeAtoms.Stack
