module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.chart_slice_abelian_quotient_algebraic.universe_lift.api
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.chart_slice_abelian_quotient_algebraic.universe_lift.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.chart_slice_abelian_quotient_algebraic.universe_lift.equivalence.api

public section

open CategoryTheory Opposite

namespace HodgeAtoms.Stack

attribute [local instance] CategoryTheory.uliftCategory

/-- Forgetting a universe lift of objects and then applying an equivalence is an equivalence. -/
theorem uliftDownFunctor_comp_isEquivalence {D : Type 1} [Category.{1} D] {E : Type 2}
    [Category.{1} E] (F : D ⥤ E) [F.IsEquivalence] :
    ((ULift.downFunctor : ULift.{2} D ⥤ D) ⋙ F).IsEquivalence := by
  haveI : (ULift.downFunctor : ULift.{2} D ⥤ D).IsEquivalence :=
    (ULift.equivalence (C := D)).isEquivalence_inverse
  infer_instance

/-- The components of the universe lift comparison map are equivalences. -/
theorem csaUniverseLiftMap_app_isEquivalence {C : Type 1} [Category.{0} C]
    {J : GrothendieckTopology C} {A B : Sheaf J AddCommGrpCat.{0}} {d : A ⟶ B}
    (a : LocallyDiscrete Cᵒᵖ) :
    ((csaUniverseLiftMap (J := J) (d := d)).app a).toFunctor.IsEquivalence := by
  haveI := csaLiftQuotientFunctor_isEquivalence (J := J.over a.as.unop)
    (A := A.over a.as.unop) (B := B.over a.as.unop)
    (d := (J.overPullback AddCommGrpCat.{0} a.as.unop).map d)
  exact uliftDownFunctor_comp_isEquivalence (csaLiftQuotientFunctor (J := J.over a.as.unop)
      (A := A.over a.as.unop) (B := B.over a.as.unop)
      (d := (J.overPullback AddCommGrpCat.{0} a.as.unop).map d))

end HodgeAtoms.Stack
