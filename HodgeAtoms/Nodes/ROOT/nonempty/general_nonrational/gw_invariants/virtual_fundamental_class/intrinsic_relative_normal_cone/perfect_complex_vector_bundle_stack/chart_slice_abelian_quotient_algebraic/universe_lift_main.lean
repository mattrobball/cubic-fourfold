module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_pseudofunctor_public.abelianQuotientStack
public import StacksFrontier.CategoryTheory.Sites.UniverseLiftInjective
public import HodgeAtoms.Nodes.«def».stack_layer.pseudofunctor_shrink_homs
public import HodgeAtoms.Nodes.«def».stack_layer.cat_object_universe_lift
public import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift
import Mathlib.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
import Mathlib.CategoryTheory.Bicategory.LocallyDiscrete
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.chart_slice_abelian_quotient_algebraic.universe_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.chart_slice_abelian_quotient_algebraic.universe_lift.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.chart_slice_abelian_quotient_algebraic.universe_lift.component.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.chart_slice_abelian_quotient_algebraic.shrink_lift_comparison

public section

open CategoryTheory Opposite
open scoped Pseudofunctor.StrongTrans Bicategory

namespace HodgeAtoms.Stack

universe l v u w

attribute [local instance] CategoryTheory.uliftCategory

/-- The universe-lifted abelian quotient stack is equivalent to the lift of the
hom-shrunken small abelian quotient stack, with equivalent components. -/
theorem csa_universeLift {C : Type 1} [Category.{0} C] {J : GrothendieckTopology C}
    {A B : Sheaf J AddCommGrpCat.{0}} (d : A ⟶ B)
    [∀ U : LocallyDiscrete Cᵒᵖ,
      LocallySmall.{0} ((abelianQuotientStack J A B d).obj U)] :
    ∃ η : ((Pseudofunctor.shrinkHoms.{0} (abelianQuotientStack J A B d)).comp
          catObjectULift.{2, 0, 1}).comp catULift.{1, 0, 2} ⟶
        abelianQuotientStack J
          ((Stacks.Sheaves.UniverseLift.uliftSheafFunctor.{1} J).obj A)
          ((Stacks.Sheaves.UniverseLift.uliftSheafFunctor.{1} J).obj B)
          ((Stacks.Sheaves.UniverseLift.uliftSheafFunctor.{1} J).map d),
      ∀ U : C, (η.app ⟨op U⟩).toFunctor.IsEquivalence := by
  obtain ⟨σ, hσ⟩ := exists_shrinkLift_comparison (abelianQuotientStack J A B d)
  refine ⟨σ ≫ csaUniverseLiftMap (d := d), fun U => ?_⟩
  haveI := hσ ⟨op U⟩
  haveI := csaUniverseLiftMap_app_isEquivalence (J := J) (d := d) ⟨op U⟩
  exact Functor.isEquivalence_trans (σ.app ⟨op U⟩).toFunctor
    ((csaUniverseLiftMap (J := J) (d := d)).app ⟨op U⟩).toFunctor

end HodgeAtoms.Stack
