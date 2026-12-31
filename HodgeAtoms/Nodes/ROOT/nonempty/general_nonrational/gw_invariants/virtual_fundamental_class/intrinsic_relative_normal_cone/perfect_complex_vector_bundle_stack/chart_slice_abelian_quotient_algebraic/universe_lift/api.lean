module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_pseudofunctor_public.abelianQuotientStack
public import StacksFrontier.CategoryTheory.Sites.UniverseLiftInjective
public import HodgeAtoms.Nodes.«def».stack_layer.cat_object_universe_lift
public import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift
import Mathlib.CategoryTheory.Sites.Over
import Mathlib.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
import Mathlib.CategoryTheory.Bicategory.LocallyDiscrete
import Mathlib.Algebra.Category.Grp.Ulift
import Mathlib.CategoryTheory.Types.Basic
import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Abelian.Basic
import TauCeti.CategoryTheory.Sites.CofinalSmallCovers
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift.catULift_map_api
public import HodgeAtoms.Nodes.«def».stack_layer.pseudofunctor_shrink_homs
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.chart_slice_abelian_quotient_algebraic.universe_lift
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.chart_slice_abelian_quotient_algebraic.universe_lift

public section

open CategoryTheory Opposite
open scoped Pseudofunctor.StrongTrans Bicategory

namespace HodgeAtoms.Stack

universe l v u w

attribute [local instance] CategoryTheory.uliftCategory

set_option backward.isDefEq.respectTransparency false in
/-- The universe lift comparison map from the universe-lifted abelian quotient stack to the
abelian quotient stack of the universe-lifted sheaves. -/
noncomputable def csaUniverseLiftMap {C : Type 1} [Category.{0} C] {J : GrothendieckTopology C}
    {A B : Sheaf J AddCommGrpCat.{0}} {d : A ⟶ B} :
    (abelianQuotientStack J A B d).comp catObjectULift.{2, 1, 1} ⟶
      abelianQuotientStack J
        ((Stacks.Sheaves.UniverseLift.uliftSheafFunctor.{1} J).obj A)
        ((Stacks.Sheaves.UniverseLift.uliftSheafFunctor.{1} J).obj B)
        ((Stacks.Sheaves.UniverseLift.uliftSheafFunctor.{1} J).map d) := by
  let A' := (Stacks.Sheaves.UniverseLift.uliftSheafFunctor.{1} J).obj A
  let B' := (Stacks.Sheaves.UniverseLift.uliftSheafFunctor.{1} J).obj B
  let d' := (Stacks.Sheaves.UniverseLift.uliftSheafFunctor.{1} J).map d
  let app : ∀ a : LocallyDiscrete Cᵒᵖ,
      ((abelianQuotientStack J A B d).comp catObjectULift.{2, 1, 1}).obj a ⟶
        (abelianQuotientStack J A' B' d').obj a :=
    fun a => (ULift.downFunctor ⋙
      csaLiftQuotientFunctor (J := J.over a.as.unop)
        (A := A.over a.as.unop) (B := B.over a.as.unop)
        (d := (J.overPullback AddCommGrpCat.{0} a.as.unop).map d)).toCatHom
  refine
    { app := app
      naturality := fun {a b} f => Cat.Hom.isoMk
        (NatIso.ofComponents (fun x => eqToIso (by dsimp only [app]; rfl)) (by
          intro x y g
          dsimp only [app]
          apply QuotientIso.ext
          apply Iso.ext
          apply Sheaf.Torsor.hom_ext
          rfl))
      naturality_naturality := by
        intro a b f g η
        obtain rfl := LocallyDiscrete.eq_of_hom η
        obtain rfl : η = 𝟙 f := Subsingleton.elim _ _
        apply Cat.Hom₂.ext
        ext x
        apply QuotientIso.ext
        apply Iso.ext
        apply Sheaf.Torsor.hom_ext
        dsimp only [app]
        rfl
      naturality_id := by
        intro a
        apply Cat.Hom₂.ext
        ext x
        apply QuotientIso.ext
        apply Iso.ext
        apply Sheaf.Torsor.hom_ext
        dsimp only [app]
        rfl
      naturality_comp := by
        intro a b c f g
        apply Cat.Hom₂.ext
        ext x
        apply QuotientIso.ext
        apply Iso.ext
        apply Sheaf.Torsor.hom_ext
        dsimp only [app]
        rfl }

end HodgeAtoms.Stack
