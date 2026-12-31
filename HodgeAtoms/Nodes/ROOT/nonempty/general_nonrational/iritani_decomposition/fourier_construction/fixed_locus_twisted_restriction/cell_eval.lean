module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import TauCeti.AlgebraicGeometry.Stack.StackInGroupoids
public import Mathlib.AlgebraicGeometry.Limits
import HodgeAtoms.Nodes.change.«4dc3bda2fc2f17511ff14076».coproduct_stack_glue_objects
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
public import TauCeti.AlgebraicGeometry.Stack.Yoneda
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.coproduct_hom
public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u v

attribute [local instance] CategoryTheory.uliftCategory


open scoped Bicategory
set_option backward.isDefEq.respectTransparency false
/-- Evaluation of a modification after restriction along a scheme map
is the pullback of its evaluation, conjugated by pseudonaturality. -/
theorem bigJFixed_cell_eval (X : StackInGroupoids.{u}) {S T : Scheme.{u}} (i : T ⟶ S) :
    let E := (StackInGroupoids.yonedaEquiv S X).functor
    let D := (StackInGroupoids.yonedaEquiv T X).functor
    let R := (X.toSchPseudofunctor.map i.op.toLoc).toFunctor
    ∃ e : ∀ z : (schemeStack S).toSchPseudofunctor ⟶ X.toSchPseudofunctor,
      D.obj (schemeStackMap i ≫ z) ≅ R.obj (E.obj z),
    ∀ (x y : (schemeStack S).toSchPseudofunctor ⟶ X.toSchPseudofunctor) (f : x ⟶ y),
      D.map (X := schemeStackMap i ≫ x) (Y := schemeStackMap i ≫ y) (Bicategory.whiskerLeft (B := SchPseudofunctor.{u}) (schemeStackMap i) f) ≫ (e y).hom = (e x).hom ≫ R.map (E.map f) := by
  intro E D R
  rw [HodgeAtoms.schemeStackMap_def]
  let t := (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj S) (op S)).symm (𝟙 S)
  refine ⟨fun z => (Cat.Hom.toNatIso (z.naturality i.op.toLoc)).app t, ?_⟩
  intro x y f
  have h := f.as.naturality i.op.toLoc
  exact congrArg (fun w => w.toNatTrans.app t) h

end HodgeAtoms.Stack
