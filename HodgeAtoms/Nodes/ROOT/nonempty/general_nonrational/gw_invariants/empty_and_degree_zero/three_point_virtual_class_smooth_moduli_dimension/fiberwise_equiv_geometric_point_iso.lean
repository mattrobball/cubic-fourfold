module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.geometric_point
import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
import TauCeti.AlgebraicGeometry.Stack.Yoneda

/-! # Essential surjectivity of a fibrewise equivalence on geometric points

A morphism of stacks in groupoids whose app at every scheme is an equivalence of categories is
essentially surjective on geometric points: above a geometric point `y` of the target, over the
spectrum of the field of `y`, there is a point of the source, equipped with an isomorphism
relating the two. This is the existence half of the statement that a fibrewise equivalence of
stacks is an equivalence of the underlying 2-categories.
-/

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

set_option backward.isDefEq.respectTransparency false in
/-- A fibrewise equivalence of stacks is essentially surjective on geometric points: for a
fibrewise equivalence `e` of stacks in groupoids and a geometric point `y` of the target, there
is a morphism from the sch-pseudofunctor of `h_{Spec K}` (where `K = y.K` is the field of `y`) to
the sch-pseudofunctor of the source, and a (nonempty) isomorphism relating its composite with
`e` to the point `y`. -/
@[blueprint "fiberwise_equiv_geometric_point_iso"]
theorem fiberwise_equiv_geometric_point_iso {X Y : StackInGroupoids.{u}}
    (eF : StackInGroupoids.Hom X Y) (heF : StackInGroupoids.Hom.IsFiberwiseEquiv eF)
    (y : GeometricPoint Y) :
    ∃ (point : (schemeStack (Spec (CommRingCat.of y.K))).toSchPseudofunctor ⟶ X.toSchPseudofunctor),
      Nonempty (point ≫ eF ≅ y.point) := by
  have : ∀ a : LocallyDiscrete Scheme.{u}ᵒᵖ, (eF.app a).toFunctor.IsEquivalence := by
    intro a
    exact (StackInGroupoids.Hom.isFiberwiseEquiv_iff eF).mp heF a.as.unop
  let E := Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence eF
  let ypoint : (schemeStack (Spec (CommRingCat.of y.K))).toSchPseudofunctor ⟶ Y.toSchPseudofunctor := y.point
  have h1 := α_ ypoint E.inv eF
  have h2 := Bicategory.whiskerLeftIso ypoint E.counit
  have h3 := ρ_ ypoint
  exact ⟨ypoint ≫ E.inv, Nonempty.intro (h1.trans (h2.trans h3))⟩

end HodgeAtoms.Stack
