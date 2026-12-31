module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.scheme_point_etale_fiber_value
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.CatCospanTransform
import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms.Stack

attribute [local instance] CategoryTheory.uliftCategory

/-- The map on categorical-pullback fibers induced by a morphism of étale charts. -/
@[blueprint "stack_etale_scheme_point_fiber_map"]
def geometricPointEtaleFiberMap {X : StackInGroupoids.{u}} {T : Scheme.{u}}
    (x : StackInGroupoids.Hom (schemeStack T) X)
    {U V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor} (f : U ⟶ V) :
    geometricPointEtaleFiberValue x U → geometricPointEtaleFiberValue x V :=
  let rightMap :=
    ((HodgeAtoms.Stack.ofPresheafHom (EtaleSiteHom.φ f).hom).app
      ⟨op T⟩).toFunctor
  let η := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp (EtaleSiteHom.iso f) ⟨op T⟩)
  let S := (CategoryTheory.Limits.CategoricalPullback.toCatCommSqOver _ _
    (geometricPointEtaleFiberValue x U)).obj (𝟭 (geometricPointEtaleFiberValue x U))
  let pullbackMap : geometricPointEtaleFiberValue x U ⥤ geometricPointEtaleFiberValue x V :=
    (CategoryTheory.Limits.CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback
      _ _ _).obj
        (((CategoryTheory.Limits.CategoricalPullback.CatCommSqOver.transform _).obj (by exact
          { left := 𝟭 (Discrete Unit)
            base := 𝟭 _
            right := rightMap
            squareLeft := CategoryTheory.CatCommSq.vId _
            squareRight := ⟨Functor.rightUnitor _ ≪≫ η⟩ })).obj S)
  pullbackMap.obj

end HodgeAtoms.Stack
