module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.scheme_point_etale_fiber_map_comp
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.CatCospanTransform
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.scheme_point_etale_fiber_map.api

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- The functor of lifts of a scheme-valued point to the étale objects of a stack. -/
@[blueprint "stack_etale_geometric_point_fiber"]
def geometricPointEtaleFiber {X : StackInGroupoids.{u}} {T : Scheme.{u}}
    (x : StackInGroupoids.Hom (schemeStack T) X) :
    AlgebraicSpaceEtaleObject X.toSchPseudofunctor ⥤ Type (u + 1) :=
  { obj := geometricPointEtaleFiberValue x
    map := fun {U V} f => ↾fun z => geometricPointEtaleFiberMap x f z
    map_id := by
      intro V
      apply ConcreteCategory.hom_ext
      rintro z
      exact geometricPointEtaleFiberMap_id x z
    map_comp := by
      intro U V W f g
      apply ConcreteCategory.hom_ext
      rintro z
      exact geometricPointEtaleFiberMap_comp x f g z }

theorem geometricPointEtaleFiber_eq_functor {X : StackInGroupoids.{u}} {T : Scheme.{u}}
    (x : StackInGroupoids.Hom (schemeStack T) X) :
    geometricPointEtaleFiber x =
      { obj := geometricPointEtaleFiberValue x
        map := fun {_ _} f => ↾fun z => geometricPointEtaleFiberMap x f z
        map_id := fun _ => ConcreteCategory.hom_ext _ _ (fun z => geometricPointEtaleFiberMap_id x z)
        map_comp := fun f g => ConcreteCategory.hom_ext _ _
          (fun z => geometricPointEtaleFiberMap_comp x f g z) } := by
  rfl

end HodgeAtoms.Stack
