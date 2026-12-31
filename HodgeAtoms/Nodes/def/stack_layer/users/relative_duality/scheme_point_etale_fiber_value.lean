module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry

universe u

namespace HodgeAtoms.Stack

attribute [local instance] CategoryTheory.uliftCategory

/-- The categorical-pullback fiber of a scheme-valued point over an étale chart. -/
@[blueprint "stack_etale_scheme_point_fiber_value"]
abbrev geometricPointEtaleFiberValue {X : StackInGroupoids.{u}} {T : Scheme.{u}}
    (x : StackInGroupoids.Hom (schemeStack T) X)
    (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) : Type (u + 1) :=
  let T' : Scheme.{u}ᵒᵖ := op T
  let x₀ := (x.app ⟨T'⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T)))
  let D := Discrete Unit
  let F : D ⥤ X.toSchPseudofunctor.obj ⟨T'⟩ := (CategoryTheory.Functor.const D).obj x₀
  let E := (V.v.app ⟨T'⟩).toFunctor
  CategoryTheory.Limits.CategoricalPullback F E

end HodgeAtoms.Stack
