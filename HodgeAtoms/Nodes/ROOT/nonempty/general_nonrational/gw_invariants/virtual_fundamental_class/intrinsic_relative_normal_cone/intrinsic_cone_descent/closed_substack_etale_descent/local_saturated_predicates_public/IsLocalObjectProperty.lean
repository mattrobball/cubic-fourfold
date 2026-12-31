module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Bicategory.Functor.Cat.ObjectProperty
public import Mathlib.CategoryTheory.Sites.Descent.IsStack

/-!
# Local saturated predicates on a stack

For a pseudofunctor `F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat` and a property of objects
`P : F.ObjectProperty`, we say `P` is `J`-local if an object whose pullbacks along a
covering sieve all satisfy `P` satisfies `P`. The local closure `P^loc` is the property
of having a covering sieve on which all pullbacks satisfy `P`.
-/

@[expose] public section

universe v' u' v u

open CategoryTheory Bicategory Opposite

namespace HodgeAtoms.SmoothArtin

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
  {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}}

/-- `P` is `J`-local: for every `T`, every `x ∈ F(T)` and every covering sieve `R ∈ J(T)`,
if `P (f^* x)` holds for every arrow `f : T' ⟶ T` in `R`, then `P x` holds. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.local_saturated_predicates.is_local"]
def IsLocalObjectProperty (P : F.ObjectProperty) : Prop :=
  ∀ ⦃T : C⦄ (x : F.obj ⟨op T⟩) (R : Sieve T), R ∈ J T →
    (∀ ⦃T' : C⦄ (f : T' ⟶ T), R f → P.prop ⟨op T'⟩ ((F.map f.op.toLoc).toFunctor.obj x)) →
      P.prop ⟨op T⟩ x




end HodgeAtoms.SmoothArtin
