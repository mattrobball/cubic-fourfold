module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Stack.Yoneda
public import Mathlib.AlgebraicGeometry.Limits
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Category

public section

open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- The point of `X` over a presenting scheme `A` obtained by evaluating the transport of a
chart map `v : h_V ⟶ X` along a presentation `e : V ≅ h_A` is the image under `v` of the
point of `V` corresponding to `e`. -/
@[blueprint "def.stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_slice_coproduct_chart_object_transport_eval"]
theorem chartTransport_yonedaEval {X : StackInGroupoids.{u}} {V : AlgSpace.{u}} {A : Scheme.{u}}
    (e : V ≅ AlgSpace.ofScheme.obj A)
    (v : Pseudofunctor.StrongTrans (Pseudofunctor.ofPresheaf.{u + 1} V.obj)
      X.toSchPseudofunctor) :
    Nonempty ((StackInGroupoids.yonedaEquiv A X).functor.obj
        (Pseudofunctor.StrongTrans.vcomp
          (CategoryTheory.Pseudofunctor.ofPresheafMap (P := yoneda.obj A) (Q := V.obj)
            e.inv.hom) v) ≅
      (v.app ⟨op A⟩).toFunctor.obj (ULift.up (Discrete.mk (e.inv.hom.app (op A) (𝟙 A))))) := by
  exact ⟨Iso.refl _⟩

end HodgeAtoms.Stack
