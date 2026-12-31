module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Stack.Basic
public import TauCeti.CategoryTheory.Sites.Descent.Discrete
public import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
public import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo

public section

set_option autoImplicit false

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- For pseudofunctors `F` and `G` on schemes in universe `u` and an equality `h : F = G`, the
bicategory equivalence from `F` to `G` obtained by transport along `h`. -/
@[blueprint "HodgeAtoms.Stack.eqToBicatEquivU"]
noncomputable def eqToBicatEquivU {F G : SchPseudofunctor.{u}} (h : F = G) :
    Bicategory.Equivalence F G :=
  h ▸ Bicategory.Equivalence.mkOfAdjointifyCounit (λ_ (𝟙 F)).symm (λ_ (𝟙 F))

/-- For presheaves of sets `P` and `Q` on schemes in universe `u`, an equality `h : P = Q`, a
scheme `S` and an element `u` of `P` at `S`, the forward functor of the transport bicategory
equivalence applied to `u` is the element obtained by transporting `u` along `eqToHom h`. -/
@[blueprint "HodgeAtoms.Stack.eqToBicatEquivU_apply"]
lemma eqToBicatEquivU_apply {P Q : Scheme.{u}ᵒᵖ ⥤ Type u} (h : P = Q)
    (S : Scheme.{u}) (u : P.obj (op S)) :
    ((eqToBicatEquivU (congrArg CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} h)).hom.app
      ⟨op S⟩).toFunctor.obj ⟨⟨u⟩⟩ = ⟨⟨(eqToHom h).app (op S) u⟩⟩ := by
  subst h
  rfl

end HodgeAtoms.Stack
