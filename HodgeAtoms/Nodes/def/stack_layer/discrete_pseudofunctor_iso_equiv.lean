module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
public import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
public import TauCeti.CategoryTheory.Sites.Descent.Discrete

public section

open CategoryTheory Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe w' w v u

/-- The bicategorical equivalence between discrete pseudofunctors induced by an isomorphism of
presheaves of types. -/
@[blueprint "discrete_pseudofunctor_iso_equiv"]
def presheafIsoEquiv {C : Type u} [Category.{v} C] {P Q : Cᵒᵖ ⥤ Type w} (e : P ≅ Q) :
    Bicategory.Equivalence (Pseudofunctor.ofPresheaf.{w'} P)
      (Pseudofunctor.ofPresheaf.{w'} Q) :=
  Bicategory.Equivalence.mkOfAdjointifyCounit
    (f := Pseudofunctor.ofPresheafMap.{w'} e.hom)
    (g := Pseudofunctor.ofPresheafMap.{w'} e.inv)
    ((Pseudofunctor.ofPresheafMapId.{w'} P).symm ≪≫
      eqToIso (by rw [e.hom_inv_id]) ≪≫
      Pseudofunctor.ofPresheafMapComp.{w'} e.hom e.inv)
    ((Pseudofunctor.ofPresheafMapComp.{w'} e.inv e.hom).symm ≪≫
      eqToIso (by rw [e.inv_hom_id]) ≪≫
      Pseudofunctor.ofPresheafMapId.{w'} Q)

/-- The forward 1-morphism of `presheafIsoEquiv e` is the strong transformation induced by
`e.hom`. -/
theorem presheafIsoEquiv_hom {C : Type u} [Category.{v} C] {P Q : Cᵒᵖ ⥤ Type w} (e : P ≅ Q) :
    (presheafIsoEquiv.{w'} e).hom = Pseudofunctor.ofPresheafMap.{w'} e.hom := by
  rfl

/-- The inverse 1-morphism of `presheafIsoEquiv e` is the strong transformation induced by
`e.inv`. -/
theorem presheafIsoEquiv_inv {C : Type u} [Category.{v} C] {P Q : Cᵒᵖ ⥤ Type w} (e : P ≅ Q) :
    (presheafIsoEquiv.{w'} e).inv = Pseudofunctor.ofPresheafMap.{w'} e.inv := by
  rfl

end HodgeAtoms.Stack
