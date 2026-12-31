module

public meta import HodgeAtoms.Blueprint.Attr

public import Mathlib.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
public import Mathlib.CategoryTheory.Category.Cat
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory Bicategory
open scoped CategoryTheory.Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u v w u' v'

/-- The object component of the naturality isomorphism of a vertical composite of strong
transformations into `Cat` is the composite of the two component maps. -/
theorem vcomp_naturality_hom_app
    {B : Type u} [Bicategory.{w, v} B]
    {F G H : Pseudofunctor B Cat.{v', u'}}
    (η : F ⟶ G) (θ : G ⟶ H)
    {a b : B} (f : a ⟶ b) (x : ↑(F.obj a)) :
    (Cat.Hom.toNatIso ((Pseudofunctor.StrongTrans.vcomp η θ).naturality f)).hom.app x =
      (θ.app b).toFunctor.map ((Cat.Hom.toNatIso (η.naturality f)).hom.app x) ≫
        (Cat.Hom.toNatIso (θ.naturality f)).hom.app ((η.app a).toFunctor.obj x) := by
  rw [Cat.Hom.toNatIso_hom]
  letI : CategoryStruct (Pseudofunctor B Cat.{v', u'}) :=
    CategoryTheory.Pseudofunctor.StrongTrans.categoryStruct
  change (((η ≫ θ).naturality f).hom.toNatTrans.app x) = _
  exact CategoryTheory.Pseudofunctor.StrongTrans.comp_naturality_hom_app η θ f x

end HodgeAtoms.Stack
