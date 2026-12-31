module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
public import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.child1
public import Mathlib.CategoryTheory.Category.Quiv
public import Mathlib.CategoryTheory.FiberedCategory.Grothendieck
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.CatCospanTransform

@[expose] public noncomputable section

open CategoryTheory Bicategory Opposite Limits
open scoped Pseudofunctor.StrongTrans
open Pseudofunctor.CoGrothendieck (ι forget cartesianLift)

universe vc uc w

namespace HodgeAtoms.Stack

variable {C : Type uc} [Category.{vc} C]
  (R : Cᵒᵖ ⥤ CommRingCat.{w})
  (X : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{w, w + 1})

set_option backward.isDefEq.respectTransparency false in
/-- The projection of the scalar product pseudofunctor onto its category-valued factor. -/
@[blueprint "scalar_product_projection"]
def scalarProdSnd : scalarProdPseudofunctor R X ⟶ X where
  app T :=
    (CategoryTheory.Prod.snd (Discrete (R.obj T.as)) (X.obj T)).toCatHom
  naturality {a b} f := Cat.Hom.isoMk.{w,w+1}
    (NatIso.ofComponents
      (fun x => Iso.refl ((X.map f).toFunctor.obj x.2))
      (by
        intro x y k
        change (X.map f).toFunctor.map k.2 ≫ 𝟙 _ = 𝟙 _ ≫ (X.map f).toFunctor.map k.2
        simp))
  naturality_naturality {a b f g} θ := by
    obtain rfl : f = g := LocallyDiscrete.eq_of_hom θ
    obtain rfl : θ = 𝟙 _ := Subsingleton.elim _ _
    simp
  naturality_id a := by
    apply Cat.Hom₂.ext
    ext x
    simp [scalarProdPseudofunctor]
    exact Category.id_comp _
  naturality_comp f g := by
    apply Cat.Hom₂.ext
    ext x
    simp [scalarProdPseudofunctor]
    change 𝟙 _ ≫ (X.mapComp f g).hom.toNatTrans.app x.2 =
      (X.mapComp f g).hom.toNatTrans.app x.2 ≫ 𝟙 _ ≫
        (X.map g).toFunctor.map (𝟙 ((X.map f).toFunctor.obj x.2))
    simp only [Category.id_comp, (X.map g).toFunctor.map_id]
    exact (Category.comp_id _).symm

end HodgeAtoms.Stack
