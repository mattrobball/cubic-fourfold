module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct

public section

open CategoryTheory Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u v w z

open TauCeti.Stack.twoFiberProduct in
/-- The outer lift of the nested comparison has an identity structure cell on each object. -/
@[blueprint "nested_comparison_outer_cell"]
theorem nestedComparisonOuterCell
    {C : Type u} [Category.{v} C]
    {K W X H Y : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, max w z}}
    (i : W ⟶ X) (p : X ⟶ Y) (q : H ⟶ Y) (a : K ⟶ W) (b : K ⟶ H)
    (c : (a ≫ i) ≫ p ≅ b ≫ q)
    (s : LocallyDiscrete Cᵒᵖ) (k : K.obj s) :
    liftIso.{z, w, v, u} i (fst.{z, w} p q) a
      (lift.{z, w, v, u} p q (a ≫ i) b c)
      (liftCompFst.{z, w, v, u} p q (a ≫ i) b c).symm s k =
      Iso.refl ((i.app s).toFunctor.obj ((a.app s).toFunctor.obj k)) := by
  apply Iso.ext
  rw [liftIso_hom]
  change (Cat.Hom₂.toNatTrans (𝟙 ((a ≫ i).app s))).app k = 𝟙 _
  simp only [Cat.Hom.toNatTrans_id, NatTrans.id_app]

end HodgeAtoms.Stack
