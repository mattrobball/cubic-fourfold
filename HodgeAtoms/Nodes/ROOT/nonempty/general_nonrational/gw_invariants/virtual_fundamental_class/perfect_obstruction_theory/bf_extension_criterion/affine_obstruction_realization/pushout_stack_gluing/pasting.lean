module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Bicategory.Grothendieck
public import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.pushout_stack_gluing.fiber_comparison

open CategoryTheory Opposite
open scoped Bicategory Pseudofunctor.StrongTrans
open CategoryTheory.Pseudofunctor.CoGrothendieck
namespace HodgeAtoms.Stack

universe u v w z

public section

variable {C : Type u} [Category.{v} C]
  {D E F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w,z}}

set_option backward.isDefEq.respectTransparency false in
/-- Passing a modification through the first leg of a pair of total arrows. -/
theorem mapTotalFiber_triangle (p : D ⟶ E) (q : E ⟶ F) (r : D ⟶ F)
    (e : r ⟶ p ≫ q)
    {x y : D.CoGrothendieck} {t : E.CoGrothendieck}
    (f : x ⟶ y) (b : (map p).obj y ⟶ t) :
    ((map r).map f).fiber ≫
      (F.map f.base.op.toLoc).toFunctor.map
        ((e.as.app ⟨op y.base⟩).toNatTrans.app y.fiber ≫ ((map q).map b).fiber) ≫
      (F.mapComp b.base.op.toLoc f.base.op.toLoc).inv.toNatTrans.app
        ((q.app ⟨op t.base⟩).toFunctor.obj t.fiber) =
    (e.as.app ⟨op x.base⟩).toNatTrans.app x.fiber ≫
      ((map q).map ((map p).map f ≫ b)).fiber := by
  rw [mapTotalFiber_paste, CategoryTheory.Functor.map_comp_assoc, ← Category.assoc, ← mapTotalFiber_naturality e f,
    Category.assoc]

/-- Postcomposing a leg by a map between glued objects commutes with pulling
back and applying the pseudofunctor composition comparison. -/
theorem sectionLeg_naturality (F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w,z})
    {X Z P : C} (f : X ⟶ Z) (b : Z ⟶ P)
    {x : F.obj ⟨op X⟩} {z : F.obj ⟨op Z⟩} {t t' : F.obj ⟨op P⟩}
    (l : x ⟶ (F.map f.op.toLoc).toFunctor.obj z)
    (r : z ⟶ (F.map b.op.toLoc).toFunctor.obj t) (k : t ⟶ t') :
    l ≫ (F.map f.op.toLoc).toFunctor.map (r ≫ (F.map b.op.toLoc).toFunctor.map k) ≫
      (Cat.Hom.toNatIso (F.mapComp b.op.toLoc f.op.toLoc)).inv.app t' =
    (l ≫ (F.map f.op.toLoc).toFunctor.map r ≫
      (Cat.Hom.toNatIso (F.mapComp b.op.toLoc f.op.toLoc)).inv.app t) ≫
        (F.map (f ≫ b).op.toLoc).toFunctor.map k := by
  erw [CategoryTheory.Functor.map_comp_assoc, Category.assoc, Category.assoc]
  exact congrArg (fun w => l ≫ (F.map f.op.toLoc).toFunctor.map r ≫ w)
    ((Cat.Hom.toNatIso (F.mapComp b.op.toLoc f.op.toLoc)).inv.naturality k)

end
end HodgeAtoms.Stack
