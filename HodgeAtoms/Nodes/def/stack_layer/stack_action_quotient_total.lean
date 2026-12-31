module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.homotopy_fixed_fiber
public import HodgeAtoms.Nodes.«def».chow.edidin_graham_mixed_quotient
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.category
import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.pullback_is_fppf_g_torsor
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Basic

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits Opposite AlgebraicGeometry
open CartesianMonoidalCategory MonoidalCategory
open scoped Bicategory MonObj

universe u

namespace HodgeAtoms.Stack

variable {S : Scheme.{u}} (G : Grp (Over S))

/-- On group-labelled arrows on `(Sch/S)ᵒᵖ`, the points of a `G`-scheme are
restricted along the base arrow and translated by its group label. -/
def schemeActionPoints (Q : Over S) [ModObj G.X Q] :
    Grothendieck (deloopedPresheaf (yonedaGrp.obj G)) ⥤ Type u where
  obj U := U.base.unop ⟶ Q
  map {X Y} f := ↾fun (q : X.base.unop ⟶ Q) =>
    (show Y.base.unop ⟶ G.X from f.fiber) • (f.base.unop ≫ q)
  map_id U := by
    apply ConcreteCategory.hom_ext
    intro q
    have h (X Y : SingleObj (U.base.unop ⟶ G.X)) (e : X = Y) :
        (eqToHom e : X ⟶ Y) = (1 : U.base.unop ⟶ G.X) := by
      subst e
      rfl
    change (show U.base.unop ⟶ G.X from Grothendieck.Hom.fiber (F := deloopedPresheaf (yonedaGrp.obj G)) (𝟙 U)) •
      ((Grothendieck.Hom.base (F := deloopedPresheaf (yonedaGrp.obj G)) (𝟙 U)).unop ≫ q) = q
    erw [Grothendieck.id_fiber, h, Grothendieck.id_base, unop_id, Category.id_comp, one_smul]
  map_comp {U V W} f g := by
    apply ConcreteCategory.hom_ext
    intro q
    have h (X Y : SingleObj (W.base.unop ⟶ G.X)) (e : X = Y) :
        (eqToHom e : X ⟶ Y) = (1 : W.base.unop ⟶ G.X) := by
      subst e
      rfl
    change (show W.base.unop ⟶ G.X from (f ≫ g).fiber) • ((f ≫ g).base.unop ≫ q) =
      (show W.base.unop ⟶ G.X from g.fiber) •
        (g.base.unop ≫ ((show V.base.unop ⟶ G.X from f.fiber) • (f.base.unop ≫ q)))
    erw [Grothendieck.comp_fiber, SingleObj.comp_as_mul, SingleObj.comp_as_mul, h]
    let a : V.base.unop ⟶ G.X := f.fiber
    let b : W.base.unop ⟶ G.X := g.fiber
    change (b * (g.base.unop ≫ a) * 1) •
        ((g.base.unop ≫ f.base.unop) ≫ q) =
      b • (g.base.unop ≫ (a • (f.base.unop ≫ q)))
    rw [mul_one, mul_smul, ModObj.comp_smul, Category.assoc]








section Torsors







end Torsors

end HodgeAtoms.Stack
