module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.pullback_is_fppf_g_torsor
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_total

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits Opposite AlgebraicGeometry
open CartesianMonoidalCategory MonoidalCategory
open scoped Bicategory MonObj

universe u

namespace HodgeAtoms.Stack

variable {S : Scheme.{u}} (G : Grp (Over S))


/-- An equivariant morphism of schemes acts by postcomposition on the labelled point functors. -/
def schemeActionPointsMap {Q R : Mod (Over S) G.X} (a : Q ⟶ R) :
    schemeActionPoints G Q.X ⟶ schemeActionPoints G R.X where
  app U := ↾fun (q : U.base.unop ⟶ Q.X) => q ≫ a.hom
  naturality {U V} f := by
    apply ConcreteCategory.hom_ext
    intro q
    change U.base.unop ⟶ Q.X at q
    let g : V.base.unop ⟶ G.X := f.fiber
    change (g • (f.base.unop ≫ q)) ≫ a.hom = g • (f.base.unop ≫ q ≫ a.hom)
    simpa only [Category.assoc] using
      IsModHom.map_smul a.hom g (f.base.unop ≫ q)







section Torsors







end Torsors

end HodgeAtoms.Stack
