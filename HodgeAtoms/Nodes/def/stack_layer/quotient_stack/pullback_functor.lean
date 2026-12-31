module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.pullback_hom

@[expose] public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped MonObj Bicategory

universe u

namespace HodgeAtoms.Stack.QuotientStack

open HodgeAtoms.Stack

variable {S : Scheme.{u}}

/-- Restriction functor `[P/G](T) ⥤ [P/G](T')` along `T' → T`. -/
@[blueprint "def.stack_layer.quotient_stack.pullback_functor"]
def pullbackFunctor {G P T T' : Over S} [GrpObj G] [ModObj G P] (t : T' ⟶ T) :
    QuotientStackObj G P T ⥤ QuotientStackObj G P T' where
  obj := pullbackObj t
  map := pullbackHom t
  map_id x := QuotientStackHom.ext (by
    change pullback.map x.π t x.π t (𝟙 x.E) (𝟙 _) (𝟙 _) (by simp) (by simp) = 𝟙 _
    exact pullback.map_id)
  map_comp {x y z} f g := QuotientStackHom.ext (by
    change pullback.map x.π t z.π t (f.u ≫ g.u) (𝟙 _) (𝟙 _)
        (by simp [Category.assoc, g.overT, f.overT]) (by simp) =
      pullback.map x.π t y.π t f.u (𝟙 _) (𝟙 _)
        (by simpa using f.overT.symm) (by simp) ≫
      pullback.map y.π t z.π t g.u (𝟙 _) (𝟙 _)
        (by simpa using g.overT.symm) (by simp)
    simpa using (pullback.map_comp f.u g.u (𝟙 _) (𝟙 _) (𝟙 _) (𝟙 _)
      (by simpa using f.overT.symm) (by simp)
      (by simpa using g.overT.symm) (by simp)).symm)

end HodgeAtoms.Stack.QuotientStack
