module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.slice
public import Mathlib.CategoryTheory.Sites.Descent.DescentData
public noncomputable section

open CategoryTheory Limits AlgebraicGeometry

universe u t

namespace HodgeAtoms.Stack

variable {S : Scheme.{u}} {G P : Over S} [GrpObj G] [ModObj G P]
  {T : Over S} {I : Type t} {U : I → Over S} {f : ∀ i, U i ⟶ T}

/-- For a descent datum `D` of `[P/G]` along `f i : U i ⟶ T`, a point `e : X ⟶ E_i` and a map
`v : X ⟶ U j` with the same composite to `T`, the point `X ⟶ E_j` over `v` obtained from `e` by the
descent isomorphism over `X`. -/
@[blueprint "quotient_slice_descent_transport"]
def quotientSliceDescentTransport (D : (quotientSlice G P).DescentData f) {X : Over S} {i j : I}
    (e : X ⟶ (D.obj i).E) (v : X ⟶ U j) (h : (e ≫ (D.obj i).π) ≫ f i = v ≫ f j) :
    X ⟶ (D.obj j).E :=
  pullback.lift e (𝟙 X) (Category.id_comp _).symm ≫
    (D.hom (v ≫ f j) (e ≫ (D.obj i).π) v h rfl).u ≫ pullback.fst (D.obj j).π v

end HodgeAtoms.Stack
