module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.slice
public import Mathlib.CategoryTheory.Sites.Descent.DescentData
public noncomputable section

open CategoryTheory Limits AlgebraicGeometry

universe u t

namespace HodgeAtoms.Stack

variable {S : Scheme.{u}} {G P : Over S} [GrpObj G] [ModObj G P]

/-- For a descent datum `D` of `[P/G]` along `f i : U i ⟶ T` with total spaces `E_i`, and
`U_ij = U_i ×_T U_j`, the transition map `E_i ×_{U_i} U_ij ⟶ E_j ×_{U_j} U_ji`: the descent
isomorphism onto `E_j ×_{U_j} U_ij` (fibre product along the second projection) followed by the
canonical isomorphism given by the identity of `E_j` and the swap `U_ij ≅ U_ji`. -/
@[blueprint "quotient_slice_descent_transition"]
def quotientSliceDescentTransition {T : Over S} {I : Type t} {U : I → Over S} {f : ∀ i, U i ⟶ T}
    (D : (quotientSlice G P).DescentData f) (i j : I) :
    pullback (D.obj i).π (pullback.fst (f i) (f j)) ⟶
      pullback (D.obj j).π (pullback.fst (f j) (f i)) :=
  (D.hom (pullback.fst (f i) (f j) ≫ f i) (pullback.fst (f i) (f j)) (pullback.snd (f i) (f j))
      rfl pullback.condition.symm).u ≫
    pullback.map (D.obj j).π (pullback.snd (f i) (f j)) (D.obj j).π (pullback.fst (f j) (f i))
      (𝟙 _) (pullbackSymmetry (f i) (f j)).hom (𝟙 _) (by simp) (by simp)

end HodgeAtoms.Stack
