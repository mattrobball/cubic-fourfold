module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.Algebra.Algebra.Rat
public section
open scoped TensorProduct
namespace HodgeAtoms.Stack

/-- Extend a commuting square of additive maps to the rationals when its intermediate
groups are identified by transport along an equality of indices. -/
theorem baseChange_commutes_cast {A B C : Type} [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup C] (D : ℤ → Type) [∀ i, AddCommGroup (D i)] {i j : ℤ}
    (h : i = j) (f : A →+ B) (g : B →+ C) (r : A →+ D i) (s : D j →+ C)
    (comm : ∀ a b, HEq b (r a) → g (f a) = s b) (w : ℚ ⊗[ℤ] A) :
    g.toIntLinearMap.baseChange ℚ (f.toIntLinearMap.baseChange ℚ w) =
      s.toIntLinearMap.baseChange ℚ (cast (congrArg (fun k => ℚ ⊗[ℤ] D k) h)
        (r.toIntLinearMap.baseChange ℚ w)) := by
  subst j
  simp only [cast_eq]
  induction w using TensorProduct.inductionOn with
  | tmul q a =>
    simp only [LinearMap.baseChange_tmul, AddMonoidHom.coe_toIntLinearMap, comm a (r a) HEq.rfl]
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

end HodgeAtoms.Stack
