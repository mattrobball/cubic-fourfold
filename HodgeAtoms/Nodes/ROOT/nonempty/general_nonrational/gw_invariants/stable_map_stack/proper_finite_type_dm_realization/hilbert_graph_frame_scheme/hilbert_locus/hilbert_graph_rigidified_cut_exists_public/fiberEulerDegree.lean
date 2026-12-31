module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.LineBundle.Degree
public import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Section
public import Mathlib.CategoryTheory.Yoneda
public import Mathlib.Algebra.Category.Ring.Topology
public import Mathlib.AlgebraicGeometry.Group.Affine
public import Mathlib.AlgebraicGeometry.QuasiAffine
public import Mathlib.AlgebraicTopology.SimplicialSet.Finite
public import Mathlib.Analysis.Normed.Order.Lattice
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Filtered
public import Mathlib.CategoryTheory.Limits.Shapes.Connected
public import Mathlib.Order.SuccPred.Int
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
public import TauCeti.CategoryTheory.ObjectProperty.FullSubcategory

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms.HilbertGraph

/-- The Euler-characteristic degree, over a field `K`, of the pullback of an invertible sheaf
`H` on `Y` to the fibre of `p : X ⟶ M` over `a : Spec K ⟶ M`, along `toY : X ⟶ Y`. -/
def fiberEulerDegree.{u} {X M Y : Scheme.{u}} (p : X ⟶ M) (toY : X ⟶ Y)
    (H : InvertibleSheaf Y) (K : Type u) [Field K]
    (a : Spec (.of K) ⟶ M) : ℤ :=
  let fiber := pullback p a
  letI : fiber.Over (Spec (.of K)) := ⟨pullback.snd p a⟩
  ((InvertibleSheaf.pullback (pullback.fst p a ≫ toY)).obj H).eulerDegree K





section General












end General


end HodgeAtoms.HilbertGraph
