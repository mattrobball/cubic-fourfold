module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.Algebra.BigOperators.Finsupp.Basic

public section
namespace HodgeAtoms

/-- Reading a coordinate from a polynomial family commutes with taking the coefficient. -/
theorem novikovLoopCoordinate {A H I : Type*} [CommRing A] [Ring H] [Module A H]
    [Fintype I] (φ : Module.Basis I A H) (f : Polynomial H) (j : I) (k : ℕ) :
    (f.support.sum fun n => ∑ i, Finsupp.single (i, n) (φ.repr (f.coeff n) i)) (j, k) =
      φ.repr (f.coeff k) j := by
  classical
  simp only [Finsupp.finsetSum_apply]
  rw [Finset.sum_eq_single k]
  · simp [Finsupp.single_apply]
  · intro n _ hn
    simp [Finsupp.single_apply, hn]
  · intro h
    simp [Polynomial.notMem_support_iff.mp h]

end HodgeAtoms
