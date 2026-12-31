module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Order.Hom.Basic
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import HodgeConjecture.Definitions.AlgebraicGeometry.ComplexPoint.Basic
public import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.singular_cohomology_gring

public noncomputable section

open AlgebraicGeometry
open scoped Classical

namespace HodgeAtoms

set_option autoImplicit false

/-- The constant polynomial-valued input series at zero (the `v` passed to the raw
Fourier sum with constant basis input `b j`), in the basis across
`o : Fin (Fintype.card K) ≃o K`: the `a`-coordinate of its `n`-th coefficient is `1`
exactly when `l = 0`, `m = 0`, `n = 0` and `o a = j`, and `0` otherwise. -/
theorem firstFiber_constantInput
    {K Λ : Type} [Fintype K] [LinearOrder K] [AddCommGroup Λ]
    (Y : SmoothProjectiveComplexVariety)
    (b : Module.Basis K ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (o : Fin (Fintype.card K) ≃o K)
    (j : K) (a : Fin (Fintype.card K)) (l : Λ × ℤ) (m : K →₀ ℕ) (n : ℕ) :
    (b.reindex o.symm.toEquiv).repr
        ((if l = 0 ∧ m = 0 then Polynomial.C (b j) else 0).coeff n) a =
      if l = 0 ∧ m = 0 ∧ n = 0 ∧ o a = j then (1 : ℂ) else 0 := by
  classical
  by_cases h : l = 0 ∧ m = 0
  · rw [ite_eq_left h, Polynomial.coeff_C]
    by_cases hn : n = 0
    · subst hn
      rw [ite_eq_left rfl, Module.Basis.repr_reindex_apply, Module.Basis.repr_self,
        Finsupp.single_apply]
      have this : ((o.symm.toEquiv).symm a) = o a := by
        simp [OrderIso.toEquiv_symm]
      rw [this]
      by_cases ha : o a = j
      · rw [ite_eq_left ha.symm, ite_eq_left ⟨h.1, h.2, rfl, ha⟩]
      · rw [ite_eq_right fun hc => ha hc.symm, ite_eq_right fun hc => ha hc.2.2.2]
    · rw [ite_eq_right hn, map_zero]
      exact (ite_eq_right fun hc => hn hc.2.2.1).symm
  · rw [ite_eq_right h, Polynomial.coeff_zero, map_zero]
    exact (ite_eq_right fun hc => h ⟨hc.1, hc.2.1⟩).symm

end HodgeAtoms
