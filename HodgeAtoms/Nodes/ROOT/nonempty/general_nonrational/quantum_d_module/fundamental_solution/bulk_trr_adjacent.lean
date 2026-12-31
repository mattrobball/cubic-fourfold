module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.actual_genus_zero_givental_cone.complex_descendant_correlator
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.actual_genus_zero_givental_cone.complex_descendant_correlator.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.bulk_trr_extend
import Mathlib.Algebra.Ring.Int.Parity

public section
open AlgebraicGeometry CategoryTheory
namespace HodgeAtoms
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

/-- Extend rational adjacent transposition to complex tuples of insertions and arbitrary cotangent powers. -/
theorem complexDescendantCorrelator_adjacent_swap_of_rational
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (a b : Fin n) (h : b.val = a.val + 1)
    (D : effectiveNumericalCurveClasses Y.structureMap)
    (p d : Fin n → ℕ)
    (hswap : ∀ γ : ∀ i : Fin n, ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
      (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) (d i)),
      (descendantCorrelators Y n (p ∘ Equiv.swap a b)).2 D
          (fun i => DirectSum.of _ (d (Equiv.swap a b i)) (γ (Equiv.swap a b i))) =
        (if Odd (d a : ℤ) ∧ Odd (d b : ℤ) then (-1 : ℚ) else 1) •
          (descendantCorrelators Y n p).2 D (fun i => DirectSum.of _ (d i) (γ i)))
    (y : Fin n → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (hy : ∀ i, ∃ z, y i = DirectSum.of _ (d i) z) :
    complexDescendantCorrelator Y n p D y =
      (if Odd (d a) ∧ Odd (d b) then (-1 : ℂ) else 1) *
      complexDescendantCorrelator Y n (p ∘ Equiv.swap a b) D (y ∘ Equiv.swap a b) := by
  classical
  let σ := Equiv.swap a b
  let sign := if Odd (d a) ∧ Odd (d b) then (-1 : ℂ) else 1
  let M := sign • MultilinearMap.domDomCongr σ
    (complexDescendantCorrelator Y n (p ∘ σ) D)
  refine complexDescendantCorrelator_eq_of_homogeneous_rational Y n p D d M ?_ y hy
  intro x hx
  choose γ hγ using hx
  have hs := hswap γ
  let c := DirectSum.map (rationalToComplexCohomology (TopCat.of (ComplexPoint Y.over)))
  change _ = sign * complexDescendantCorrelator Y n (p ∘ σ) D (c ∘ (x ∘ σ))
  unfold c σ sign
  rw [complexDescendantCorrelator_rational, funext hγ]
  change _ = (if Odd (d a) ∧ Odd (d b) then (-1 : ℂ) else 1) * (((descendantCorrelators Y n (p ∘ Equiv.swap a b)).2 D
    (fun i => DirectSum.of _ (d (Equiv.swap a b i)) (γ (Equiv.swap a b i)))) : ℂ)
  rw [hs]
  by_cases hpar : Odd (d a) ∧ Odd (d b) <;>
    simp [Int.odd_natCast, hpar, smul_eq_mul]

end HodgeAtoms
