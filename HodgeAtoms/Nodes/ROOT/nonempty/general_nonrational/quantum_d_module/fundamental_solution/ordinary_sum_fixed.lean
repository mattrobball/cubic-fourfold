module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.ordinary_fs_inputs_exist
public import HodgeAtoms.Nodes.change.ordinary_fundamental_solution_inputs.cor_complex
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_correlators.api

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.actual_genus_zero_givental_cone.complex_descendant_correlator.api

public section

open AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

namespace HodgeAtoms

/-- The last-mark correlator is the finite sum of the complex fixed-class evaluations.
The insertion list may be transported along an arbitrary restriction function. -/
theorem ordinaryCorrelator_eq_sum_fixed
    (Y : SmoothProjectiveComplexVariety)
    (B : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ ≃ₗ[ℂ]
      Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (cor : effectiveNumericalCurveClasses Y.structureMap → ℕ →
      List (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) →
        Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (hIn : OrdinaryFundamentalSolutionInputs Y B cor)
    (d : effectiveNumericalCurveClasses Y.structureMap) (k : ℕ)
    {A : Type*} (R : A → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (xs : List A) (y : A) :
    cor d k (xs.map R) (R y) =
      ∑ β ∈ (representedStableMapHomologyClasses_finite Y d).toFinset,
        complexDescendantFixed Y (xs ++ [y]).length
          (fun i => if i.val = xs.length then k else 0) β (fun i => R ((xs ++ [y]).get i)) := by
  classical
  let p : Fin (xs.length + 1) → ℕ := Fin.snoc (fun _ => 0) k
  let α := fun i : Fin xs.length => R (xs.get i)
  have hc := ordinaryCorrelator_eq_complexDescendantCorrelator Y B cor hIn d k _ α (R y)
  have hl : List.ofFn α = xs.map R := by
    have h := congrArg (List.map R) (List.ofFn_get xs)
    rw [List.map_ofFn] at h
    exact h
  rw [hl] at hc
  choose F hF using complexDescendantFixed_multilinear Y (xs.length + 1) p
  have heq : complexDescendantCorrelator Y (xs.length + 1) p d =
      ∑ β ∈ (representedStableMapHomologyClasses_finite Y d).toFinset, F β := by
    refine (existsUnique_complexDescendantCorrelator Y _ p d).unique
      (complexDescendantCorrelator_rational Y _ p d) ?_
    intro x
    rw [sum_apply, descendantNumericalCorrelator_eq_sum, Rat.cast_sum]
    exact Finset.sum_congr rfl fun β _ => (hF β _).trans (complexDescendantFixed_cast Y _ p β x).symm
  rw [hc, show Fin.snoc (α := fun _ : Fin (xs.length + 1) => ℕ) (fun _ => 0) k = p from rfl,
    heq, sum_apply]
  refine Finset.sum_congr rfl fun β _ => (hF β _).trans ?_
  have hterm : ∀ (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
      {m₁ m₂ : ℕ} (h : m₁ = m₂) {p₁ : Fin m₁ → ℕ} {p₂ : Fin m₂ → ℕ}
      (hp : ∀ i : Fin m₂, p₁ (Fin.cast h.symm i) = p₂ i)
      {α₁ : Fin m₁ → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ}
      {α₂ : Fin m₂ → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ}
      (hα : ∀ i : Fin m₂, α₁ (Fin.cast h.symm i) = α₂ i),
      complexDescendantFixed Y m₁ p₁ β α₁ = complexDescendantFixed Y m₂ p₂ β α₂ := by
    intro β m₁ m₂ h p₁ p₂ hp α₁ α₂ hα
    subst h
    congr 1
    · funext i; exact hp i
    · funext i; exact hα i
  apply hterm β (h := by simp)
  · intro i
    generalize hx : Fin.cast _ i = j
    have hv : i.val = j.val := by rw [← hx]; rfl
    rw [hv]
    refine Fin.lastCases ?_ (fun l => ?_) j
    · simp [p]
    · simp [p, Nat.ne_of_lt l.isLt]
  · intro i
    generalize hx : Fin.cast _ i = j
    have hi : i = Fin.cast (show xs.length + 1 = (xs ++ [y]).length by simp) j := by
      rw [← hx]; rfl
    rw [hi]
    refine Fin.lastCases ?_ (fun l => ?_) j <;> simp [α]

end HodgeAtoms
