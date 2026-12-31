module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Algebra.BigOperators.NatAntidiagonal

public section

open scoped BigOperators Classical

namespace HodgeAtoms

/-- The coefficient of a product of scalar power series is the finite sum over exponent
functions with values bounded by `B` and total sum `S`. -/
theorem powerSeries_coeff_list_prod_eq_sum_fin
    {I : Type*} [DecidableEq I] (x : I → PowerSeries ℂ) (B S a : ℕ) (hSB : S ≤ B)
    (lab : Fin a → I) :
    PowerSeries.coeff S ((List.ofFn fun j : Fin a => x (lab j)).prod) =
      ∑ k : Fin a → Fin (B + 1),
        if (∑ j : Fin a, (k j : ℕ)) = S then
          (List.ofFn fun j : Fin a => PowerSeries.coeff (k j : ℕ) (x (lab j))).prod
        else 0 := by
  classical
  let s : Finset (Fin a →₀ ℕ) := (Finset.univ : Finset (Fin a)).finsuppAntidiag S
  let t : Finset (Fin a → Fin (B + 1)) :=
    Finset.univ.filter fun k : Fin a → Fin (B + 1) =>
      (∑ j : Fin a, (k j : ℕ)) = S
  rw [List.prod_ofFn, PowerSeries.coeff_prod (fun j : Fin a => x (lab j)) S Finset.univ]
  change (∑ l ∈ s, ∏ i ∈ Finset.univ, PowerSeries.coeff (l i) (x (lab i))) =
    ∑ k : Fin a → Fin (B + 1),
      if (∑ j : Fin a, (k j : ℕ)) = S then
        (List.ofFn fun j : Fin a => PowerSeries.coeff (k j : ℕ) (x (lab j))).prod
      else 0
  rw [← Finset.sum_filter]
  change (∑ l ∈ s, ∏ i ∈ Finset.univ, PowerSeries.coeff (l i) (x (lab i))) =
    ∑ k ∈ t, (List.ofFn fun j : Fin a => PowerSeries.coeff (k j : ℕ) (x (lab j))).prod
  refine Finset.sum_bij (fun l hl j => ⟨l j, ?_⟩) ?_ ?_ ?_ ?_
  · have hl' := (Finset.mem_finsuppAntidiag.mp hl).1
    have hle : l j ≤ S := by
      rw [← hl']
      exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    omega
  · intro l hl
    simp only [t, Finset.mem_filter, Finset.mem_univ, true_and]
    have hl' := (Finset.mem_finsuppAntidiag.mp hl).1
    simpa using hl'
  · intro l₁ hl₁ l₂ hl₂ h
    ext j
    have hj := congrFun h j
    simpa using congrArg Fin.val hj
  · intro k hk
    simp only [t, Finset.mem_filter, Finset.mem_univ, true_and] at hk
    let l : Fin a →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun j : Fin a => (k j : ℕ))
    have hlsum : Finset.univ.sum l = S := by
      simpa [l, Finsupp.equivFunOnFinite] using hk
    have hl : l ∈ s := by
      refine Finset.mem_finsuppAntidiag.mpr ⟨hlsum, ?_⟩
      intro j hj
      exact Finset.mem_univ j
    refine ⟨l, hl, ?_⟩
    funext j
    apply Fin.ext
    simp [l, Finsupp.equivFunOnFinite]
  · intro l hl
    rw [List.prod_ofFn]

end HodgeAtoms
