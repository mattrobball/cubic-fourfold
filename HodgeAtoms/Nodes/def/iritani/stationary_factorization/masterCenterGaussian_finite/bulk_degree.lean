module
public import HodgeAtoms.Nodes.«def».qrr_admissible_completion.polynomial_grading_public.polyDegree
import Mathlib.Tactic

public section
open scoped Classical
namespace HodgeAtoms.QRR

/-- Splitting a monomial into its even powers and its odd support
preserves the total weight. -/
theorem polyDegree_bulk {Γ J : Type} [AddCommMonoid Γ] [LinearOrder J] [Fintype J]
    (δ : Γ →+ ℤ) (w : J → ℤ) (L : ℕ) (d : Γ) (m : J →₀ ℕ)
    (a : {u // Even (w u)} →₀ ℕ) (s : Finset {u // Odd (w u)})
    (ha : ∀ u h, a ⟨u,h⟩ = m u)
    (hs : ∀ u h, m u = if (⟨u,h⟩ : {u // Odd (w u)}) ∈ s then 1 else 0) :
    polyDegree δ w ((L,d),(a,s)) =
      δ d - 2 * (L : ℤ) + m.sum (fun j n => (n : ℤ) * w j) := by
  classical
  let f (j : J) := (m j : ℤ) * w j
  let e : {u // ¬ Even (w u)} ≃ {u // Odd (w u)} :=
    Equiv.subtypeEquivRight fun _ => Int.not_even_iff_odd
  have ho : (∑ j : {u // ¬ Even (w u)}, f j.val) = ∑ j ∈ s, w j.val := by
    calc
      _ = ∑ j : {u // Odd (w u)}, f j.val := e.sum_comp (fun j => f j.val)
      _ = ∑ j : {u // Odd (w u)}, if j ∈ s then w j.val else 0 := by
        refine Finset.sum_congr rfl fun j _ => ?_
        dsimp only [f]
        rw [hs j.val j.property]
        split <;> simp
      _ = _ := by simp
  have he : a.sum (fun j n => (n : ℤ) * w j.val) =
      ∑ j : {u // Even (w u)}, f j.val := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    exact Finset.sum_congr rfl fun j _ => by rw [ha]
  have hm : m.sum (fun j n => (n : ℤ) * w j) = ∑ j, f j :=
    Finsupp.sum_fintype _ _ (by simp)
  simp only [polyDegree, he, hm]
  rw [← Fintype.sum_subtype_add_sum_subtype (fun j => Even (w j)) f, ho]
  ring

end HodgeAtoms.QRR
