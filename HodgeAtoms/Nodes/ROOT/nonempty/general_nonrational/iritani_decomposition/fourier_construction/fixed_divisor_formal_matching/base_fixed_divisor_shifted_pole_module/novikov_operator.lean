module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.Algebra.Order.Antidiag.Prod
import Mathlib.Algebra.Module.Submodule.LinearMap
import Mathlib.Tactic.Abel

public section

open Classical

namespace HodgeAtoms

/-- Eliminate the quantum product from a basis form of the Novikov equation
by evaluating the equation at inverse-loop degree zero. -/
theorem novikov_operator_of_basis_convolution {A H D I : Type*} [CommRing A]
    [AddCommGroup H] [Module A H] [AddCommMonoid D] [Finset.HasAntidiagonal D]
    (b : Module.Basis I A H) (M : D → ℕ → H →ₗ[A] H) (L : H →ₗ[A] H) (c : D → A)
    (hc : c 0 = 0) (h0 : ∀ d y, M d 0 y = if d = 0 then y else 0)
    (h : ∀ j, ∃ x : D → H, ∀ d r,
      c d • M d (r + 1) (b j) =
        (∑ e ∈ Finset.HasAntidiagonal.antidiagonal d, M e.1 r (x e.2)) - L (M d r (b j))) :
    ∀ d r y, c d • M d (r + 1) y + L (M d r y) - M d r (L y) =
      ∑ e ∈ (Finset.HasAntidiagonal.antidiagonal d).filter (fun e => e.2 ≠ 0),
        c e.2 • M e.1 r (M e.2 1 y) := by
  intro d r
  let s := (Finset.HasAntidiagonal.antidiagonal d).filter (fun e => e.2 ≠ 0)
  let U : H →ₗ[A] H := c d • M d (r + 1) + L.comp (M d r) - (M d r).comp L
  let V : H →ₗ[A] H := ∑ e ∈ s, c e.2 • (M e.1 r).comp (M e.2 1)
  have hU (y : H) : U y = c d • M d (r + 1) y + L (M d r y) - M d r (L y) := rfl
  have hV (y : H) : V y = ∑ e ∈ s, c e.2 • M e.1 r (M e.2 1 y) := by
    unfold V
    rw [LinearMap.sum_apply]
    rfl
  suffices he : U = V from fun y => (hU y).symm.trans ((DFunLike.congr_fun he y).trans (hV y))
  apply b.ext
  intro j
  obtain ⟨x, hx⟩ := h j
  have val (a : D) : x a = c a • M a 1 (b j) + L (M a 0 (b j)) := by
    have eq := hx a 0
    rw [Finset.sum_eq_single_of_mem (0, a) (Finset.HasAntidiagonal.mem_antidiagonal.mpr (zero_add a))] at eq
    · rw [h0 0 (x a), ite_eq_left rfl] at eq
      exact (sub_eq_iff_eq_add.mp eq.symm)
    · intro e he hne
      have hne' : e.1 ≠ 0 := by
        intro h1
        have h2 := Finset.HasAntidiagonal.mem_antidiagonal.mp he
        rw [h1, zero_add] at h2
        exact hne (Prod.ext h1 h2)
      rw [h0, ite_eq_right hne']
  have x0 : x 0 = L (b j) := by rw [val, hc, zero_smul, zero_add, h0, ite_eq_left rfl]
  have split : (∑ e ∈ Finset.HasAntidiagonal.antidiagonal d, M e.1 r (x e.2)) =
      V (b j) + M d r (L (b j)) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.HasAntidiagonal.antidiagonal d) (fun e => e.2 ≠ 0)]
    congr 1
    · rw [hV]
      refine Finset.sum_congr rfl ?_
      intro e he
      have hne := (Finset.mem_filter.mp he).2
      rw [val, h0, ite_eq_right hne, map_zero, add_zero, map_smul]
    · rw [Finset.sum_eq_single_of_mem (d, 0) (by simp)]
      · rw [x0]
      · intro e he hne
        obtain ⟨hmem, he0⟩ := Finset.mem_filter.mp he
        have h2 : e.2 = 0 := not_not.mp he0
        have h1 := Finset.HasAntidiagonal.mem_antidiagonal.mp hmem
        rw [h2, add_zero] at h1
        exact (hne (Prod.ext h1 h2)).elim
  rw [hU, hx, split]
  abel

end HodgeAtoms
