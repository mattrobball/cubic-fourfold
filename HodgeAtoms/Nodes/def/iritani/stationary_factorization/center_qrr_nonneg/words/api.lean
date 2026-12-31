module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_admissible_completion.polynomial_grading_public.polyBasis
public import HodgeAtoms.Nodes.«def».qrr_admissible_completion.polynomial_filtration_public.polyVar
public import HodgeAtoms.Nodes.«def».qrr_admissible_completion.polynomial_filtration_public.polyMonomial
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.ordinary_j_stage_finite
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.poly_order
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.center_qrr_nonneg.sorted
import Mathlib.Tactic

public section
open scoped Classical
namespace HodgeAtoms.QRR

/-- Coordinate of a sorted Laurent-Novikov monomial, with a scalar vanishing
on repeated exterior variables. -/
theorem polyBasis_repr_sorted_monomial {Γ J : Type} [AddCommMonoid Γ]
    [LinearOrder J] [Fintype J] (w : J → ℤ) (L : ℕ) (d : Γ) (m : J →₀ ℕ)
    (a : {u // Even (w u)} →₀ ℕ) (s : Finset {u // Odd (w u)})
    (ha : ∀ u h, a ⟨u,h⟩ = m u)
    (hs : ∀ u h, m u = if (⟨u,h⟩ : {u // Odd (w u)}) ∈ s then 1 else 0)
    (K : ℕ) (e : Γ) (v : J →₀ ℕ) (x : ℂ)
    (hx : (∃ j ∈ v.support, Odd (w j) ∧ 1 < v j) → x = 0) :
    (polyBasis Γ w).repr (x • (polyMonomial Γ w K e *
      ((v.support.sort (· ≤ ·)).map fun j => polyVar Γ w j ^ v j).prod)) ((L,d),(a,s)) =
      if K = L ∧ e = d ∧ v = m then x else 0 := by
  by_cases h : ∃ j ∈ v.support, Odd (w j) ∧ 1 < v j
  · simp [hx h]
  let b : evenVar w →₀ ℕ := Finsupp.equivFunOnFinite.symm fun u => v u.val
  let t : Finset (oddVar w) := Finset.univ.filter fun u => v u.val = 1
  have hb : ∀ u h, b ⟨u,h⟩ = v u := by simp [b]
  have ht : ∀ u h, v u = if (⟨u,h⟩ : oddVar w) ∈ t then 1 else 0 := by
    intro u hu
    have hl : v u ≤ 1 := le_of_not_gt fun hv =>
      h ⟨u, Finsupp.mem_support_iff.mpr (by omega), hu,hv⟩
    simp [t]
    split <;> omega
  have heq : b = a ∧ t = s ↔ v = m := by
    constructor
    · rintro ⟨h1,h2⟩
      ext u
      by_cases hu : Even (w u)
      · rw [← hb u hu, ← ha u hu, h1]
      · have ho := Int.not_even_iff_odd.mp hu
        rw [ht u ho, hs u ho, h2]
    · intro hv
      constructor
      · ext ⟨u,hu⟩; rw [hb, ha, hv]
      · ext ⟨u,hu⟩
        simp [t, hv, hs u hu]
  have hprod : polyMonomial Γ w K e * polyBasis Γ w ((0,0),(b,t)) =
      polyBasis Γ w ((K,e),(b,t)) := by
    rw [polyBasis_eq_prod, polyBasis_eq_prod, polyMonomial_zero_zero, one_mul]
    rfl
  rw [← polyBasis_eq_sorted_prod w v b t hb ht, hprod, map_smul,
    Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply]
  simp only [Prod.mk.injEq, smul_eq_mul, mul_ite, mul_one, mul_zero]
  congr 1
  apply propext
  grind

end HodgeAtoms.QRR
