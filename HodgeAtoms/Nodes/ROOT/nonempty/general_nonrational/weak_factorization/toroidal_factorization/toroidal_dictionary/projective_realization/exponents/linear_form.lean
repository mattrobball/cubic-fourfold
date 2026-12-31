module

public import TauCeti.Geometry.Toric.Algebraic.Lattice.Basic
public import Mathlib.Geometry.Convex.Cone.Pointed
import Mathlib.Order.Filter.AtTopBot.Archimedean

/-!
# Linear forms on a finite product

Conversions between a real linear form on functions on a finite type and its values on the
coordinate vectors, and between an integral character of the lattice of integer-valued
functions and its real extension. These are used to pass from the support function of a
projective subdivision to its exponents.
-/

public section

namespace HodgeAtoms

open Filter

universe u

/-- A real linear form on `R → ℝ` is the sum of its values on the coordinate vectors weighted
by the coordinates. -/
theorem linearMap_apply_eq_sum_single {R : Type*} [Fintype R] [DecidableEq R]
    (m : (R → ℝ) →ₗ[ℝ] ℝ) (v : R → ℝ) :
    m v = ∑ r, v r * m (Pi.single r 1) := by
  have h1 : v = ∑ r, v r • (Pi.single r 1 : R → ℝ) := by
    funext s
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [h1]
  rw [map_sum]
  exact Finset.sum_congr rfl fun r _ => by rw [map_smul, smul_eq_mul]

/-- The cast lattice map sends the `r`-th coordinate vector of integer-valued functions to the
`r`-th coordinate vector of real-valued functions. -/
theorem castAddHom_compLeft_single {R : Type*} [DecidableEq R] (r : R) :
    ((Int.castAddHom ℝ).compLeft R) (Pi.single r 1) = Pi.single r 1 := by
  funext s
  by_cases hs : s = r <;> simp [hs, AddMonoidHom.compLeft_apply]

/-- The real extension of an integral character of the integer-valued functions is the sum of
its values on the coordinate vectors weighted by the coordinates. -/
theorem realCharacter_eq_sum_single {R : Type*} [Fintype R] [DecidableEq R]
    (hi : TauCeti.Toric.IsIntegralLattice ((Int.castAddHom ℝ).compLeft R))
    (φ : (R → ℤ) →+ ℤ) (v : R → ℝ) :
    hi.realCharacter φ v = ∑ r, (φ (Pi.single r 1) : ℝ) * v r := by
  rw [linearMap_apply_eq_sum_single (hi.realCharacter φ) v]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← castAddHom_compLeft_single r, TauCeti.Toric.IsIntegralLattice.realCharacter_apply,
    mul_comm]

/-- An integral linear form which is nonnegative on the coordinate vectors has a natural-number
vector of values on the coordinate vectors. -/
theorem exists_nat_apply_single_eq {R : Type*} [DecidableEq R]
    (L : (R → ℝ) →ₗ[ℝ] ℝ)
    (hint : ∀ r, ∃ k : ℤ, L (Pi.single r 1) = (k : ℝ))
    (hnn : ∀ r, 0 ≤ L (Pi.single r 1)) :
    ∃ a : R → ℕ, ∀ r, (a r : ℝ) = L (Pi.single r 1) := by
  choose k hk using hint
  refine ⟨fun r => (k r).toNat, fun r => ?_⟩
  have hkr : 0 ≤ k r := by
    have h := hnn r
    rw [hk r] at h
    exact_mod_cast h
  rw [hk r]
  have hcast : (((k r).toNat : ℤ)) = k r := Int.toNat_of_nonneg hkr
  exact_mod_cast hcast

/-- Every integer-valued function on a finite type is the vector of values of an integral
character of the integer-valued functions, and the real extension of that character is the
corresponding real linear form. -/
theorem exists_form_realCharacter_eq_sum {R : Type*} [Fintype R] [DecidableEq R]
    (hi : TauCeti.Toric.IsIntegralLattice ((Int.castAddHom ℝ).compLeft R)) (u : R → ℤ) :
    ∃ Φ : (R → ℤ) →+ ℤ, (∀ r, Φ (Pi.single r 1) = u r) ∧
      ∀ v : R → ℝ, hi.realCharacter Φ v = ∑ r, (u r : ℝ) * v r := by
  classical
  let Φlin : (R → ℤ) →ₗ[ℤ] ℤ := ∑ r, (u r) • LinearMap.proj r
  have hΦapply : ∀ n : R → ℤ, Φlin.toAddMonoidHom n = ∑ r, u r * n r := by
    intro n
    simp [Φlin]
  refine ⟨Φlin.toAddMonoidHom, fun r => ?_, fun v => ?_⟩
  · rw [hΦapply]
    rw [Finset.sum_eq_single r]
    · simp
    · intro s _ hs
      rw [Pi.single_eq_of_ne hs]
      simp
    · simp
  · have hφ : (∑ r, (u r : ℝ) • LinearMap.proj r : (R → ℝ) →ₗ[ℝ] ℝ) =
        hi.realCharacter Φlin.toAddMonoidHom := by
      refine TauCeti.Toric.IsIntegralLattice.eq_realCharacter hi fun n => ?_
      have e1 : ((∑ r, (u r : ℝ) • LinearMap.proj r : (R → ℝ) →ₗ[ℝ] ℝ))
            (((Int.castAddHom ℝ).compLeft R) n) = ∑ r, (u r : ℝ) * (n r : ℝ) := by
        simp [AddMonoidHom.compLeft_apply]
      have e2 : ((Φlin.toAddMonoidHom n : ℤ) : ℝ) = ∑ r, (u r : ℝ) * (n r : ℝ) := by
        rw [hΦapply]
        push_cast
        exact Finset.sum_congr rfl fun r _ => by ring
      rw [e1, e2]
    rw [← hφ]
    simp [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul]

/-- A linear form which is nonnegative on a set of generators of a pointed cone hull is
nonnegative on the whole hull. -/
theorem linearForm_nonneg_on_hull {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (F : E →ₗ[ℝ] ℝ) {s : Set E} (hF : ∀ w ∈ s, 0 ≤ F w) :
    ∀ v ∈ PointedCone.hull ℝ s, 0 ≤ F v := by
  intro v hv
  obtain ⟨c, hcsupp, hcnn, rfl⟩ := PointedCone.mem_hull_set.1 hv
  have hsum : c.sum (fun m r => r • m) = ∑ y ∈ c.support, c y • y := rfl
  rw [hsum, map_sum]
  exact Finset.sum_nonneg fun y hy => by
    rw [map_smul, smul_eq_mul]
    exact mul_nonneg (hcnn y) (hF y (hcsupp hy))

/-- For a strictly positive real number `δ`, every large natural multiple of `δ` beats any fixed
real offset. -/
theorem eventually_nat_mul_add_nonneg {δ t : ℝ} (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, 0 ≤ (N : ℝ) * δ + t := by
  obtain ⟨N₀, hN₀⟩ := exists_nat_ge (-t / δ)
  refine Filter.eventually_atTop.2 ⟨N₀, fun N hN => ?_⟩
  have hNR : (-t / δ) ≤ (N : ℝ) := le_trans hN₀ (by exact_mod_cast hN)
  rw [div_le_iff₀ hδ] at hNR
  linarith

end HodgeAtoms
