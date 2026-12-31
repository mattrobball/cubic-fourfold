module
public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.RingTheory.NovikovSeries.Multiplication
public import TauCeti.RingTheory.SuperMvPowerSeries.Derivative
public import Mathlib.Data.Matrix.Mul

public section
namespace HodgeAtoms
open TauCeti

/-- The residual term of the right bulk derivative of a matrix product is
the derivative of the left matrix times the parity-adjusted right matrix. -/
theorem descendant_bulk_matrix_leibniz
    {D K I J H : Type} [AddCommMonoid D] [LinearOrder K] [Fintype J]
    {R Q : Type} [CommSemiring R] [Ring Q] [Algebra R Q] (σ : Q →ₐ[R] Q)
    (p : K → ZMod 2) (e : D →+ ℝ) (a : K) :
    let A := NovikovSeries (SuperMvPowerSeries p σ) D e
    let δ := SuperMvPowerSeries.pderiv p σ a
    ∀ (T : Matrix I J A) (Ψ Ψ' : Matrix J H A) (G : Matrix I H A),
      (∀ i j d, (Ψ' i j).coeff d = δ ((Ψ i j).coeff d)) →
      (∀ i j d, (G i j).coeff d = δ (((T * Ψ) i j).coeff d)) →
      ∃ (T' : Matrix I J A) (W : Matrix J H A),
        (∀ i j d, (T' i j).coeff d = δ ((T i j).coeff d)) ∧
        (∀ i j d, (W i j).coeff d = if p a = 1 then
          SuperMvPowerSeries.twist p σ ((Ψ i j).coeff d) else (Ψ i j).coeff d) ∧
        G - T * Ψ' = T' * W := by
  classical
  intro A δ T Ψ Ψ' G hΨ hG
  let ρ (x : SuperMvPowerSeries p σ) := if p a = 1 then
    SuperMvPowerSeries.twist p σ x else x
  have hρ : ρ 0 = 0 := by simp [ρ]
  let lift (f : SuperMvPowerSeries p σ → SuperMvPowerSeries p σ) (hf : f 0 = 0)
      (x : A) : A :=
    ⟨fun d => f (x.coeff d), fun t => (x.finite_lt t).subset fun d hd =>
      ⟨fun hz => hd.1 (by rw [hz, hf]), hd.2⟩⟩
  let T' := T.map (lift δ (map_zero δ))
  let W := Ψ.map (lift ρ hρ)
  refine ⟨T', W, fun _ _ _ => rfl, fun _ _ _ => rfl, ?_⟩
  rw [sub_eq_iff_eq_add]
  ext i j : 1
  apply NovikovSeries.ext
  intro d
  rw [hG, Matrix.add_apply, NovikovSeries.coeff_add, Matrix.mul_apply, Matrix.mul_apply, Matrix.mul_apply,
    NovikovSeries.coeff_sum, NovikovSeries.coeff_sum, NovikovSeries.coeff_sum,
    map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  let s := (NovikovSeries.finite_setOf_add_eq (T i r) (Ψ r j) d).toFinset
  have hs : ∀ q ∈ s, q.1 + q.2 = d := fun q h => ((Set.Finite.mem_toFinset _).mp h).1
  have hm : ∀ u v, u + v = d → (T i r).coeff u ≠ 0 → (Ψ r j).coeff v ≠ 0 → (u,v) ∈ s :=
    fun u v h hu hv => (Set.Finite.mem_toFinset _).mpr ⟨h, hu, hv⟩
  have ht (u) : (T' i r).coeff u = δ ((T i r).coeff u) := rfl
  have hw (v) : (W r j).coeff v = ρ ((Ψ r j).coeff v) := rfl
  rw [NovikovSeries.coeff_mul_eq_sum hs hm, map_sum,
    NovikovSeries.coeff_mul_eq_sum (a := T' i r) (b := W r j) hs (fun u v h hu hv =>
      hm u v h (fun hz => hu (by rw [ht, hz, map_zero])) (fun hz => hv (by rw [hw, hz, hρ]))),
    NovikovSeries.coeff_mul_eq_sum (a := T i r) (b := Ψ' r j) hs (fun u v h hu hv =>
      hm u v h hu (fun hz => hv (by rw [hΨ, hz, map_zero]))),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [ht, hw, hΨ, add_comm]
  have hcases : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  rcases hcases (p a) with ha | ha
  · simp only [ρ, ite_eq_right (show p a ≠ 1 by rw [ha]; decide)]
    exact SuperMvPowerSeries.pderiv_mul_of_even ha _ _
  · simp only [ρ, ite_eq_left ha]
    exact SuperMvPowerSeries.pderiv_mul_of_odd ha _ _
end HodgeAtoms
