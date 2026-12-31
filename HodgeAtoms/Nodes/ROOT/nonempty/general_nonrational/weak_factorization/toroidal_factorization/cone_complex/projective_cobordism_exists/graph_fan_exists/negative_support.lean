module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.projective_subdivision
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.projective_subdivision.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.is_regular.api
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Algebra.Order.Pi

/-!
# Negative support functions

The support function of a projective subdivision can be taken negative away from zero: subtract a
large multiple of the sum of the coordinates.
-/

public section

namespace HodgeAtoms

open Filter

universe u

private theorem form_lt_mul_sum {R : Type*} [Fintype R] [DecidableEq R] {m : (R → ℝ) →ₗ[ℝ] ℝ}
    {C : ℝ} (hC : ∀ r, m (Pi.single r 1) < C) {v : R → ℝ} (hv : 0 ≤ v) (h0 : v ≠ 0) :
    m v < C * ∑ r, v r := by
  have h1 : v = ∑ r, v r • (Pi.single r 1 : R → ℝ) := by
    funext s
    simp [Finset.sum_apply, Pi.single_apply]
  have h2 : m v = ∑ r, v r * m (Pi.single r 1) := by
    conv_lhs => rw [h1]
    rw [map_sum]
    simp only [map_smul, smul_eq_mul]
  rw [h2, Finset.mul_sum]
  obtain ⟨r, hr⟩ := Function.ne_iff.1 h0
  refine Finset.sum_lt_sum (fun s _ => ?_) ⟨r, Finset.mem_univ r, ?_⟩
  · rw [mul_comm C]
    exact mul_le_mul_of_nonneg_left (hC s).le (hv s)
  · rw [mul_comm C]
    exact mul_lt_mul_of_pos_left (hC r) (lt_of_le_of_ne (hv r) (Ne.symm hr))

/-- A projective subdivision has a strictly convex integral support function, compatible with the
faces, which is negative away from zero. -/
theorem ConeComplex.Subdivision.IsProjective.exists_negative {K : ConeComplex.{u}}
    {Δ : K.Subdivision} (hproj : Δ.IsProjective) :
    ∃ ψ : ∀ c : K.Cell, (K.rays c → ℝ) → ℝ,
      (∀ (c d : K.Cell) (h : K.rays d ⊆ K.rays c), K.faceLE d c →
        ∀ v : K.rays c → ℝ, 0 ≤ v → (∀ r : K.rays c, r.1 ∉ K.rays d → v r = 0) →
          ψ c v = ψ d (LinearMap.funLeft ℝ ℝ (Set.inclusion h) v)) ∧
      (∀ c, ∀ σ ∈ (Δ.fan c).cones, ∃ m : (K.rays c → ℝ) →ₗ[ℝ] ℝ,
        (∀ n : K.rays c → ℤ, ∃ k : ℤ, m (K.cellLattice c n) = k) ∧
        ∀ v : K.rays c → ℝ, 0 ≤ v → m v ≤ ψ c v ∧ (m v = ψ c v ↔ v ∈ σ)) ∧
      ∀ c, ∀ v : K.rays c → ℝ, 0 ≤ v → v ≠ 0 → ψ c v < 0 := by
  classical
  obtain ⟨hcell, hray, -⟩ := PreConeComplex.isRegular_iff.1 K.isRegular
  let _ : ∀ c : K.Cell, Fintype (K.rays c) := fun c => Fintype.ofFinite _
  obtain ⟨ψ, hface, hψ⟩ := (Δ.isProjective_iff).1 hproj
  choose m hint hm using hψ
  have hev : ∀ᶠ C : ℕ in atTop, ∀ (c : K.Cell) (σ : (Δ.fan c).cones) (r : K.rays c),
      m c σ.1 σ.2 (Pi.single r 1) < C := by
    refine Filter.eventually_all.2 fun c => ?_
    have := (Δ.fan c).finite_cones.to_subtype
    exact Filter.eventually_all.2 fun σ => Filter.eventually_all.2 fun r =>
      tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop _)
  obtain ⟨C, hC⟩ := hev.exists
  refine ⟨fun c v => ψ c v - C * ∑ r, v r, fun c d h hdc v hv hsupp => ?_, fun c σ hσ => ?_,
    fun c v hv h0 => ?_⟩
  · have h1 : ∑ r, LinearMap.funLeft ℝ ℝ (Set.inclusion h) v r = ∑ r, v r :=
      Fintype.sum_of_injective (Set.inclusion h) (Set.inclusion_injective h) _ _
        (fun r hr => hsupp r fun hrd => hr ⟨⟨r.1, hrd⟩, rfl⟩) fun r => rfl
    change ψ c v - C * ∑ r, v r =
      ψ d (LinearMap.funLeft ℝ ℝ (Set.inclusion h) v) - C * ∑ r, LinearMap.funLeft ℝ ℝ _ v r
    rw [hface c d h hdc v hv hsupp, h1]
  · refine ⟨m c σ hσ - (C : ℝ) • ∑ r : K.rays c, LinearMap.proj r, fun n => ?_, fun v hv => ?_⟩
    · obtain ⟨k, hk⟩ := hint c σ hσ n
      refine ⟨k - C * ∑ r, n r, ?_⟩
      rw [LinearMap.sub_apply, hk, LinearMap.smul_apply, LinearMap.sum_apply]
      push_cast
      rfl
    · have h1 : (m c σ hσ - (C : ℝ) • ∑ r : K.rays c, LinearMap.proj r :
          (K.rays c → ℝ) →ₗ[ℝ] ℝ) v = m c σ hσ v - C * ∑ r, v r := by
        rw [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.sum_apply]
        rfl
      rw [h1]
      change _ ≤ ψ c v - C * ∑ r, v r ∧ (_ = ψ c v - C * ∑ r, v r ↔ _)
      rw [sub_left_inj]
      exact ⟨sub_le_sub_right (hm c σ hσ v hv).1 _, (hm c σ hσ v hv).2⟩
  · have h1 : v ∈ (Δ.fan c).support := by
      rw [Δ.support_eq c]
      exact (PointedCone.mem_positive ℝ _).2 hv
    obtain ⟨σ, hσ, hvσ⟩ := ((Δ.fan c).mem_support).1 h1
    change ψ c v - C * ∑ r, v r < 0
    rw [← (hm c σ hσ v hv).2.2 hvσ, sub_neg]
    exact form_lt_mul_sum (hC c ⟨σ, hσ⟩) hv h0

end HodgeAtoms
