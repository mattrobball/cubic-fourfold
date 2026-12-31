module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.cobordism_ordering_projective.generic_support_function.ray_values
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile.exists_unique_pi_circuit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_desingularization.circuit_center
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.is_regular.api

/-!
# Perturbing a support function of a cobordism

If `ψ` is supported on each cone `γ` by the form `m_γ`, then for all large `N` the function
`N ψ + χ`, where `χ` is linear on each cone with prescribed values on the rays, is supported on
each cone `γ` by `N m_γ + n_γ`, where `n_γ` is the linear form equal to `χ` on `γ`.
-/

public section

namespace HodgeAtoms

universe u

namespace ConeComplex.Cobordism

variable {K : ConeComplex.{u}} {B : K.Cobordism}

open TauCeti.Toric Filter

/-- Every point of a cone of a cobordism is a nonnegative combination of its ray generators. -/
theorem exists_sum_rayGen {c : K.Cell} {δ : PointedCone ℝ ((K.rays c → ℝ) × ℝ)}
    (hδ : δ ∈ (B.fan c).cones) [Fintype (ToricRay δ)] {v : (K.rays c → ℝ) × ℝ} (hv : v ∈ δ) :
    ∃ a : ToricRay δ → ℝ, (∀ j, 0 ≤ a j) ∧ ∑ j, a j • rayGen hδ j = v := by
  have hsal := ((B.fan c).isToricCone hδ).salient
  have h1 : v ∈ faceOfRays δ Set.univ := by
    rw [faceOfRays_univ (B.isSimplicial c δ hδ) hsal]
    exact hv
  obtain ⟨a, -, ha, hav⟩ := (mem_faceOfRays_iff_sum Set.univ v hsal
    fun j => rayGen_mem_ne_zero hδ j).1 h1
  exact ⟨a, ha, hav⟩

/-- For a factor `N` dominating the perturbation at the rays outside `γ`, the perturbed form of `γ`
supports the perturbed function exactly on `γ`. -/
theorem perturbed_le_and_eq_iff (F : B.GlobalCone → ℤ) {c : K.Cell}
    {γ : PointedCone ℝ ((K.rays c → ℝ) × ℝ)} (hγ : γ ∈ (B.fan c).cones)
    {ψ : (K.rays c → ℝ) × ℝ → ℝ} {m : ∀ δ ∈ (B.fan c).cones, (K.rays c → ℝ) × ℝ →ₗ[ℝ] ℝ}
    (hm : ∀ δ (hδ : δ ∈ (B.fan c).cones), ∀ v ∈ (B.fan c).support,
      m δ hδ v ≤ ψ v ∧ (m δ hδ v = ψ v ↔ v ∈ δ)) {N : ℝ}
    (hN : ∀ δ (hδ : δ ∈ (B.fan c).cones) (τ : ToricRay δ), rayGen hδ τ ∉ γ →
      rayForm F c γ hγ (rayGen hδ τ) -
        (F (fanRayGlob (Fan.Ray.ofToricRay (B.fan c) ⟨δ, hδ⟩ τ)) : ℝ) <
          N * (ψ (rayGen hδ τ) - m γ hγ (rayGen hδ τ)))
    {v : (K.rays c → ℝ) × ℝ} (hv : v ∈ (B.fan c).support) :
    N * m γ hγ v + rayForm F c γ hγ v ≤ N * ψ v + rayChi F c v ∧
      (N * m γ hγ v + rayForm F c γ hγ v = N * ψ v + rayChi F c v ↔ v ∈ γ) := by
  classical
  obtain ⟨δ, hδ, hvδ⟩ := (B.fan c).mem_support.1 hv
  have : Finite (ToricRay δ) := ToricRay.finite_of_fg ((B.fan c).isToricCone hδ).fg
  let _ : Fintype (ToricRay δ) := Fintype.ofFinite _
  obtain ⟨a, ha, hav⟩ := exists_sum_rayGen hδ hvδ
  have hgδ : ∀ j, rayGen hδ j ∈ δ := fun j => j.val.isFaceOf.le (rayGen_mem_ne_zero hδ j).1
  have hgs : ∀ j, rayGen hδ j ∈ (B.fan c).support := fun j => (B.fan c).subset_support hδ (hgδ j)
  let e : ToricRay δ → ℝ := fun j => N * m δ hδ (rayGen hδ j) + rayForm F c δ hδ (rayGen hδ j) -
    (N * m γ hγ (rayGen hδ j) + rayForm F c γ hγ (rayGen hδ j))
  have heq : ∀ x ∈ γ, N * m γ hγ x + rayForm F c γ hγ x = N * ψ x + rayChi F c x := by
    intro x hx
    rw [((hm γ hγ x ((B.fan c).subset_support hγ hx)).2).2 hx, rayChi_of_mem F hγ hx]
  have hψδ : ∀ x ∈ δ, N * ψ x + rayChi F c x = N * m δ hδ x + rayForm F c δ hδ x := by
    intro x hx
    rw [((hm δ hδ x ((B.fan c).subset_support hδ hx)).2).2 hx, rayChi_of_mem F hδ hx]
  have he0 : ∀ j, rayGen hδ j ∈ γ → e j = 0 := by
    intro j hj
    change _ - _ = 0
    rw [heq _ hj, hψδ _ (hgδ j), sub_self]
  have hepos : ∀ j, rayGen hδ j ∉ γ → 0 < e j := by
    intro j hj
    have h1 := hN δ hδ j hj
    rw [← rayForm_gen F c δ hδ j, ← ((hm δ hδ _ (hgs j)).2).2 (hgδ j)] at h1
    change 0 < _ - _
    linarith
  have hdiff : N * ψ v + rayChi F c v - (N * m γ hγ v + rayForm F c γ hγ v) = ∑ j, a j * e j := by
    rw [hψδ v hvδ]
    have h1 : ∀ φ : (K.rays c → ℝ) × ℝ →ₗ[ℝ] ℝ, φ v = ∑ j, a j * φ (rayGen hδ j) := by
      intro φ
      rw [← hav, map_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul]
    rw [h1 (m δ hδ), h1 (rayForm F c δ hδ), h1 (m γ hγ), h1 (rayForm F c γ hγ), Finset.mul_sum,
      Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    change _ = a j * (_ - _)
    ring
  have hterm : ∀ j, 0 ≤ a j * e j := by
    intro j
    by_cases hj : rayGen hδ j ∈ γ
    · rw [he0 j hj, mul_zero]
    · exact mul_nonneg (ha j) (hepos j hj).le
  refine ⟨sub_nonneg.1 (hdiff ▸ Finset.sum_nonneg fun j _ => hterm j), fun h => ?_, heq v⟩
  rw [h, sub_self] at hdiff
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hterm j).1 hdiff.symm
  rw [← hav]
  refine Submodule.sum_mem _ fun j _ => ?_
  by_cases hj : rayGen hδ j ∈ γ
  · exact PointedCone.smul_mem _ (ha j) hj
  · have h2 := (mul_eq_zero.1 (h1 j (Finset.mem_univ j))).resolve_right (hepos j hj).ne'
    rw [h2, zero_smul]
    exact Submodule.zero_mem _

/-- All large factors `N` dominate the perturbation at the rays outside the cones, in all cells. -/
theorem eventually_dominates (F : B.GlobalCone → ℤ) (ψ : ∀ c : K.Cell, (K.rays c → ℝ) × ℝ → ℝ)
    (m : ∀ (c : K.Cell) (γ : PointedCone ℝ ((K.rays c → ℝ) × ℝ)), γ ∈ (B.fan c).cones →
      ((K.rays c → ℝ) × ℝ →ₗ[ℝ] ℝ))
    (hm : ∀ c γ (hγ : γ ∈ (B.fan c).cones), ∀ v ∈ (B.fan c).support,
      m c γ hγ v ≤ ψ c v ∧ (m c γ hγ v = ψ c v ↔ v ∈ γ)) :
    ∀ᶠ N : ℕ in atTop, ∀ c γ (hγ : γ ∈ (B.fan c).cones) δ (hδ : δ ∈ (B.fan c).cones)
      (τ : ToricRay δ), rayGen hδ τ ∉ γ →
        rayForm F c γ hγ (rayGen hδ τ) -
          (F (fanRayGlob (Fan.Ray.ofToricRay (B.fan c) ⟨δ, hδ⟩ τ)) : ℝ) <
            N * (ψ c (rayGen hδ τ) - m c γ hγ (rayGen hδ τ)) := by
  have hcell : Finite K.Cell := (PreConeComplex.isRegular_iff.1 K.isRegular).1
  have hcones : ∀ c, Finite (B.fan c).cones := fun c => (B.fan c).finite_cones.to_subtype
  have hrays : ∀ c (δ : (B.fan c).cones), Finite (ToricRay δ.1) := fun c δ =>
    ToricRay.finite_of_fg ((B.fan c).isToricCone δ.2).fg
  have h : ∀ᶠ N : ℕ in atTop, ∀ c, ∀ γ δ : (B.fan c).cones, ∀ τ : ToricRay δ.1,
      rayGen δ.2 τ ∉ γ.1 → rayForm F c γ.1 γ.2 (rayGen δ.2 τ) -
        (F (fanRayGlob (Fan.Ray.ofToricRay (B.fan c) ⟨δ.1, δ.2⟩ τ)) : ℝ) <
          N * (ψ c (rayGen δ.2 τ) - m c γ.1 γ.2 (rayGen δ.2 τ)) := by
    refine eventually_all.2 fun c => eventually_all.2 fun γ => eventually_all.2 fun δ =>
      eventually_all.2 fun τ => ?_
    by_cases hτ : rayGen δ.2 τ ∈ γ.1
    · exact Eventually.of_forall fun N h => absurd hτ h
    · have h1 := hm c γ.1 γ.2 (rayGen δ.2 τ) ((B.fan c).subset_support δ.2
        (τ.val.isFaceOf.le (rayGen_mem_ne_zero δ.2 τ).1))
      have h2 : 0 < ψ c (rayGen δ.2 τ) - m c γ.1 γ.2 (rayGen δ.2 τ) :=
        sub_pos.2 (lt_of_le_of_ne h1.1 fun h => hτ (h1.2.1 h))
      filter_upwards [(tendsto_natCast_atTop_atTop.atTop_mul_const h2).eventually_gt_atTop
        (rayForm F c γ.1 γ.2 (rayGen δ.2 τ) -
          (F (fanRayGlob (Fan.Ray.ofToricRay (B.fan c) ⟨δ.1, δ.2⟩ τ)) : ℝ))] with N hN _
      exact hN
  exact h.mono fun N hN c γ hγ δ hδ τ => hN c ⟨γ, hγ⟩ ⟨δ, hδ⟩ τ

/-- One denominator makes all perturbation forms integral. -/
theorem exists_common_denominator (F : B.GlobalCone → ℤ) :
    ∃ D : ℕ, D ≠ 0 ∧ ∀ c γ (hγ : γ ∈ (B.fan c).cones) (n : (K.rays c → ℤ) × ℤ),
      ∃ k : ℤ, (D : ℝ) * rayForm F c γ hγ (K.heightLattice c n) = k := by
  classical
  have hcell : Finite K.Cell := (PreConeComplex.isRegular_iff.1 K.isRegular).1
  have hcones : ∀ c, Finite (B.fan c).cones := fun c => (B.fan c).finite_cones.to_subtype
  let _ : Fintype (Σ c, (B.fan c).cones) := Fintype.ofFinite _
  choose D₀ hD₀ hint using fun x : Σ c, (B.fan c).cones => rayForm_integrality F x.1 x.2.1 x.2.2
  refine ⟨∏ x, D₀ x, Finset.prod_ne_zero_iff.2 fun x _ => hD₀ x, fun c γ hγ n => ?_⟩
  obtain ⟨k, hk⟩ := hint ⟨c, γ, hγ⟩ n
  obtain ⟨q, hq⟩ := Finset.dvd_prod_of_mem D₀ (Finset.mem_univ (⟨c, γ, hγ⟩ : Σ c, (B.fan c).cones))
  refine ⟨q * k, ?_⟩
  rw [hq, Int.cast_mul, ← hk]
  push_cast
  ring

end ConeComplex.Cobordism

end HodgeAtoms
