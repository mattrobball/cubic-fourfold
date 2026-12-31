module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.cobordism_ordering
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.cobordism_ordering_projective.generic_support_function.avoid
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.cobordism_ordering_projective.generic_support_function.slope
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.cobordism_ordering_projective.generic_support_function.perturbation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.cobordism.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.is_regular.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile.global_cone_order_public.IsCellFace

/-!
# A support function of a projective cobordism with generic circuit slopes

A projective simplicial cobordism has a strictly convex integral support function whose slopes
`m_τ (0, 1)` on circuits separate any two distinct global circuits that occur over a common
cell (perturb the values on the rays). Distinct global circuits over cells with the same rays
and no common cell (a "pillow") always have equal slopes, so they cannot be separated.
-/

public section

namespace HodgeAtoms

universe u

namespace ConeComplex.Cobordism

variable {K : ConeComplex.{u}} {B : K.Cobordism}

/-- A projective simplicial cobordism has a face-compatible support function `ψ` with integral
supporting forms `M` (strict on each cone) such that two circuits with the same slope
`M (0, 1)` are copies of one global circuit, or no cell carries copies of both. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.cobordism_ordering_projective.generic_support_function"]
theorem exists_supportFunction_slope_injective (hB : B.IsProjective) :
    ∃ (ψ : ∀ c : K.Cell, (K.rays c → ℝ) × ℝ → ℝ)
      (M : ∀ (c : K.Cell) (γ : PointedCone ℝ ((K.rays c → ℝ) × ℝ)),
        γ ∈ (B.fan c).cones → ((K.rays c → ℝ) × ℝ →ₗ[ℝ] ℝ)),
      (∀ (c d : K.Cell) (h : K.rays d ⊆ K.rays c), K.faceLE d c →
        ∀ v ∈ (B.fan c).support, (∀ r : K.rays c, r.1 ∉ K.rays d → v.1 r = 0) →
          ψ c v = ψ d ((LinearMap.funLeft ℝ ℝ (Set.inclusion h)).prodMap LinearMap.id v)) ∧
      (∀ (c : K.Cell) (γ : PointedCone ℝ ((K.rays c → ℝ) × ℝ)) (hγ : γ ∈ (B.fan c).cones),
        (∀ n : (K.rays c → ℤ) × ℤ, ∃ k : ℤ, M c γ hγ (K.heightLattice c n) = k) ∧
        ∀ v ∈ (B.fan c).support, M c γ hγ v ≤ ψ c v ∧ (M c γ hγ v = ψ c v ↔ v ∈ γ)) ∧
      ∀ (c₁ c₂ : K.Cell) (τ₁ : PointedCone ℝ ((K.rays c₁ → ℝ) × ℝ))
        (τ₂ : PointedCone ℝ ((K.rays c₂ → ℝ) × ℝ))
        (h₁ : τ₁ ∈ (B.fan c₁).cones) (h₂ : τ₂ ∈ (B.fan c₂).cones),
        IsCircuit B c₁ τ₁ → IsCircuit B c₂ τ₂ →
        M c₁ τ₁ h₁ (0, 1) = M c₂ τ₂ h₂ (0, 1) →
        (⟨c₁, τ₁, h₁⟩ : B.CellCone).toGlobal = (⟨c₂, τ₂, h₂⟩ : B.CellCone).toGlobal ∨
        ∀ (c : K.Cell) (ρ₁ ρ₂ : PointedCone ℝ ((K.rays c → ℝ) × ℝ))
          (hρ₁ : ρ₁ ∈ (B.fan c).cones) (hρ₂ : ρ₂ ∈ (B.fan c).cones),
          (⟨c, ρ₁, hρ₁⟩ : B.CellCone).toGlobal = (⟨c₁, τ₁, h₁⟩ : B.CellCone).toGlobal →
          (⟨c, ρ₂, hρ₂⟩ : B.CellCone).toGlobal ≠ (⟨c₂, τ₂, h₂⟩ : B.CellCone).toGlobal := by
  classical
  obtain ⟨ψ₀, hψ₀, h₀⟩ := isProjective_iff.1 hB
  choose m hmInt hm using h₀
  have hcell : Finite K.Cell := (PreConeComplex.isRegular_iff.1 K.isRegular).1
  have hcones : ∀ c, Finite (B.fan c).cones := fun c => (B.fan c).finite_cones.to_subtype
  let _ : Fintype B.GlobalCone := Fintype.ofFinite _
  -- pairs of distinct circuits over one cell
  let J : Type u := {p : Σ c : K.Cell, (B.fan c).cones × (B.fan c).cones //
    B.IsCircuit p.1 p.2.1.1 ∧ B.IsCircuit p.1 p.2.2.1 ∧ p.2.1 ≠ p.2.2}
  let _ : Fintype J := Fintype.ofFinite _
  choose s hs hsne using fun (c : K.Cell) (τ : (B.fan c).cones) (hτ : B.IsCircuit c τ.1) =>
    exists_slope_coeffs hτ τ.2
  -- values on the global rays separating the slopes of the perturbation forms
  obtain ⟨F, hF⟩ := exists_int_avoid
    (fun (j : J) g => s j.1.1 j.1.2.1 j.2.1 g - s j.1.1 j.1.2.2 j.2.2.1 g) (by
      rintro ⟨⟨c, τ₁, τ₂⟩, h₁, h₂, hne⟩
      by_contra! hall
      have hle : ∀ ρ : (B.fan c).Ray, ρ.toCone ≤ τ₁ ↔ ρ.toCone ≤ τ₂ := fun ρ => ?_
      · exact hne (le_antisymm ((B.fan c).le_iff_forall_ray_le.2 fun ρ => (hle ρ).1)
          ((B.fan c).le_iff_forall_ray_le.2 fun ρ => (hle ρ).2))
      rw [← hsne c τ₁ h₁ ρ, ← hsne c τ₂ h₂ ρ]
      have h3 : s c τ₁ h₁ (fanRayGlob ρ) = s c τ₂ h₂ (fanRayGlob ρ) := sub_eq_zero.1 (hall _)
      rw [h3])
  have hsep : ∀ j : J, rayForm F j.1.1 j.1.2.1.1 j.1.2.1.2 (0, 1) -
      rayForm F j.1.1 j.1.2.2.1 j.1.2.2.2 (0, 1) ≠ 0 := by
    intro j
    rw [hs j.1.1 j.1.2.1 j.2.1 F, hs j.1.1 j.1.2.2 j.2.2.1 F, ← Finset.sum_sub_distrib]
    simp_rw [← mul_sub]
    exact hF j
  -- a large factor keeps the slopes separate
  have hlarge : ∀ᶠ N : ℕ in Filter.atTop, ∀ j : J,
      (N : ℝ) * (m j.1.1 j.1.2.1.1 j.1.2.1.2 (0, 1) - m j.1.1 j.1.2.2.1 j.1.2.2.2 (0, 1)) +
        (rayForm F j.1.1 j.1.2.1.1 j.1.2.1.2 (0, 1) -
          rayForm F j.1.1 j.1.2.2.1 j.1.2.2.2 (0, 1)) ≠ 0 := by
    refine Filter.eventually_all.2 fun j => ?_
    generalize m j.1.1 j.1.2.1.1 j.1.2.1.2 (0, 1) - m j.1.1 j.1.2.2.1 j.1.2.2.2 (0, 1) = d
    have he := hsep j
    generalize rayForm F j.1.1 j.1.2.1.1 j.1.2.1.2 (0, 1) -
      rayForm F j.1.1 j.1.2.2.1 j.1.2.2.2 (0, 1) = e at he ⊢
    rw [← Nat.cofinite_eq_atTop]
    refine Set.Subsingleton.finite fun N hN N' hN' => ?_
    have h1 : (N : ℝ) * d + e = 0 := not_not.1 hN
    have h2 : (N' : ℝ) * d + e = 0 := not_not.1 hN'
    have hd : d ≠ 0 := by
      rintro rfl
      exact he (by simpa using h1)
    exact_mod_cast mul_right_cancel₀ hd (add_right_cancel (h1.trans h2.symm))
  obtain ⟨N, hN₁, hN₂⟩ := ((eventually_dominates F ψ₀ m hm).and hlarge).exists
  obtain ⟨D, hD0, hD⟩ := exists_common_denominator F
  have hDpos : (0 : ℝ) < D := by exact_mod_cast Nat.pos_of_ne_zero hD0
  let ψ : ∀ c : K.Cell, (K.rays c → ℝ) × ℝ → ℝ := fun c v => D * (N * ψ₀ c v + rayChi F c v)
  let M : ∀ (c : K.Cell) (γ : PointedCone ℝ ((K.rays c → ℝ) × ℝ)),
      γ ∈ (B.fan c).cones → ((K.rays c → ℝ) × ℝ →ₗ[ℝ] ℝ) := fun c γ hγ =>
    (D : ℝ) • ((N : ℝ) • m c γ hγ + rayForm F c γ hγ)
  have hMv : ∀ c γ hγ v, M c γ hγ v = D * (N * m c γ hγ v + rayForm F c γ hγ v) :=
    fun _ _ _ _ => rfl
  have hψ : ∀ (c d : K.Cell) (h : K.rays d ⊆ K.rays c), K.faceLE d c →
      ∀ v ∈ (B.fan c).support, (∀ r : K.rays c, r.1 ∉ K.rays d → v.1 r = 0) →
        ψ c v = ψ d ((LinearMap.funLeft ℝ ℝ (Set.inclusion h)).prodMap LinearMap.id v) := by
    intro c d h hf v hv hvan
    change (D : ℝ) * (N * ψ₀ c v + rayChi F c v) = D * (N * ψ₀ d _ + rayChi F d _)
    rw [hψ₀ c d h hf v hv hvan, rayChi_face F h hf hv hvan]
  have hM : ∀ (c : K.Cell) (γ : PointedCone ℝ ((K.rays c → ℝ) × ℝ)) (hγ : γ ∈ (B.fan c).cones),
      ∀ v ∈ (B.fan c).support, M c γ hγ v ≤ ψ c v ∧ (M c γ hγ v = ψ c v ↔ v ∈ γ) := by
    intro c γ hγ v hv
    obtain ⟨h1, h2⟩ := perturbed_le_and_eq_iff F hγ (hm c) (hN₁ c γ hγ) hv
    rw [hMv]
    exact ⟨mul_le_mul_of_nonneg_left h1 hDpos.le, (mul_right_inj' hDpos.ne').trans h2⟩
  refine ⟨ψ, M, hψ, fun c γ hγ => ⟨fun n => ?_, hM c γ hγ⟩, ?_⟩
  · obtain ⟨k₁, hk₁⟩ := hmInt c γ hγ n
    obtain ⟨k₂, hk₂⟩ := hD c γ hγ n
    refine ⟨D * N * k₁ + k₂, ?_⟩
    rw [hMv, mul_add, hk₂, hk₁]
    push_cast
    ring
  · intro c₁ c₂ τ₁ τ₂ h₁ h₂ hc₁ hc₂ heq
    refine or_iff_not_imp_left.2 fun hne c ρ₁ ρ₂ hρ₁ hρ₂ hg₁ hg₂ => ?_
    have key := fun {x y : B.CellCone} => slope_eq_of_toGlobal_eq (x := x) (y := y) ψ hψ M
      fun c γ hγ v hv => ((hM c γ hγ v ((B.fan c).subset_support hγ hv)).2).2 hv
    have hk₁ := key hg₁.symm
    have hk₂ := key hg₂.symm
    have hρne : (⟨ρ₁, hρ₁⟩ : (B.fan c).cones) ≠ ⟨ρ₂, hρ₂⟩ := by
      intro h
      have h3 : ρ₁ = ρ₂ := congrArg Subtype.val h
      subst h3
      exact hne (hg₁.symm.trans hg₂)
    have h4 := hN₂ ⟨⟨c, ⟨ρ₁, hρ₁⟩, ⟨ρ₂, hρ₂⟩⟩, hk₁.1.1 hc₁, hk₂.1.1 hc₂, hρne⟩
    have h5 : M c ρ₁ hρ₁ (0, 1) = M c ρ₂ hρ₂ (0, 1) :=
      (hk₁.2 hc₁).symm.trans (heq.trans (hk₂.2 hc₂))
    rw [hMv, hMv] at h5
    have h6 := mul_left_cancel₀ hDpos.ne' h5
    exact h4 (by linarith)

end ConeComplex.Cobordism

end HodgeAtoms
