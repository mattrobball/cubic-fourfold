module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.cobordism_ordering_projective.generic_support_function.ray_values
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile.exists_unique_pi_circuit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile.global_cone.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.cobordism.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.cobordism_ordering_helpers

/-!
# Slopes of circuits

The slope of a circuit `τ` with respect to a form `M_τ` is `M_τ (0, 1)`. It is a combination of
the values of `M_τ` on the rays of `τ` with nonzero coefficients, and it depends only on the global
circuit when the forms support one function on the cobordism.
-/

public section

namespace HodgeAtoms

universe u

namespace ConeComplex.Cobordism

variable {K : ConeComplex.{u}} {B : K.Cobordism}

open TauCeti.Toric

/-- The slope of the perturbation form of a circuit is a linear combination of the prescribed
values, and the coefficients of the global rays of the cell which are not zero are exactly those of
the rays of the circuit. -/
theorem exists_slope_coeffs [Fintype B.GlobalCone] {c : K.Cell}
    {τ : PointedCone ℝ ((K.rays c → ℝ) × ℝ)} (hτ : B.IsCircuit c τ) (h : τ ∈ (B.fan c).cones) :
    ∃ s : B.GlobalCone → ℝ,
      (∀ F : B.GlobalCone → ℤ, rayForm F c τ h (0, 1) = ∑ g, (F g : ℝ) * s g) ∧
      ∀ ρ : (B.fan c).Ray, s (fanRayGlob ρ) ≠ 0 ↔ ρ.toCone ≤ ⟨τ, h⟩ := by
  classical
  have hT := (B.fan c).isToricCone h
  have : Finite (ToricRay τ) := ToricRay.finite_of_fg hT.fg
  let _ : Fintype (ToricRay τ) := Fintype.ofFinite _
  obtain ⟨a, ha, hsum⟩ := circuit_coeffs hτ
  let gl : ToricRay τ → B.GlobalCone := fun j =>
    fanRayGlob (Fan.Ray.ofToricRay (B.fan c) ⟨τ, h⟩ j)
  refine ⟨fun g => ∑ j, if gl j = g then a j else 0, fun F => ?_, fun ρ => ?_⟩
  · have h1 : rayForm F c τ h (0, 1) = ∑ j, a j * (F (gl j) : ℝ) := by
      rw [← hsum, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, smul_eq_mul]
      exact congrArg (a j * ·) (rayForm_gen F c τ h j)
    rw [h1]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single (gl j)]
    · rw [ite_eq_left rfl, mul_comm]
    · intro g _ hg
      rw [ite_eq_right (Ne.symm hg), mul_zero]
    · exact fun hj => absurd (Finset.mem_univ _) hj
  · change (∑ j, if gl j = fanRayGlob ρ then a j else 0) ≠ 0 ↔ _
    constructor
    · intro hne
      obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      have h2 : gl j = fanRayGlob ρ := by
        by_contra h3
        exact hj (ite_eq_right h3)
      rw [← fanRayGlob_injective h2]
      exact Fan.Ray.toCone_ofToricRay_le (B.fan c) ⟨τ, h⟩ j
    · intro hρ
      rw [Finset.sum_eq_single (ρ.toToricRay (B.fan c) ⟨τ, h⟩ hρ)]
      · have h2 : gl (ρ.toToricRay (B.fan c) ⟨τ, h⟩ hρ) = fanRayGlob ρ := by simp [gl]
        rw [ite_eq_left h2]
        exact ha _
      · intro j _ hj
        refine ite_eq_right fun h2 => hj ?_
        refine ToricRay.eq_of_toPointedCone_le hT.salient (le_of_eq ?_)
        rw [Fan.Ray.toPointedCone_toToricRay, ← Fan.Ray.toCone_ofToricRay (B.fan c) ⟨τ, h⟩ j]
        exact congrArg (fun ρ' : (B.fan c).Ray => ρ'.toCone.val) (fanRayGlob_injective h2)
      · exact fun hj => absurd (Finset.mem_univ _) hj

/-- For forms supporting one function on the cobordism, cones with the same global cone are
circuits together and then have the same slope. -/
theorem slope_eq_of_toGlobal_eq (ψ : ∀ c : K.Cell, (K.rays c → ℝ) × ℝ → ℝ)
    (hψ : ∀ (c d : K.Cell) (h : K.rays d ⊆ K.rays c), K.faceLE d c →
      ∀ v ∈ (B.fan c).support, (∀ r : K.rays c, r.1 ∉ K.rays d → v.1 r = 0) →
        ψ c v = ψ d ((LinearMap.funLeft ℝ ℝ (Set.inclusion h)).prodMap LinearMap.id v))
    (M : ∀ (c : K.Cell) (γ : PointedCone ℝ ((K.rays c → ℝ) × ℝ)),
      γ ∈ (B.fan c).cones → ((K.rays c → ℝ) × ℝ →ₗ[ℝ] ℝ))
    (hM : ∀ (c : K.Cell) (γ : PointedCone ℝ ((K.rays c → ℝ) × ℝ)) (hγ : γ ∈ (B.fan c).cones),
      ∀ v ∈ γ, M c γ hγ v = ψ c v)
    {x y : B.CellCone} (h : x.toGlobal = y.toGlobal) :
    (B.IsCircuit x.cell x.cone ↔ B.IsCircuit y.cell y.cone) ∧
      (B.IsCircuit x.cell x.cone → M x.cell x.cone x.mem (0, 1) = M y.cell y.cone y.mem (0, 1)) := by
  classical
  rw [CellCone.toGlobal_eq_toGlobal_iff] at h
  induction h with
  | rel x y hxy =>
    refine ⟨isCircuit_iff_of_isFaceRestriction hxy, fun hx => ?_⟩
    obtain ⟨hf, hsub, hvan, heq⟩ := CellCone.isFaceRestriction_iff.1 hxy
    have : Finite (ToricRay x.cone) := ToricRay.finite_of_fg ((B.fan x.cell).isToricCone x.mem).fg
    let _ : Fintype (ToricRay x.cone) := Fintype.ofFinite _
    obtain ⟨a, -, hsum⟩ := circuit_coeffs hx
    have hr : ((LinearMap.funLeft ℝ ℝ (Set.inclusion hsub)).prodMap LinearMap.id)
        ((0, 1) : (K.rays x.cell → ℝ) × ℝ) = (0, 1) := by
      ext <;> simp
    rw [← hr, ← hsum, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj : rayGen x.mem j ∈ x.cone := j.val.isFaceOf.le (rayGen_mem_ne_zero x.mem j).1
    have h1 := hM x.cell x.cone x.mem _ hj
    have h2 := hψ x.cell y.cell hsub hf _ ((B.fan x.cell).subset_support x.mem hj) (hvan _ hj)
    have h3 := hM y.cell y.cone y.mem
      (((LinearMap.funLeft ℝ ℝ (Set.inclusion hsub)).prodMap LinearMap.id) (rayGen x.mem j))
      (heq ▸ ⟨_, hj, rfl⟩)
    rw [map_smul, map_smul, map_smul]
    exact congrArg (a j • ·) (h1.trans (h2.trans h3.symm))
  | refl x => exact ⟨Iff.rfl, fun _ => rfl⟩
  | symm x y _ ih => exact ⟨ih.1.symm, fun hy => (ih.2 (ih.1.2 hy)).symm⟩
  | trans x y z _ _ ih₁ ih₂ =>
    exact ⟨ih₁.1.trans ih₂.1, fun hx => (ih₁.2 hx).trans (ih₂.2 (ih₁.1.1 hx))⟩

end ConeComplex.Cobordism

end HodgeAtoms
