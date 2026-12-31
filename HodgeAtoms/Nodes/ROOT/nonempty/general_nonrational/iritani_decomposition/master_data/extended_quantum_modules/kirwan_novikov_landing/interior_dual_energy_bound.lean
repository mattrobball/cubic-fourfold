module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.Grp.Injective
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

open CategoryTheory

namespace HodgeAtoms

/-- Let `ℓ` be an interior point of the dual cone of `C` in `Λ →+ ℝ`, for pointwise
convergence. If `j : N →+ Λ` is injective and `e : N →+ ℝ` is additive, then `ℓ` dominates a
positive multiple of `e` on every `x` with `j x ∈ C`. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.kirwan_novikov_landing.interior_dual_energy_bound"]
theorem exists_energy_bound_of_mem_interior_dual
    {Λ N : Type} [AddCommGroup Λ] [AddCommGroup N] (C : AddSubmonoid Λ) (ℓ : Λ →+ ℝ)
    (hℓ : ℓ ∈ @interior (Λ →+ ℝ)
      (TopologicalSpace.induced (fun f : Λ →+ ℝ => (f : Λ → ℝ)) inferInstance)
      {f | ∀ c : C, 0 ≤ f c.val})
    (j : N →+ Λ) (hj : Function.Injective j) (e : N →+ ℝ) :
    ∃ t : ℝ, 0 < t ∧ ∀ x, j x ∈ C → t * e x ≤ ℓ (j x) := by
  -- Extend `e` along `j`, since `ℝ` is divisible.
  obtain ⟨ω, hω⟩ : ∃ ω : Λ →+ ℝ, ∀ x, ω (j x) = e x := by
    have : DivisibleBy ℝ ℤ :=
      { div := fun a n => a / n
        div_zero := fun a => by simp
        div_cancel := fun {n} a hn => by
          have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
          simp only [zsmul_eq_mul]
          field_simp }
    have : Injective (AddCommGrpCat.of ℝ) := AddCommGrpCat.injective_of_divisible ℝ
    let J : AddCommGrpCat.of N ⟶ AddCommGrpCat.of Λ := AddCommGrpCat.ofHom j
    have : Mono J := ConcreteCategory.mono_of_injective J hj
    let E : AddCommGrpCat.of N ⟶ AddCommGrpCat.of ℝ := AddCommGrpCat.ofHom e
    refine ⟨(Injective.factorThru E J).hom, fun x => ?_⟩
    have h := Injective.comp_factorThru E J
    exact congrArg (fun f => f.hom x) h
  letI τ : TopologicalSpace (Λ →+ ℝ) :=
    TopologicalSpace.induced (fun f : Λ →+ ℝ => (f : Λ → ℝ)) inferInstance
  let γ : ℝ → (Λ →+ ℝ) := fun t => ℓ - (AddMonoidHom.mulLeft t).comp ω
  have hγ : Continuous γ := by
    refine continuous_induced_rng.2 (continuous_pi fun x => ?_)
    change Continuous fun t : ℝ => ℓ x - t * ω x
    fun_prop
  have hγ0 : γ 0 = ℓ := by
    ext x
    simp [γ]
  have hopen : IsOpen (γ ⁻¹' interior {f : Λ →+ ℝ | ∀ c : C, 0 ≤ f c.val}) :=
    isOpen_interior.preimage hγ
  have hmem : (0 : ℝ) ∈ γ ⁻¹' interior {f : Λ →+ ℝ | ∀ c : C, 0 ≤ f c.val} := by
    rw [Set.mem_preimage, hγ0]
    exact hℓ
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen 0 hmem
  refine ⟨ε / 2, by positivity, fun x hx => ?_⟩
  have ht : ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
    linarith
  have hdual := interior_subset (hball ht) ⟨j x, hx⟩
  change 0 ≤ ℓ (j x) - ε / 2 * ω (j x) at hdual
  rw [hω] at hdual
  linarith

end HodgeAtoms
