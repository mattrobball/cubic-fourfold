module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.finite_borel_complex_gysin
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition

public noncomputable section

open scoped Manifold ContDiff

namespace HodgeAtoms

theorem borelApproximation_biholomorphic_of_slices
    {F : Type} [TopologicalSpace F] [MulAction ℂˣ F] [ContinuousSMul ℂˣ F]
    (n k : ℕ) [ChartedSpace (Fin n → ℂ) F] (hF : BorelStageComplexManifolds F n)
    {M : Type} [TopologicalSpace M] [ChartedSpace (Fin (n + k) → ℂ) M]
    (e : M ≃ₜ borelApproximation F k) :
    let τ : Fin (k + 1) → (Fin k → ℂ) × F → borelApproximation F k := fun i p =>
      let v : Fin (k + 1) → ℂ := i.insertNth 1 p.1
      (TauCeti.BalancedProduct.mk ℂˣ (E := {v : Fin (k + 1) → ℂ // v ≠ 0})
        ⟨v, by
          intro hv
          have h := congrFun hv i
          simp [v] at h⟩ p.2 : borelApproximation F k)
    letI := (hF k).choose_spec.choose_spec.choose
    (∀ i, IsLocalDiffeomorph (𝓘(ℂ, Fin k → ℂ).prod 𝓘(ℂ, Fin n → ℂ))
      𝓘(ℂ, Fin (n + k) → ℂ) ω (e.symm ∘ τ i)) →
    ContMDiff 𝓘(ℂ, Fin (n + k) → ℂ) 𝓘(ℂ, Fin (n + k) → ℂ) ω e ∧
    ContMDiff 𝓘(ℂ, Fin (n + k) → ℂ) 𝓘(ℂ, Fin (n + k) → ℂ) ω e.symm := by
  intro τ
  let := (hF k).choose_spec.choose_spec.choose
  intro h
  have ht : ∀ i, IsLocalDiffeomorph (𝓘(ℂ, Fin k → ℂ).prod 𝓘(ℂ, Fin n → ℂ))
      𝓘(ℂ, Fin (n + k) → ℂ) ω (τ i) := (hF k).choose_spec.choose_spec.choose_spec.2
  have hCover : ∀ y : borelApproximation F k,
      ∃ (i : Fin (k + 1)) (p : (Fin k → ℂ) × F), τ i p = y := by
    intro y
    refine TauCeti.BalancedProduct.ind ?_ y
    rintro ⟨v, hv⟩ x
    have hne : ∃ i : Fin (k + 1), v i ≠ 0 := by
      by_contra h
      push Not at h
      exact hv (funext h)
    obtain ⟨i, hi⟩ := hne
    let u : ℂˣ := Units.mk0 (v i) hi
    let w : Fin k → ℂ := i.removeNth (u⁻¹ • v)
    refine ⟨i, (w, u⁻¹ • x), ?_⟩
    change TauCeti.BalancedProduct.mk ℂˣ
        (⟨i.insertNth 1 w, _⟩ : Units.nonZeroSubMul ℂ (Fin (k + 1) → ℂ)) (u⁻¹ • x) =
      TauCeti.BalancedProduct.mk ℂˣ (⟨v, hv⟩ : Units.nonZeroSubMul ℂ (Fin (k + 1) → ℂ)) x
    rw [TauCeti.BalancedProduct.mk_eq_mk_iff]
    refine ⟨u⁻¹, ?_, rfl⟩
    apply Subtype.ext
    have hvi : (u⁻¹ • v) i = 1 := by
      change (v i)⁻¹ * v i = 1
      exact inv_mul_cancel₀ hi
    change u⁻¹ • v = i.insertNth 1 (i.removeNth (u⁻¹ • v))
    simpa only [hvi] using (Fin.insertNth_self_removeNth i (u⁻¹ • v)).symm
  constructor
  · intro x
    obtain ⟨i, p, hp⟩ := hCover (e x)
    have hx : (e.symm ∘ τ i) p = x := (congrArg e.symm hp).trans (e.symm_apply_apply x)
    rw [← hx]
    apply ((h i p).contMDiffAt_comp_iff le_rfl).mp
    rw [show e ∘ (e.symm ∘ τ i) = τ i from funext fun y => e.apply_symm_apply (τ i y)]
    exact (ht i p).contMDiffAt
  · intro y
    obtain ⟨i, p, rfl⟩ := hCover y
    exact ((ht i p).contMDiffAt_comp_iff le_rfl).mp (h i p).contMDiffAt

end HodgeAtoms
