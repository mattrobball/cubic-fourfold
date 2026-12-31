module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.space
import HodgeAtoms.Nodes.«def».iritani.seidel_space.space.api
import Mathlib.Analysis.Complex.Basic

public noncomputable section

open scoped ComplexConjugate
namespace HodgeAtoms

/-- Conjugate radial inversion intertwines the standard and inverse scalar
actions on the punctured plane and fixes the first coordinate vector. -/
theorem seidelVector_homeomorph_of_unit_weight (k : ℤ) (hk : k = 1 ∨ k = -1) :
    ∃ e : SeidelVector ≃ₜ SeidelVector, e seidelZeroVector = seidelZeroVector ∧
      ∀ (s : ℂˣ) (v : SeidelVector), e (s • v) = (s ^ k : ℂˣ) • e v := by
  rcases hk with rfl | rfl
  · exact ⟨Homeomorph.refl _, rfl, fun s v => by rw [zpow_one]; rfl⟩
  let N : SeidelVector → ℝ := fun v => ∑ i, Complex.normSq (v.val i)
  have nz (v : SeidelVector) : N v ≠ 0 := by
    apply ne_of_gt
    refine Finset.sum_pos' (fun i _ => Complex.normSq_nonneg _) ?_
    by_contra! h
    apply v.property
    funext i
    by_contra hi
    exact (not_lt.mpr (h i (Finset.mem_univ i))) (Complex.normSq_pos.mpr hi)
  have nz' (v : SeidelVector) : (N v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (nz v)
  let f : SeidelVector → SeidelVector := fun v =>
    ⟨fun i => conj (v.val i) * (N v : ℂ)⁻¹, by
      intro h
      apply v.property
      funext i
      have hi : conj (v.val i) * (N v : ℂ)⁻¹ = 0 := congrFun h i
      exact (map_eq_zero_iff _ (starRingEnd ℂ).injective).mp
        ((mul_eq_zero.mp hi).resolve_right (inv_ne_zero (nz' v)))⟩
  have hf (v : SeidelVector) (i : Fin 2) :
      (f v).val i = conj (v.val i) * (N v : ℂ)⁻¹ := rfl
  have norm_f (v : SeidelVector) : N (f v) = (N v)⁻¹ := by
    change (∑ i, Complex.normSq ((f v).val i)) = _
    simp only [hf, Complex.normSq_mul, Complex.normSq_conj, Complex.normSq_inv,
      Complex.normSq_ofReal, ← Finset.sum_mul]
    change N v * (N v * N v)⁻¹ = _
    field_simp [nz v]
  have invf : Function.Involutive f := by
    intro v
    apply Subtype.ext
    funext i
    rw [hf, hf, norm_f, Complex.ofReal_inv, inv_inv, map_mul, map_inv₀, Complex.conj_ofReal,
      starRingEnd_self_apply, mul_assoc, inv_mul_cancel₀ (nz' v), mul_one]
  have cont : Continuous f := by
    have hv (i : Fin 2) : Continuous (fun v : SeidelVector => v.val i) :=
      (continuous_apply i).comp continuous_subtypeVal
    have hn : Continuous N := continuous_finsetSum _ fun i _ =>
      Complex.continuous_normSq.comp (hv i)
    exact Continuous.subtype_mk (continuous_pi fun i =>
      (Complex.continuous_conj.comp (hv i)).mul ((Complex.continuous_ofReal.comp hn).inv₀ nz')) _
  refine ⟨⟨⟨f, f, invf, invf⟩, cont, cont⟩, ?_, ?_⟩
  · change f seidelZeroVector = _
    have hn : N seidelZeroVector = 1 := by
      simp [N, Fin.sum_univ_two, seidelZeroVector_val_zero, seidelZeroVector_val_one]
    apply Subtype.ext
    funext i
    rw [hf, hn]
    fin_cases i <;> simp [seidelZeroVector_val_zero, seidelZeroVector_val_one]
  · intro s v
    change f (s • v) = (s ^ (-1 : ℤ) : ℂˣ) • f v
    have hn : N (s • v) = Complex.normSq s.val * N v := by
      simp only [N, seidelVector_smul_val, Complex.normSq_mul, Finset.mul_sum]
    rw [zpow_neg_one]
    apply Subtype.ext
    funext i
    rw [hf, hn, seidelVector_smul_val, seidelVector_smul_val, hf, map_mul,
      Complex.ofReal_mul, mul_inv, Units.val_inv_eq_inv_val, Complex.inv_def (s : ℂ),
      Complex.ofReal_inv]
    ring

end HodgeAtoms
