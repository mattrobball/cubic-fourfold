module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.space
import HodgeAtoms.Nodes.«def».iritani.seidel_space.space.api
import Mathlib.Analysis.Complex.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.projective_bundle_formula.surjective.exceptional_fiber_cohomology.fiber_conjugation

public noncomputable section

open scoped ComplexConjugate
namespace HodgeAtoms

/-- A lift of projective conjugation with weight minus one. -/
@[blueprint "HodgeAtoms.seidelNegativeVector"]
theorem seidelNegativeVector :
    ∃ e : C(SeidelVector, SeidelVector),
      (∀ (s : ℂˣ) (v : SeidelVector), e (s • v) = (s ^ (-1 : ℤ) : ℂˣ) • e v) ∧
      ∀ v, Projectivization.mk' ℂ (e v) =
        exceptionalFiberProjectivizationConjugation 0 (Projectivization.mk' ℂ v) := by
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
  have cont : Continuous f := by
    have hv (i : Fin 2) : Continuous (fun v : SeidelVector => v.val i) :=
      (continuous_apply i).comp continuous_subtypeVal
    have hn : Continuous N := continuous_finsetSum _ fun i _ =>
      Complex.continuous_normSq.comp (hv i)
    exact Continuous.subtype_mk (continuous_pi fun i =>
      (Complex.continuous_conj.comp (hv i)).mul ((Complex.continuous_ofReal.comp hn).inv₀ nz')) _
  refine ⟨⟨f, cont⟩, ?_, ?_⟩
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
  · intro v
    change Projectivization.mk ℂ (f v).val (f v).property =
      exceptionalFiberProjectivizationConjugation 0 (Projectivization.mk ℂ v.val v.property)
    rw [exceptionalFiberProjectivizationConjugation_mk, Projectivization.mk_eq_mk_iff']
    refine ⟨(N v : ℂ)⁻¹, ?_⟩
    funext i
    exact mul_comm _ _

end HodgeAtoms
