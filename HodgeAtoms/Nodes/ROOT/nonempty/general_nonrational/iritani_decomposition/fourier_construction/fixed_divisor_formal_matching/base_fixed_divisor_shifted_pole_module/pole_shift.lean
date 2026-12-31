module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_divisor_formal_matching.base_fixed_divisor_shifted_pole_module.pole_division

public noncomputable section

open CategoryTheory
open scoped TensorProduct

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false

/-- Dividing by the loop parameter shifts the expansion down one degree. -/
theorem borelLoopExpansionAtInfinity_z_inv_mul (F : Type) [TopologicalSpace F] :
    letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
    letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
    ∀ {v : LocalizedBorelLoopCohomology F ℂ} {a : ℤ → BorelCohomologyRing F ℂ},
      BorelLoopExpansionAtInfinity F ℂ v a →
      BorelLoopExpansionAtInfinity F ℂ (Ring.inverse (localizedZ F) * v)
        (fun i => a (i + 1)) := by
  let : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
  let : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
  intro v a h
  obtain ⟨⟨N, hN⟩, s, p, _, hv, hc⟩ := (borelLoopExpansionAtInfinity_iff F ℂ v a).mp h
  let D := Submonoid.closure {q : MvPolynomial Bool ℂ | q ≠ 0 ∧ ∃ n : ℕ, q.IsHomogeneous n}
  let t : D := ⟨MvPolynomial.X false, Submonoid.subset_closure
    ⟨MvPolynomial.X_ne_zero false, 1, MvPolynomial.isHomogeneous_X ℂ false⟩⟩
  let w : LocalizedBorelLoopCohomology F ℂ :=
    Localization.mk 1 (s * t) ⊗ₜ[MvPolynomial Bool ℂ] p
  have hw : localizedZ F * w = v := by
    unfold w
    rw [localizedZ_def, Algebra.TensorProduct.algebraMap_apply',
      Algebra.TensorProduct.tmul_mul_tmul, one_mul, ← Algebra.smul_def]
    exact (borelLoopExpansionAtInfinity_mk_smul_eq F ℂ s t p).trans hv.symm
  have he : Ring.inverse (localizedZ F) * v = w := by
    rw [← hw, ← mul_assoc, Ring.inverse_mul_cancel _ (isUnit_localizedZ F), one_mul]
  rw [he]
  refine (borelLoopExpansionAtInfinity_iff F ℂ _ _).mpr
    ⟨⟨N - 1, fun i hi => hN _ (by omega)⟩, s * t, p, ?_, rfl, ?_⟩
  · have hle : D ≤ nonZeroDivisors (MvPolynomial Bool ℂ) :=
      Submonoid.closure_le.mpr fun x hx => mem_nonZeroDivisors_of_ne_zero hx.1
    exact borelLoop_conv_eq_zero_of_trivial F (fun _ _ => rfl) (s * t).val
      (nonZeroDivisors.ne_zero (hle (s * t).property))
  · intro i
    have hx : algebraMap (MvPolynomial Bool ℂ) (BorelLoopCohomologyRing F ℂ) t.val =
        Polynomial.X := borelLoopAlgebra_algebraMap_X_false (R := ℂ) F
    rw [Submonoid.coe_mul, mul_comm s.val, borelLoopExpansionAtInfinity_conv_assoc F ℂ t s (fun u => a (u + 1)) i]
    have inner (u : ℤ) : (Polynomial.X : BorelLoopCohomologyRing F ℂ).sum
        (fun j c => c * a (u - (j : ℤ) + 1)) = a u := by
      rw [Polynomial.sum_X_index (by simp), Nat.cast_one, sub_add_cancel, one_mul]
    simp only [hx, inner]
    exact hc i

end HodgeAtoms
