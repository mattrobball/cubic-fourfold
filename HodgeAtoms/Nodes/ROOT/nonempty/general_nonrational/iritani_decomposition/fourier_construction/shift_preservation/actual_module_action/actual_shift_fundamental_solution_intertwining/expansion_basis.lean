module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.localized_pairing_ops
public import Mathlib.LinearAlgebra.Basis.Defs

public section
namespace HodgeAtoms

/-- Iterated parity on a homogeneous polynomial basis acts diagonally on coordinates. -/
theorem borelCohomologyParity_basis_pow
    (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y] {ι : Type*}
    [Fintype ι] :
    let H := BorelCohomologyRing Y ℂ
    letI : Module (Polynomial ℂ) H := Module.compHom H
      (Polynomial.aeval (R := ℂ) (borelLambda Y ℂ)).toRingHom
    ∀ (b : Module.Basis ι (Polynomial ℂ) H) (d : ι → ℕ)
      (_ : ∀ j k, k ≠ d j → b j k = 0) (s : ℕ) (x : H),
      ((borelCohomologyParity Y).toLinearMap ^ s) x =
      ∑ j, (b.repr x j * (-1 : Polynomial ℂ) ^ ((d j % 2) * s)) • b j := by
  intro H
  let : Module (Polynomial ℂ) H := Module.compHom H
    (Polynomial.aeval (R := ℂ) (borelLambda Y ℂ)).toRingHom
  intro b d hb s x
  have lin (p : Polynomial ℂ) (z : H) :
      borelCohomologyParity Y (p • z) = p • borelCohomologyParity Y z := by
    change borelCohomologyParity Y (Polynomial.aeval (R := ℂ) (borelLambda Y ℂ) p * z) =
      Polynomial.aeval (R := ℂ) (borelLambda Y ℂ) p * _
    rw [map_mul, ← Polynomial.aeval_algHom_apply, borelCohomologyParity_lambda]
  have diag (j : ι) : borelCohomologyParity Y (b j) =
      ((-1 : Polynomial ℂ) ^ (d j % 2)) • b j := by
    have h : DirectSum.of _ (d j) (b j (d j)) = b j := by
      refine DirectSum.ext fun k => ?_
      by_cases hk : k = d j
      · subst k; exact DirectSum.of_eq_same _ _
      · rw [DirectSum.of_eq_of_ne _ _ _ hk, hb _ _ hk]
    have h' := borelCohomologyParity_of Y (d j) (b j (d j))
    rw [h, neg_one_pow_eq_pow_mod_two] at h'
    rw [h']
    change (-1 : ℂ) ^ (d j % 2) • b j = Polynomial.aeval (R := ℂ)
      (borelLambda Y ℂ) ((-1 : Polynomial ℂ) ^ (d j % 2)) * b j
    rw [Algebra.smul_def, map_pow, map_neg, map_one, map_pow, map_neg, map_one]
  induction s with
  | zero => simp [Module.Basis.sum_repr]
  | succ s ih =>
    rw [pow_succ', mul_apply_eq_comp, ih]
    change borelCohomologyParity Y _ = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [lin, diag, smul_smul, Nat.mul_succ, pow_add, mul_assoc]

end HodgeAtoms
