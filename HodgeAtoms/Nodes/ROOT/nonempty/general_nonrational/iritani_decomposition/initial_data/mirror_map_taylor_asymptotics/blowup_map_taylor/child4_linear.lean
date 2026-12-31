module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Algebra.Algebra.Tower
public import Mathlib.Data.Finsupp.BigOperators
public import Mathlib.LinearAlgebra.Finsupp.LSum

public noncomputable section

namespace HodgeAtoms

/-- The coefficient functional of a bulk series read against the degree-one
monomials `single (toLex (i, m)) 1` of a homogeneous frame `b` is complex
linear in the series: it is additive and homogeneous. No geometry enters. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.blowup_map_taylor.child4_linear"]
theorem blowupMapTaylor_child4_linear
    {H V : Type*} [AddCommMonoid H] [Module ℂ H] [Module (Polynomial ℂ) H]
    [IsScalarTower ℂ (Polynomial ℂ) H]
    [AddCommMonoid V] [Module ℂ V]
    {I : Type*} (b : Module.Basis I (Polynomial ℂ) H) (g : I → ℕ → V) :
    (∀ x y : H,
      ((b.repr (x + y)).sum fun i p => p.sum fun m a => a • g i m) =
      ((b.repr x).sum fun i p => p.sum fun m a => a • g i m) +
      ((b.repr y).sum fun i p => p.sum fun m a => a • g i m)) ∧
    (∀ (c : ℂ) (x : H),
      ((b.repr (c • x)).sum fun i p => p.sum fun m a => a • g i m) =
      c • ((b.repr x).sum fun i p => p.sum fun m a => a • g i m)) := by
  classical
  have h0 : ∀ i : I, (fun (p : Polynomial ℂ) => p.sum fun m a => a • g i m) 0 = 0 := by
    intro i
    exact Polynomial.sum_zero_index _
  have hadd : ∀ (i : I) (p q : Polynomial ℂ),
      (fun (p : Polynomial ℂ) => p.sum fun m a => a • g i m) (p + q) =
        (fun (p : Polynomial ℂ) => p.sum fun m a => a • g i m) p +
          (fun (p : Polynomial ℂ) => p.sum fun m a => a • g i m) q := by
    intro i p q
    exact Polynomial.sum_add_index p q _ (fun m => zero_smul ℂ (g i m))
      (fun m a b => add_smul a b (g i m))
  constructor
  · intro x y
    rw [map_add, Finsupp.sum_add_index' h0 hadd]
  · intro c x
    rw [← IsScalarTower.algebraMap_smul (Polynomial ℂ) c x, map_smul]
    rw [Finsupp.sum_smul_index h0]
    rw [Finsupp.smul_sum]
    refine Finsupp.sum_congr ?_
    intro i _
    rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
    rw [Polynomial.sum_smul_index _ c _ (fun m => zero_smul ℂ (g i m))]
    rw [Polynomial.sum_def, Polynomial.sum_def, Finset.smul_sum]
    exact Finset.sum_congr rfl fun m _ => mul_smul c (((b.repr x) i).coeff m) (g i m)

end HodgeAtoms
