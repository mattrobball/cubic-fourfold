module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import HodgeAtoms.Nodes.change.fundamental_solution_tangent_coefficient
public import Mathlib.Data.Finsupp.Antidiagonal
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Basic.Complex.Basic
import HodgeAtoms.Nodes.change.fundamental_solution_tangent_coefficient.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.borel_stage_tangent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.borel_stage_unitarity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.borel_stage_unitarity_coeff

public section
open Polynomial
open scoped Classical
namespace HodgeAtoms

theorem stage_basis_sum {HW Hs O J : Type*} [Fintype O]
    [AddCommGroup HW] [Module (Polynomial ℂ) HW] [AddCommGroup Hs] [Module ℂ Hs]
    {s : ℕ} (res : HW →+ Hs)
    (hresC : ∀ (r : ℂ) (x : HW), res (C r • x) = r • res x)
    (hnil : ∀ x, res ((X ^ (s + 1) : Polynomial ℂ) • x) = 0)
    (bW : Module.Basis O (Polynomial ℂ) HW) (bS : Module.Basis J ℂ Hs)
    (G : O → HW) (GS : J → Hs)
    (h : ∀ n : ℕ, n ≤ s → ∀ o, ∃ t,
      bS t = res ((X ^ n : Polynomial ℂ) • bW o) ∧
      GS t = res ((X ^ n : Polynomial ℂ) • G o)) (x : HW) :
    res ((bW.repr x).sum fun o p => p • G o) =
      (bS.repr (res x)).sum fun t r => r • GS t := by
  rw [← bW.constr_apply (Polynomial ℂ) G, ← bS.constr_apply ℂ GS, ← bW.sum_repr x,
    map_sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun o _ => ?_
  rw [map_smul, bW.constr_basis]
  generalize bW.repr x o = p
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [add_smul, map_add, hp, hq, add_smul, map_add, map_add]
  | monomial n r =>
    rw [← C_mul_X_pow_eq_monomial, mul_smul, hresC, mul_smul, hresC, map_smul (bS.constr ℂ GS)]
    by_cases hn : n ≤ s
    · obtain ⟨t, ht, hg⟩ := h n hn o
      rw [← ht, bS.constr_basis, hg]
    · have he : (X ^ n : Polynomial ℂ) = X ^ (s+1) * X ^ (n-(s+1)) := by
        rw [← pow_add, Nat.add_sub_of_le (by omega)]
      rw [he, mul_smul, hnil, mul_smul, hnil, map_zero]

theorem tangent_stage {HW Hs DW Ds I J O : Type*} [Fintype O]
    [AddCommGroup HW] [Module (Polynomial ℂ) HW] [AddCommGroup Hs] [Module ℂ Hs]
    [AddCommMonoid DW] [AddCommMonoid Ds]
    [Finset.HasAntidiagonal DW] [Finset.HasAntidiagonal Ds]
    [LinearOrder J] [LinearOrder I] (e : J ↪o I)
    (BW : HW ≃ₗ[Polynomial ℂ] Module.Dual (Polynomial ℂ) HW)
    (Bs : Hs ≃ₗ[ℂ] Module.Dual ℂ Hs)
    (corW : DW → ℕ → List HW → Module.Dual (Polynomial ℂ) HW)
    (corS : Ds → ℕ → List Hs → Module.Dual ℂ Hs)
    (res : HW →+ Hs) (hsurj : Function.Surjective res) (c : ℂ) (s : ℕ)
    (hresC : ∀ (r : ℂ) (x : HW), res (C r • x) = r • res x)
    (hnil : ∀ x, res ((X ^ (s + 1) : Polynomial ℂ) • x) = 0)
    (hP : ∀ x y, Bs (res x) (res y) = c * (BW x y).coeff s)
    (ι : DW →+ Ds) (hι : Function.Injective ι)
    (hdown : ∀ x y d, x + y = ι d → ∃ u v, x = ι u ∧ y = ι v)
    (hC : ∀ d k xs y, corS (ι d) k (xs.map res) (res y) = c * (corW d k xs y).coeff s)
    (hsmul : ∀ d k (p : Polynomial ℂ) (x : HW) xs,
      corW d k ((p • x) :: xs) = p • corW d k (x :: xs))
    (bW : Module.Basis O (Polynomial ℂ) HW) (bulk : I → HW)
    (odd : I → Bool) (oddb : O → Bool)
    (bS : Module.Basis J ℂ Hs) (hbS : ∀ t, bS t = res (bulk (e t)))
    (hbulk : ∀ n : ℕ, n ≤ s → ∀ o, ∃ t,
      bulk (e t) = (X ^ n : Polynomial ℂ) • bW o ∧ odd (e t) = oddb o)
    (pW : DW → (I →₀ ℕ) → HW) (pS : Ds → (J →₀ ℕ) → Hs)
    (hp : ∀ d m, res (pW d (m.mapDomain e)) = pS (ι d) m)
    (d : DW) (m : J →₀ ℕ) (j : ℕ) :
    res (fundamentalSolutionTangentCoefficient BW bulk odd corW bW oddb
      (fun dd mm => (bW.repr (pW dd mm)).mapDomain (fun o => (o, 0))) d (m.mapDomain e)
      (-(j : ℤ))) =
    fundamentalSolutionTangentCoefficient Bs bS (fun t => odd (e t)) corS bS (fun t => odd (e t))
      (fun dd mm => (bS.repr (pS dd mm)).mapDomain (fun o => (o, 0))) (ι d) m (-(j : ℤ)) := by
  have down (x y : I →₀ ℕ) (a : J →₀ ℕ) (h : x + y = a.mapDomain e) :
      ∃ u v : J →₀ ℕ, x = u.mapDomain e ∧ y = v.mapDomain e := by
    have hz (i) (hi : i ∉ Set.range e) : x i + y i = 0 := by
      change (x + y) i = 0
      rw [h, Finsupp.mapDomain_of_notMem_range a i hi]
    refine ⟨_, _, (Finsupp.mapDomain_comapDomain e e.injective x ?_).symm,
      (Finsupp.mapDomain_comapDomain e e.injective y ?_).symm⟩
    all_goals
      intro i hi
      have hne := Finsupp.mem_support_iff.mp hi
      by_contra hn
      have := hz i hn
      omega
  by_cases hs : ∀ t, odd (e t) = true → m t ≤ 1
  · have hw : ∀ i, odd i = true → m.mapDomain e i ≤ 1 := by
      intro i hi
      by_cases h : i ∈ Set.range e
      · obtain ⟨t,rfl⟩ := h
        rw [Finsupp.mapDomain_apply_of_injective e.injective]
        exact hs t hi
      · rw [Finsupp.mapDomain_of_notMem_range m i h]
        exact Nat.zero_le _
    rw [fundamentalSolutionTangentCoefficient_eq_sum (hodd := hw),
      fundamentalSolutionTangentCoefficient_eq_sum (hodd := hs),
      fsUnit_stage_sum_antidiagonal ι hι (map_add ι) hdown, map_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [fsUnit_stage_sum_antidiagonal (Finsupp.mapDomain e)
      (Finsupp.mapDomain_injective e.injective) (fun _ _ => Finsupp.mapDomain_add) down, map_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    dsimp only
    rw [map_zsmul, koszul_mapDomain_orderEmb, fundamentalSolutionPolynomialCoefficient_mapDomain_zero,
      fundamentalSolutionPolynomialCoefficient_mapDomain_zero, ← hp]
    congr 1
    refine stage_basis_sum res hresC hnil bW bS _ _ ?_ _
    intro n hn o
    obtain ⟨t, ht, ho⟩ := hbulk n hn o
    refine ⟨t, by rw [hbS, ht], ?_⟩
    have heq : (fun x => res (bulk (e x))) = ⇑bS := funext fun x => (hbS x).symm
    rw [← gfs_smul_input BW bulk odd corW hsmul, gfs_stage e BW Bs corW corS res hsurj c s hP ι hι hC,
      heq, hbS, ht, ho]
  · have hw : ¬ ∀ i, odd i = true → m.mapDomain e i ≤ 1 := by
      intro h
      apply hs
      intro t ht
      rw [← Finsupp.mapDomain_apply_of_injective e.injective m t]
      exact h _ ht
    rw [fundamentalSolutionTangentCoefficient_eq_zero_of_not_squarefree (hodd := hw),
      fundamentalSolutionTangentCoefficient_eq_zero_of_not_squarefree (hodd := hs), map_zero]

end HodgeAtoms
