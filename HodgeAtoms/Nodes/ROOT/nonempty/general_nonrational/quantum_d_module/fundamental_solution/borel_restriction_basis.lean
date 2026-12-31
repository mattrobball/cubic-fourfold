module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Logic.Equiv.Fin.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.borel_stage_algebra

public import Mathlib.Algebra.DirectSum.Module
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Algebra.Polynomial.Div

public section
open Polynomial
namespace HodgeAtoms

/-- Restricting the first s+1 powers of each basis vector gives a basis at stage s. -/
theorem borel_restriction_basis {L s : ℕ} {HW Hs : Type*}
    [AddCommGroup HW] [Module (Polynomial ℂ) HW] [AddCommGroup Hs] [Module ℂ Hs]
    (BW : HW ≃ₗ[Polynomial ℂ] Module.Dual (Polynomial ℂ) HW)
    (Bs : Hs ≃ₗ[ℂ] Module.Dual ℂ Hs)
    (res : HW →+ Hs) (hsurj : Function.Surjective res)
    (hresC : ∀ (z : ℂ) (x : HW), res (C z • x) = z • res x)
    (hnil : ∀ x : HW, res ((X ^ (s + 1) : Polynomial ℂ) • x) = 0)
    (c : ℂ) (hc : c ≠ 0)
    (hP : ∀ x y, Bs (res x) (res y) = c * (BW x y).coeff s)
    (bW : Module.Basis (Fin (L + 1)) (Polynomial ℂ) HW) :
    ∃ bS : Module.Basis (Fin ((s + 1) * (L + 1))) ℂ Hs,
      ∀ (k : Fin (s + 1)) (i : Fin (L + 1)),
        bS (finProdFinEquiv (k,i)) = res ((X ^ k.val : Polynomial ℂ) • bW i) := by
  classical
  let v := fun a : Fin (s + 1) × Fin (L + 1) =>
    res ((X ^ a.1.val : Polynomial ℂ) • bW a.2)
  have hi : LinearIndependent ℂ v := by
    apply Fintype.linearIndependent_iff.mpr
    intro g hg a
    let w := fun j : Fin (s + 1) × Fin (L + 1) =>
      (monomial j.1.val (g j) : Polynomial ℂ) • bW j.2
    have hz : res (∑ j, w j) = 0 := by
      rw [map_sum, ← hg]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [w, v]
      rw [← C_mul_X_pow_eq_monomial, mul_smul, hresC]
    have h := stage_coeff_eq_zero_of_res_eq_zero BW Bs res c hP hc bW hz a.2 a.1.val
      (Nat.le_of_lt_succ a.1.isLt)
    change lcoeff ℂ a.1.val (bW.coord a.2 (∑ j, w j)) = 0 at h
    rw [map_sum, map_sum, Finset.sum_eq_single_of_mem a (Finset.mem_univ a)] at h
    · simpa [w, Module.Basis.coord_apply, lcoeff_apply, coeff_monomial] using h
    · intro j _ hj
      by_cases e : j.2 = a.2
      · have ne : j.1.val ≠ a.1.val := fun he => hj (Prod.ext (Fin.ext he) e)
        simp [w, Module.Basis.coord_apply, e, lcoeff_apply, coeff_monomial,
          ne]
      · simp [w, Module.Basis.coord_apply, e]
  have hs : ⊤ ≤ Submodule.span ℂ (Set.range v) := by
    intro y _
    obtain ⟨x, rfl⟩ := hsurj y
    rw [← bW.sum_repr x, map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    generalize bW.repr x i = p
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      rw [add_smul, map_add]
      exact Submodule.add_mem _ hp hq
    | monomial n z =>
      rw [← C_mul_X_pow_eq_monomial, mul_smul, hresC]
      apply Submodule.smul_mem
      by_cases h : n ≤ s
      · exact Submodule.subset_span ⟨(⟨n, by omega⟩, i), rfl⟩
      · have hn : (X ^ n : Polynomial ℂ) = X ^ (s+1) * X ^ (n-(s+1)) := by
          rw [← pow_add, Nat.add_sub_of_le (by omega)]
        rw [hn, mul_smul, hnil]
        exact Submodule.zero_mem _
  refine ⟨(Module.Basis.mk hi hs).reindex finProdFinEquiv, fun k i => ?_⟩
  rw [Module.Basis.reindex_apply, Equiv.symm_apply_apply, Module.Basis.mk_apply]


/-- The top-coefficient pairing is nondegenerate on the image even before surjectivity. -/
theorem borel_restriction_radical {ι HW Hs : Type*} [Fintype ι] {s : ℕ}
    [AddCommGroup HW] [Module (Polynomial ℂ) HW] [AddCommGroup Hs] [Module ℂ Hs]
    (BW : HW ≃ₗ[Polynomial ℂ] Module.Dual (Polynomial ℂ) HW)
    (Bs : Hs ≃ₗ[ℂ] Module.Dual ℂ Hs)
    (res : HW →+ Hs)
    (hnil : ∀ x : HW, res ((X ^ (s + 1) : Polynomial ℂ) • x) = 0)
    (c : ℂ) (hc : c ≠ 0)
    (hP : ∀ x y, Bs (res x) (res y) = c * (BW x y).coeff s)
    (b : Module.Basis ι (Polynomial ℂ) HW)
    (x : HW) (h : ∀ y, Bs (res x) (res y) = 0) : res x = 0 := by
  classical
  have hd (y : HW) : X ^ (s+1) ∣ BW x y := by
    apply X_pow_dvd_iff.mpr
    intro k hk
    have he := h ((X ^ (s-k) : Polynomial ℂ) • y)
    rw [hP, map_smul, smul_eq_mul] at he
    have hs := coeff_X_pow_mul (BW x y) (s-k) k
    rw [Nat.add_sub_of_le (Nat.le_of_lt_succ hk)] at hs
    rw [hs] at he
    exact (mul_eq_zero.mp he).resolve_left hc
  calc
    res x = res (BW.symm (∑ i, b.dualBasis.repr (BW x) i • b.dualBasis i)) := by
      rw [Module.Basis.sum_repr, LinearEquiv.symm_apply_apply]
    _ = 0 := by
      rw [map_sum, map_sum]
      refine Finset.sum_eq_zero fun i _ => ?_
      obtain ⟨p,hp⟩ := hd (b i)
      rw [Module.Basis.dualBasis_repr, hp, map_smul, mul_smul, hnil]

/-- A graded subspace containing the lower half of a perfectly paired space and
nondegenerate for the restricted pairing is the entire space. -/
theorem graded_subspace_eq_top_of_pairing {V : ℕ → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    (B : DirectSum ℕ V ≃ₗ[ℂ] Module.Dual ℂ (DirectSum ℕ V))
    (U : Submodule ℂ (DirectSum ℕ V)) (n : ℕ)
    (hp : ∀ i j, i + j ≠ n → ∀ x y, B (DirectSum.of V i x) (DirectSum.of V j y) = 0)
    (hg : ∀ z ∈ U, ∀ i, DirectSum.of V i (z i) ∈ U)
    (hl : ∀ i, 2*i ≤ n → ∀ x, DirectSum.of V i x ∈ U)
    (hr : ∀ z ∈ U, (∀ y ∈ U, B z y = 0) → z = 0) : U = ⊤ := by
  classical
  have proj (i j : ℕ) (hij : i+j = n) (z y : DirectSum ℕ V) :
      B (DirectSum.of V i (z i)) y = B z (DirectSum.of V j (y j)) := by
    induction z using DirectSum.induction_on with
    | zero => simp
    | add a b ha hb =>
      rw [DirectSum.add_apply, map_add, map_add, LinearMap.add_apply, ha, hb,
        map_add, LinearMap.add_apply]
    | of k x =>
      induction y using DirectSum.induction_on with
      | zero => simp
      | add a b ha hb => rw [map_add, ha, hb, DirectSum.add_apply, map_add, map_add]
      | of l y =>
        by_cases hi : i = k
        · subst k
          rw [DirectSum.of_eq_same]
          by_cases hj : j = l
          · subst l
            rw [DirectSum.of_eq_same]
          · rw [DirectSum.of_eq_of_ne _ _ _ hj, map_zero, map_zero, hp i l (by omega)]
        · rw [DirectSum.of_eq_of_ne _ _ _ hi, map_zero, map_zero, LinearMap.zero_apply,
            hp k j (by omega)]
  by_contra h
  obtain ⟨f,hf,hker⟩ := Submodule.exists_le_ker_of_lt_top U (lt_top_iff_ne_top.mpr h)
  obtain ⟨z,rfl⟩ := B.surjective f
  have hz : ∀ y ∈ U, B z y = 0 := fun _ hy => LinearMap.mem_ker.mp (hker hy)
  apply hf
  apply LinearMap.ext
  intro y
  change B z y = 0
  induction y using DirectSum.induction_on with
  | zero => exact map_zero _
  | add a b ha hb => rw [map_add, ha, hb, add_zero]
  | of j y =>
    by_cases hlow : 2*j ≤ n
    · exact hz _ (hl j hlow y)
    by_cases hj : j ≤ n
    · have he : n-j+j = n := by omega
      have hv : DirectSum.of V (n-j) (z (n-j)) = 0 := by
        apply hr _ (hl _ (by omega) _)
        intro w hw
        rw [proj _ _ he]
        exact hz _ (hg w hw j)
      have hw := proj _ _ he z (DirectSum.of V j y)
      rw [DirectSum.of_eq_same, hv, map_zero, LinearMap.zero_apply] at hw
      exact hw.symm
    · clear hz hf hker
      induction z using DirectSum.induction_on with
      | zero => rw [map_zero, LinearMap.zero_apply]
      | add a b ha hb => rw [map_add, LinearMap.add_apply, ha, hb, add_zero]
      | of i x => exact hp i j (by omega) x y

end HodgeAtoms
