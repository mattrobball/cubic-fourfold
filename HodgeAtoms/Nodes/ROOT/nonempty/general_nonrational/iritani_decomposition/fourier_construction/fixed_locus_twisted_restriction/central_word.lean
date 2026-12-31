module
public import TauCeti.Algebra.Polynomial.Laurent.TensorProduct
public import Mathlib.RingTheory.PolynomialAlgebra
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Complex.Basic
public section
namespace HodgeAtoms
open Polynomial
local notation "Laur" => LaurentPolynomial ℂ

/-- Expand an ordered word of polynomial insertions in an ordinary basis.
Only the scalar polynomial coefficients commute with arbitrary neighbours. -/
theorem bigJFixed_central_word {A B ν : Type} [Ring A] [Ring B] [Algebra ℂ A] [Algebra ℂ B]
    [Fintype ν] (φ : Module.Basis ν ℂ A) {n : ℕ}
    (p : Fin n → Polynomial A) (g : Fin n → A →ₐ[ℂ] B)
    (f : Polynomial B → Laur)
    (ha : ∀ x y, f (x+y) = f x + f y)
    (hs : ∀ (c : Polynomial ℂ) x, f (c.map (algebraMap ℂ B) * x) = c.toLaurent * f x) :
    f (List.ofFn fun i => (p i).map (g i).toRingHom).prod =
    ∑ v : Fin n → ν, (∏ i, TensorProduct.rid ℂ Laur
      ((φ.coord (v i)).lTensor Laur (TauCeti.toLaurentTensor ℂ A (p i)))) *
      f (List.ofFn fun i => C (g i (φ (v i)))).prod := by
  classical
  have expand (a : Polynomial A) : ∃ c : ν → Polynomial ℂ,
      a = ∑ j, (c j).map (algebraMap ℂ A) * C (φ j) := by
    induction a using Polynomial.induction_on' with
    | add a b ih ik =>
      obtain ⟨c,rfl⟩ := ih
      obtain ⟨d,rfl⟩ := ik
      exact ⟨fun j => c j + d j, by simp only [Polynomial.map_add, add_mul, Finset.sum_add_distrib]⟩
    | monomial k a =>
      refine ⟨fun j => monomial k (φ.repr a j), ?_⟩
      simp only [map_monomial, monomial_mul_C, ← Algebra.smul_def, ← map_sum, φ.sum_repr]
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    obtain ⟨c,hc⟩ := expand (p 0)
    have coord (j : ν) : TensorProduct.rid ℂ Laur
        ((φ.coord j).lTensor Laur (TauCeti.toLaurentTensor ℂ A (p 0))) = (c j).toLaurent := by
      rw [hc]
      simp [TauCeti.toLaurentTensor_map_algebraMap, Algebra.TensorProduct.tmul_mul_tmul, Module.Basis.coord_apply, Finsupp.single_apply, ite_smul]
    have hsum (x : ν → Polynomial B) : f (∑ j, x j) = ∑ j, f (x j) := by
      let F : Polynomial B →+ Laur := AddMonoidHom.mk' f ha
      exact map_sum F x _
    rw [List.ofFn_succ, List.prod_cons, ← Equiv.sum_comp (Fin.consEquiv fun _ : Fin (n+1) => ν),
      Fintype.sum_prod_type]
    simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, coord,
      List.ofFn_succ, List.prod_cons]
    have eq : (p 0).map (g 0).toRingHom =
        ∑ j, (c j).map (algebraMap ℂ B) * C (g 0 (φ j)) := by
      rw [hc, ← Polynomial.coe_mapRingHom, map_sum]
      simp [Polynomial.map_map]
    rw [eq, Finset.sum_mul, hsum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_assoc, hs]
    have h := ih (fun i => p i.succ) (fun i => g i.succ)
      (fun x => f (C (g 0 (φ j)) * x)) (by intros; rw [mul_add, ha]) (by
        intro c x
        have e : c.map (algebraMap ℂ B) * C (g 0 (φ j)) = C (g 0 (φ j)) * c.map (algebraMap ℂ B) := by
          ext k
          simp [coeff_mul_C, coeff_C_mul, Algebra.commutes]
        rw [← mul_assoc, ← e, mul_assoc, hs])
    simp only [h, Finset.mul_sum, mul_assoc]
end HodgeAtoms
