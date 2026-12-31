module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.euler_normalization.novikov_completion.api
import Mathlib.Tactic.Ring

public section
namespace HodgeAtoms
open QRR

open Finset

/-- Twists of the same parity agree on the whole quotient, including nonhomogeneous inputs. -/
theorem bigJFixed_stage_twist_even {Γ J : Type} [AddCommMonoid Γ] [LinearOrder J]
    (ω : Γ → ℝ) (degx : J → ℤ) (pos : J → ℕ) (degΓ : Γ →+ ℤ) (n : ℕ)
    (p q : ℤ) (hd : Even (p - q)) :
    eulerStageTwist ω degx pos degΓ p n = eulerStageTwist ω degx pos degΓ q n := by
  have h : (eulerKoszulTwist degx degΓ p).toLinearMap =
      (eulerKoszulTwist degx degΓ q).toLinearMap := by
    rw [← laurentPolyGrading_koszulTwist, ← laurentPolyGrading_koszulTwist]
    apply (laurentPolyGrading degΓ degx).linearMap_ext
    intro k u hu
    rw [TauCeti.InternalGrading.koszulTwist_apply_of_mem _ hu,
      TauCeti.InternalGrading.koszulTwist_apply_of_mem _ hu,
      (Int.negOnePow_eq_iff _ _).mpr (show Even (p * k - q * k) by
        rw [← sub_mul]; exact hd.mul_right k)]
  apply DFunLike.ext
  intro x
  obtain ⟨u,rfl⟩ := Ideal.Quotient.mk_surjective (I := novikovFiltration ω degx pos n) x
  rw [eulerStageTwist_mk, eulerStageTwist_mk]
  exact congrArg (Ideal.Quotient.mk _) (DFunLike.congr_fun h u)

variable {Γ R A : Type} [AddCommMonoid Γ] [Ring R] [Algebra ℂ R] [CommRing A] [Algebra ℂ A]
    (T : ℤ → R →ₐ[ℂ] R) (ht : ∀ p q, Even (p-q) → T p = T q)
    (Q : Γ → R) (hq : ∀ p d, T p (Q d) = Q d)
    (hm : ∀ d e, Q (d+e) = Q d * Q e) (hc : ∀ d y, Commute (Q d) y)
    (a : A →ₐ[ℂ] R) (ha : ∀ p b, T p (a b) = a b) (hz : ∀ b y, Commute (a b) y)

include hq hm hc ha hz in
/-- Extract the central Novikov, sign and Laurent factors of an ordered product. -/
theorem bigJFixed_leg_product (h0 : Q 0 = 1) {s : ℕ}
    (d : Fin s → Γ) (v : Fin s → R) (y : Fin s → ℕ) (b : Fin s → A) (p : Fin s → ℤ) :
    (List.ofFn fun i => T (p i) (((-1 : ℂ)^y i) • (Q (d i) * (v i * a (b i))))).prod =
    ((-1 : ℂ)^(∑ i, y i)) • (Q (∑ i, d i) *
      ((List.ofFn fun i => T (p i) (v i)).prod * a (∏ i, b i))) := by
  induction s with
  | zero => simp [h0]
  | succ s ih =>
    rw [List.ofFn_succ,List.prod_cons,ih (fun i => d i.succ) (fun i => v i.succ)
      (fun i => y i.succ) (fun i => b i.succ) (fun i => p i.succ),map_smul,map_mul,hq,
      map_mul,ha,smul_mul_smul_comm,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.prod_univ_succ,
      pow_add,hm,map_mul,List.ofFn_succ,List.prod_cons]
    simp only [mul_assoc]
    rw [← mul_assoc (a (b 0)),(hz _ _).eq,mul_assoc,
      ← mul_assoc (T (p 0) (v 0)),← (hc _ _).eq,mul_assoc,
      ← mul_assoc (a (b 0)),(hz _ _).eq,mul_assoc]

include ht hq hm hc ha hz in
/-- For a fixed word, absorb the allocation sign into the reordered coefficient
product and cancel the two copies of the central descendant sign. -/
theorem bigJFixed_graph_scalar (h0 : Q 0 = 1) {s : ℕ} (d : Fin s → Γ)
    (v : Fin s → R) (K t : Fin s → ℕ) (b : Fin s → A) (W E : Fin s → ℤ)
    (hb : ∀ i, b i ≠ 0 → Even (E i - W i)) (last corr : A) (p q : ℤ)
    (hl : last ≠ 0 → Even (p-q)) (e D : Γ) (he : e + ∑ i, d i = D)
    (M S : ℂ) (inv k : ℕ) (hk : ∑ i, K i = k) (x : R)
    (hx : ((-1 : ℂ)^inv) • x =
      (List.ofFn fun i => T (∑ j, if j < i then W j else 0) (v i)).prod) :
    T p (((M * (-1 : ℂ)^k) • Q D) * x) *
      a ((S * (-1 : ℂ)^inv) • ((∏ i, b i) * last * corr)) =
    a last * T q (M • (((S * (-1 : ℂ)^(∑ i, t i)) • (Q e * a 1)) *
      ((List.ofFn fun i => T (∑ j, if j < i then E j else 0)
        (((-1 : ℂ)^(t i + K i)) • (Q (d i) * (v i * a (b i))))).prod * a corr))) := by
  rw [bigJFixed_leg_product T Q hq hm hc a ha hz h0, sum_add_distrib,hk]
  by_cases h : ∏ i, b i = 0
  · simp [h]
  by_cases hlast : last = 0
  · simp [hlast]
  have pref (i : Fin s) : T (∑ j, if j < i then E j else 0) =
      T (∑ j, if j < i then W j else 0) := by
    apply ht
    rw [← sum_sub_distrib]
    refine Finset.even_sum _ fun j _ => ?_
    split
    · exact hb j (fun hj => h (prod_eq_zero (mem_univ j) hj))
    · simp
  simp only [pref]
  rw [← hx,ht p q (hl hlast),← he,hm]
  simp only [map_mul,map_smul,hq,ha,map_one,mul_one,smul_mul_assoc,mul_smul_comm,
    smul_smul,mul_assoc,pow_add]
  rw [(hz last _).eq]
  conv_rhs => rw [(hz last _).eq]
  simp only [mul_assoc]
  congr 1
  have hs : ((-1 : ℂ)^(∑ i, t i))^2 = 1 := by rw [← pow_mul,mul_comm,pow_mul]; norm_num
  refine (mul_one _).symm.trans ?_
  conv_lhs => rhs; rw [← hs]
  ring

end HodgeAtoms
