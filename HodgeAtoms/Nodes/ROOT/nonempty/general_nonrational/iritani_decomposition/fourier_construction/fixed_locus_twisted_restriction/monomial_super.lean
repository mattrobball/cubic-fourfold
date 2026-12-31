module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.equivariant_big_j_stage
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.euler_normalization.arity_cutoff
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.euler_normalization.novikov_completion.api

import HodgeAtoms.Nodes.«def».iritani.center_substitution.bridge.stage_family.api
import HodgeAtoms.Nodes.«def».iritani.center_substitution.substitution_kernel
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.stage_monomial
public noncomputable section
open scoped TensorProduct BigOperators
namespace HodgeAtoms
open QRR

/-- A stage monomial with its Laurent coefficient transforms by the character of its total bulk degree. Two such monomials commute with the corresponding Koszul sign. -/
theorem bigJFixed_monomial_super {Γ J : Type} [AddCommMonoid Γ] [LinearOrder J]
    (ω : Γ → ℝ) (degx : J → ℤ) (pos : J → ℕ) (degΓ : Γ →+ ℤ)
    (even : ∀ d, Even (degΓ d)) (n : ℕ) :
    let wt := fun m : J →₀ ℕ => m.sum (fun j k => (k : ℤ) * degx j)
    let val := fun d m a => eulerStageMonomial ω degx pos n d m *
      laurentToEulerStage ω degx pos n a
    (∀ d m a r, eulerStageTwist ω degx pos degΓ r n (val d m a) =
      ((-1 : ℂ) ^ (r * wt m)) • val d m a) ∧
    (∀ d m a e l b, val d m a * val e l b =
      ((-1 : ℂ) ^ (wt m * wt l)) • (val e l b * val d m a)) := by
  intro wt val
  let X := eulerPolyVar Γ degx
  let P := fun w : List J => (w.map X).prod
  let W := fun w : List J => (w.map degx).sum
  let L := fun m : J →₀ ℕ => m.toMultiset.sort (· ≤ ·)
  have hw (m) : W (L m) = wt m := sum_map_of_toMultiset_eq_int (L m) m degx (Multiset.sort_eq ..)
  have sign (u v : ℤ) : (-1 : ℂ) ^ (u*v) = if Odd u ∧ Odd v then -1 else 1 := by
    split_ifs with h
    · exact (h.1.mul h.2).neg_one_zpow
    · exact (Int.not_odd_iff_even.mp (mt Int.odd_mul.mp h)).neg_one_zpow
  have swap (i j) : X i * X j = ((-1 : ℂ) ^ (degx i * degx j)) • (X j * X i) := by
    rw [sign,← superSwapSign_def]
    exact eulerPolyVar_mul_anticomm degx i j
  have move (i) (v : List J) : X i * P v = ((-1 : ℂ) ^ (degx i * W v)) • (P v * X i) := by
    induction v with
    | nil => simp [P,W]
    | cons j v ih =>
      change X i * (X j * P v) = ((-1 : ℂ) ^ (degx i * (degx j + W v))) • (X j * P v * X i)
      rw [← mul_assoc,swap,smul_mul_assoc,mul_assoc,ih,mul_smul_comm,smul_smul,
        mul_add,zpow_add₀ (by simp),mul_assoc]
  have reorder (u v : List J) : P u * P v = ((-1 : ℂ) ^ (W u * W v)) • (P v * P u) := by
    induction u with
    | nil => simp [P,W]
    | cons i u ih =>
      change X i * P u * P v = ((-1 : ℂ) ^ ((degx i + W u) * W v)) • (P v * (X i * P u))
      rw [mul_assoc,ih,mul_smul_comm,← mul_assoc,move,smul_mul_assoc,smul_smul,
        add_mul,zpow_add₀ (by simp),mul_assoc,mul_comm ((-1 : ℂ) ^ (W u * W v))]
  have twist (r : ℤ) (u : List J) : eulerKoszulTwist degx degΓ r (P u) =
      ((-1 : ℂ) ^ (r * W u)) • P u := by
    have one (i) : eulerKoszulTwist degx degΓ r (X i) =
        ((-1 : ℂ) ^ (r * degx i)) • X i := by
      rw [sign]
      unfold X
      rw [eulerKoszulTwist_eulerPolyVar]
      rcases Int.even_or_odd r with h|h
      · simp [h.neg_one_zpow,Int.not_odd_iff_even.mpr h]
      · simp [h.neg_one_zpow,h]
    induction u with
    | nil => simp [P,W]
    | cons i u ih =>
      change eulerKoszulTwist degx degΓ r (X i * P u) =
        ((-1 : ℂ) ^ (r * (degx i + W u))) • (X i * P u)
      rw [map_mul,one,ih,smul_mul_smul_comm,mul_add,zpow_add₀ (by simp)]
  let mk := Ideal.Quotient.mk (novikovFiltration ω degx pos n)
  have ms (c : ℂ) (x : EulerPoly Γ degx) : mk (c • x) = c • mk x := by
    rw [Algebra.smul_def,Algebra.smul_def,map_mul]; rfl
  constructor
  · intro d m a r
    unfold val
    rw [map_mul,eulerStageTwist_laurentToEulerStage,eulerStageMonomial_def,
      eulerStageTwist_mk,map_mul,eulerKoszulTwist_eulerPolyMonomial,
      (show Even (r * degΓ d) from (even d).mul_left r).neg_one_zpow,one_smul,
      twist r (L m),hw,mul_smul_comm,ms,smul_mul_assoc]
  · intro d m a e l b
    have mon : eulerStageMonomial ω degx pos n d m * eulerStageMonomial ω degx pos n e l =
        ((-1 : ℂ) ^ (wt m * wt l)) •
        (eulerStageMonomial ω degx pos n e l * eulerStageMonomial ω degx pos n d m) := by
      let Q := eulerPolyMonomial Γ degx 0
      have central (d x) : Q d * x = x * Q d := eulerPolyMonomial_zero_commute degx d x
      rw [eulerStageMonomial_def, eulerStageMonomial_def]
      change mk (Q d * P (L m)) * mk (Q e * P (L l)) = ((-1 : ℂ) ^ (wt m * wt l)) •
        (mk (Q e * P (L l)) * mk (Q d * P (L m)))
      rw [← map_mul,← map_mul,← ms]
      congr 1
      rw [mul_assoc,← mul_assoc (P (L m)),← central e,mul_assoc (Q e),reorder,hw,hw,
        mul_smul_comm,mul_smul_comm,← mul_assoc (Q d),central d (Q e),mul_assoc,
        ← mul_assoc (Q d),central d (P (L l)),mul_assoc,mul_assoc]
    let R := laurentToEulerStage ω degx pos n
    have comm (a x) : R a * x = x * R a := (commute_laurentToEulerStage ω degx pos n a x).eq
    have regroup (x y : EulerStage ω degx pos n) (a b) :
        x * R a * (y * R b) = x * y * (R a * R b) := by
      rw [← mul_assoc, mul_assoc x (R a),comm a y,← mul_assoc,mul_assoc]
    unfold val
    rw [regroup,regroup _ _ b a,mon,smul_mul_assoc,comm a (R b)]
end HodgeAtoms
