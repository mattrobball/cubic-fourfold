module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.stage_monomial
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.sign
import HodgeAtoms.Nodes.«def».iritani.center_substitution.bridge.stage_family.api
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.super_monomials
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.koszul.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.euler_normalization.novikov_completion.api

public noncomputable section

open scoped BigOperators

namespace HodgeAtoms

open QRR

/-- In a stage of the `(Q, x)`-completion, multiplying the Koszul-twisted single bulk variables
along a word `w` gives the stage monomial of the multiset of `w`, multiplied by `(-1)` to the
pair-count of odd letters plus the inversion count of `w`. -/
@[blueprint "HodgeAtoms.eulerStage_word_prod_eq_monomial"]
theorem eulerStage_word_prod_eq_monomial
    {Γ J : Type} [AddCommMonoid Γ] [LinearOrder J]
    (ω : Γ → ℝ) (degx : J → ℤ) (pos : J → ℕ) (degΓ : Γ →+ ℤ)
    (qdeg : J → ℤ) (hqdeg : ∀ a, Odd (qdeg a) ↔ Odd (degx a))
    (n : ℕ) (w : List J) :
    let odd : J → Bool := fun a => decide (Odd (degx a))
    (List.ofFn fun j : Fin w.length =>
      eulerStageTwist ω degx pos degΓ
        (∑ l : Fin w.length, if l < j then qdeg (w.get l) else 0) n
        (eulerStageMonomial ω degx pos n 0 (Finsupp.single (w.get j) 1))).prod =
      ((-1 : ℂ) ^ (w.countP odd * (w.countP odd - 1) / 2 + monomialInversionCount odd w)) •
        eulerStageMonomial ω degx pos n 0 (Multiset.toFinsupp (w : Multiset J)) := by
  classical
  dsimp only
  let odd : J → Bool := fun a => decide (Odd (degx a))
  let I := novikovFiltration ω degx pos n
  let mkA : EulerPoly Γ degx →ₐ[ℂ] EulerStage ω degx pos n := Ideal.Quotient.mkₐ ℂ I
  let x : J → EulerStage ω degx pos n := fun a => mkA (eulerPolyVar Γ degx a)
  have hmk_eq : ∀ u : EulerPoly Γ degx, Ideal.Quotient.mk I u = mkA u := fun _ => rfl
  have hmon_eq : ∀ m : J →₀ ℕ,
      eulerStageMonomial ω degx pos n 0 m = superMonomial x m := by
    intro m
    rw [eulerStageMonomial_def, eulerPolyMonomial_zero, one_mul, hmk_eq,
      superMonomial_def, map_list_prod mkA, List.map_map]
    rfl
  have hsingle : ∀ a : J, eulerStageMonomial ω degx pos n 0 (Finsupp.single a 1) = x a := by
    intro a
    rw [hmon_eq]
    have h := superMonomial_add_single_of_le x 0 a (fun j hj => absurd rfl hj)
    simpa [superMonomial_zero] using h
  have hanticomm : ∀ a b : J, x a * x b = superSwapSign degx a b • (x b * x a) := by
    intro a b
    dsimp only [x]
    rw [← map_mul mkA, eulerPolyVar_mul_anticomm degx a b, map_smul, map_mul mkA]
  have htwist_x : ∀ (q : ℤ) (a : J),
      eulerStageTwist ω degx pos degΓ q n (x a) =
        (if Odd (degx a) then (-1 : ℂ) ^ q else 1) • x a := by
    intro q a
    dsimp only [x]
    rw [← hmk_eq, eulerStageTwist_mk, eulerKoszulTwist_eulerPolyVar]
    by_cases hodd : Odd (degx a)
    · rw [ite_eq_left hodd, ite_eq_left hodd, hmk_eq, map_smul, hmk_eq]
    · rw [ite_eq_right hodd, ite_eq_right hodd, one_smul, hmk_eq]
  have hlist_smul : ∀ {m : ℕ} (c : Fin m → ℂ) (v : Fin m → EulerStage ω degx pos n),
      (List.ofFn fun j : Fin m => c j • v j).prod =
        (∏ j : Fin m, c j) • (List.ofFn v).prod := by
    intro m
    induction m with
    | zero => intro c v; simp
    | succ m ih =>
      intro c v
      rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons,
        Fin.prod_univ_succ, ih (fun j => c j.succ) (fun j => v j.succ),
        smul_mul_smul_comm]
  have hbefore : ∀ (a : J) (l : List J),
      bulkBeforeExp degx a (Multiset.toFinsupp (l : Multiset J)) =
        l.countP (fun b => odd b && decide (b < a)) := by
    intro a l
    induction l with
    | nil => simp [bulkBeforeExp_def]
    | cons b l ih =>
      have htof : Multiset.toFinsupp ((b :: l : List J) : Multiset J) =
          Multiset.toFinsupp (l : Multiset J) + Finsupp.single b 1 := by
        rw [← Multiset.cons_coe, ← Multiset.singleton_add, map_add,
          Multiset.toFinsupp_singleton, add_comm]
      rw [htof, bulkBeforeExp_add, bulkBeforeExp_single_one, ih, List.countP_cons]
      by_cases hodd : Odd (degx b) <;> by_cases hlt : b < a <;>
        simp [odd, hodd, hlt, Nat.add_comm]
  have hprod_sign : ∀ (a : J) (l : List J),
      (∏ j : Fin l.length, if Odd (degx (l.get j)) then (-1 : ℂ) ^ (qdeg a) else 1) =
        (-1 : ℂ) ^ (if odd a then l.countP odd else 0) := by
    intro a l
    induction l with
    | nil => simp
    | cons b l ih =>
      change (∏ j : Fin (l.length + 1),
          if Odd (degx ((b :: l).get j)) then (-1 : ℂ) ^ (qdeg a) else 1) = _
      rw [Fin.prod_univ_succ]
      change (if Odd (degx b) then (-1 : ℂ) ^ (qdeg a) else 1) *
          (∏ j : Fin l.length, if Odd (degx (l.get j)) then (-1 : ℂ) ^ (qdeg a) else 1) = _
      rw [ih, List.countP_cons]
      by_cases ha : Odd (degx a)
      · have hqa : Odd (qdeg a) := (hqdeg a).mpr ha
        rw [Odd.neg_one_zpow hqa]
        by_cases hb : Odd (degx b)
        · simp [odd, ha, hb, pow_succ, mul_comm]
        · simp [odd, ha, hb]
      · have hqa : Even (qdeg a) := Int.not_odd_iff_even.mp (fun h => ha ((hqdeg a).mp h))
        rw [Even.neg_one_zpow hqa]
        simp [odd, ha]
  induction w with
  | nil =>
    rw [monomialInversionCount_eq_tails]
    simp [hmon_eq, superMonomial_zero]
  | cons a w' ih =>
    simp only [hsingle, hmon_eq] at ih ⊢
    rw [List.ofFn_succ, List.prod_cons]
    have hfirst_sum : (∑ l : Fin (a :: w').length,
        if l < 0 then qdeg ((a :: w').get l) else 0) = 0 := by
      refine Finset.sum_eq_zero fun l _ => ?_
      simp
    have hfirst : eulerStageTwist ω degx pos degΓ
        (∑ l : Fin (a :: w').length, if l < 0 then qdeg ((a :: w').get l) else 0) n
        (x ((a :: w').get 0)) = x a := by
      rw [hfirst_sum, htwist_x]
      simp
    rw [hfirst]
    have htail_eq : (fun j : Fin w'.length =>
        eulerStageTwist ω degx pos degΓ
          (∑ l : Fin (a :: w').length, if l < j.succ then qdeg ((a :: w').get l) else 0) n
          (x ((a :: w').get j.succ))) =
      fun j : Fin w'.length =>
        (if Odd (degx (w'.get j)) then (-1 : ℂ) ^ (qdeg a) else 1) •
          eulerStageTwist ω degx pos degΓ
            (∑ l : Fin w'.length, if l < j then qdeg (w'.get l) else 0) n
            (x (w'.get j)) := by
      funext j
      have hsum : (∑ l : Fin (a :: w').length,
            if l < j.succ then qdeg ((a :: w').get l) else 0) =
          qdeg a + ∑ l : Fin w'.length, if l < j then qdeg (w'.get l) else 0 := by
        change (∑ l : Fin (w'.length + 1),
            if l < j.succ then qdeg ((a :: w').get l) else 0) = _
        rw [Fin.sum_univ_succ]
        simp only [Fin.succ_pos, ite_true, Fin.succ_lt_succ_iff]
        rfl
      have hget : (a :: w').get j.succ = w'.get j := rfl
      rw [hsum, hget, htwist_x, htwist_x, smul_smul]
      by_cases hodd : Odd (degx (w'.get j))
      · rw [ite_eq_left hodd, ite_eq_left hodd, ite_eq_left hodd,
          zpow_add₀ (neg_ne_zero.mpr one_ne_zero)]
      · rw [ite_eq_right hodd, ite_eq_right hodd, ite_eq_right hodd, mul_one]
    rw [htail_eq, hlist_smul, hprod_sign a w', ih, smul_smul, mul_smul_comm,
      mul_superMonomial degx x hanticomm, smul_smul, hbefore a w']
    have htof : Multiset.toFinsupp ((a :: w' : List J) : Multiset J) =
        Multiset.toFinsupp (w' : Multiset J) + Finsupp.single a 1 := by
      rw [← Multiset.cons_coe, ← Multiset.singleton_add, map_add,
        Multiset.toFinsupp_singleton, add_comm]
    rw [htof]
    congr 1
    rw [← pow_add, ← pow_add]
    congr 1
    rw [List.countP_cons, monomialInversionCount_eq_tails odd (a :: w'), List.tails_cons,
      List.map_cons, List.sum_cons, ← monomialInversionCount_eq_tails odd w']
    by_cases ha : Odd (degx a)
    · have ha' : odd a = true := decide_eq_true ha
      simp only [ha, ha', decide_true, ite_true]
      change w'.countP odd + (w'.countP odd * (w'.countP odd - 1) / 2 +
          monomialInversionCount odd w') +
          w'.countP (fun b => odd b && decide (b < a)) =
        (w'.countP odd + 1) * (w'.countP odd + 1 - 1) / 2 +
          (w'.countP (fun b => odd b && decide (b < a)) + monomialInversionCount odd w')
      set c := w'.countP odd
      have htri : (c + 1) * c / 2 = c + c * (c - 1) / 2 := by
        cases c with
        | zero => simp
        | succ m =>
          have h1 : (m + 1 + 1) * (m + 1) = (m + 1) * m + 2 * (m + 1) := by ring
          rw [h1, Nat.add_sub_cancel, Nat.add_mul_div_left _ _ (by norm_num : 0 < 2)]
          omega
      rw [Nat.add_sub_cancel, htri]
      omega
    · have ha' : odd a = false := decide_eq_false ha
      simp only [ha, ha', decide_false, Bool.false_eq_true, ite_false, add_zero, zero_add]
      rfl

end HodgeAtoms
