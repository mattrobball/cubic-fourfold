module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Algebra.DualNumber
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Module.LinearMap.Polynomial
public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.Tactic

public section

open TrivSqZeroExt

namespace HodgeAtoms

/-- Evaluating a cubic over the dual numbers at a linear family `a + ε w` gives the same
coefficients as reading the `ε` coefficient of the polynomial over the binary polynomial
ring: for every monomial of degree three, the second coordinate of the coefficient of
the evaluation over the dual numbers is the coefficient of the same monomial in the
second component of the evaluation over the ring of dual numbers with binary polynomial
coefficients. -/
@[blueprint "dual_number_eval_coeff_snd"]
theorem dual_number_eval_coeff_snd
    {e : Fin 2 ⊕ Fin 4 ≃ Fin 6}
    (a w : Fin 4 → Fin 2 → ℂ)
    (Fpoly : MvPolynomial (Fin 6) ℂ) (i : Fin 4) :
    let P := MvPolynomial (Fin 2) ℂ
    let v : Fin 6 → P :=
      Sum.elim MvPolynomial.X (Matrix.toMvPolynomial (Matrix.of a)) ∘ e.symm
    let δ : Fin 6 → P :=
      Sum.elim (fun _ => 0) (Matrix.toMvPolynomial (Matrix.of w)) ∘ e.symm
    let u : Fin 6 → MvPolynomial (Fin 2) (DualNumber ℂ) := fun k =>
      ∑ j : Fin 2,
        MvPolynomial.C (TrivSqZeroExt.inl ((v k).coeff (Finsupp.single j 1)) +
          TrivSqZeroExt.inr ((δ k).coeff (Finsupp.single j 1))) * MvPolynomial.X j
    (MvPolynomial.eval₂Hom
      ((MvPolynomial.C : DualNumber ℂ →+* MvPolynomial (Fin 2) (DualNumber ℂ)).comp
        (algebraMap ℂ (DualNumber ℂ))) u Fpoly).coeff
        (Finsupp.single 0 (3 - i.val) + Finsupp.single 1 i.val) |>.snd =
    ((MvPolynomial.aeval
      (fun k => (TrivSqZeroExt.inl (v k) + TrivSqZeroExt.inr (δ k) :
        TrivSqZeroExt P P))
      (MvPolynomial.map (MvPolynomial.C : ℂ →+* P) Fpoly)).snd).coeff
        (Finsupp.single 0 (3 - i.val) + Finsupp.single 1 i.val) := by
  classical
  dsimp only
  set P : Type := MvPolynomial (Fin 2) ℂ with hP
  set v : Fin 6 → P :=
    Sum.elim MvPolynomial.X (Matrix.toMvPolynomial (Matrix.of a)) ∘ e.symm with hv
  set δ : Fin 6 → P :=
    Sum.elim (fun _ => 0) (Matrix.toMvPolynomial (Matrix.of w)) ∘ e.symm with hδ
  set u : Fin 6 → MvPolynomial (Fin 2) (DualNumber ℂ) := fun k =>
    ∑ j : Fin 2,
      MvPolynomial.C (TrivSqZeroExt.inl ((v k).coeff (Finsupp.single j 1)) +
        TrivSqZeroExt.inr ((δ k).coeff (Finsupp.single j 1))) * MvPolynomial.X j with hu
  let TS := TrivSqZeroExt P P
  let coeffBase : ℂ →+* TS :=
    (TrivSqZeroExt.inlHom P P).comp (algebraMap ℂ P)
  letI : Algebra ℂ TS := coeffBase.toAlgebra
  let epsTS : TS := TrivSqZeroExt.inr (1 : P)
  have hsq : epsTS * epsTS = 0 := by
    change (TrivSqZeroExt.inr (1 : P) : TS) * TrivSqZeroExt.inr (1 : P) = 0
    rw [TrivSqZeroExt.inr_mul_inr]
  have hcomm : ∀ a : ℂ, Commute epsTS ((Algebra.ofId ℂ TS) a) := by
    intro a
    rw [Commute]
    change (TrivSqZeroExt.inr (1 : P) : TS) *
        TrivSqZeroExt.inl (algebraMap ℂ P a) =
      TrivSqZeroExt.inl (algebraMap ℂ P a) *
        (TrivSqZeroExt.inr (1 : P) : TS)
    rw [TrivSqZeroExt.inr_mul_inl, TrivSqZeroExt.inl_mul_inr]
    simp [smul_eq_mul, op_smul_eq_mul, mul_comm]
  let coeffMap : DualNumber ℂ →+* TS :=
    (DualNumber.lift ⟨(Algebra.ofId ℂ TS, epsTS), hsq, hcomm⟩).toRingHom
  have coeffMap_apply (c : DualNumber ℂ) :
      coeffMap c = TrivSqZeroExt.inl (MvPolynomial.C c.fst) +
        TrivSqZeroExt.inr (MvPolynomial.C c.snd) := by
    change DualNumber.lift ⟨(Algebra.ofId ℂ TS, epsTS), hsq, hcomm⟩ c = _
    rw [DualNumber.lift_apply_apply]
    change coeffBase c.fst + coeffBase c.snd * epsTS = _
    have hbase : coeffBase = (TrivSqZeroExt.inlHom P P).comp
        (MvPolynomial.C : ℂ →+* P) := by
      apply RingHom.ext
      intro a
      change TrivSqZeroExt.inl ((algebraMap ℂ P) a) = TrivSqZeroExt.inl (MvPolynomial.C a)
      rw [MvPolynomial.algebraMap_eq]
    rw [hbase]
    dsimp only [epsTS]
    rw [RingHom.comp_apply, RingHom.comp_apply, TrivSqZeroExt.inlHom_apply,
      TrivSqZeroExt.inlHom_apply, TrivSqZeroExt.inl_mul_inr]
    simp [smul_eq_mul]
  let J : MvPolynomial (Fin 2) (DualNumber ℂ) →+* TS :=
    MvPolynomial.eval₂Hom coeffMap (fun j => TrivSqZeroExt.inl (MvPolynomial.X j))
  have hJmono (d : Fin 2 →₀ ℕ) (c : DualNumber ℂ) :
      J (MvPolynomial.monomial d c) =
        TrivSqZeroExt.inl (MvPolynomial.monomial d c.fst) +
        TrivSqZeroExt.inr (MvPolynomial.monomial d c.snd) := by
    rw [MvPolynomial.eval₂Hom_monomial]
    have hprod : (d.prod fun (j : Fin 2) (k : ℕ) =>
          (TrivSqZeroExt.inl (MvPolynomial.X j) : TS) ^ k) =
        TrivSqZeroExt.inl (MvPolynomial.monomial d (1 : ℂ)) := by
      have hmap : TrivSqZeroExt.inlHom P P
          (d.prod fun (j : Fin 2) (k : ℕ) => (MvPolynomial.X j : P) ^ k) =
          d.prod fun (j : Fin 2) (k : ℕ) =>
            (TrivSqZeroExt.inl (MvPolynomial.X j) : TS) ^ k := by
        simp only [Finsupp.prod, map_prod, map_pow, TrivSqZeroExt.inlHom_apply]
      rw [← hmap]
      congr 1
      simp only [Finsupp.prod]
      rw [MvPolynomial.prod_X_pow_eq_monomial]
      exact TrivSqZeroExt.inlHom_apply P P (MvPolynomial.monomial d (1 : ℂ))
    rw [hprod, coeffMap_apply]
    rw [add_mul, TrivSqZeroExt.inl_mul_inl, TrivSqZeroExt.inr_mul_inl]
    simp only [MvPolynomial.C_mul_monomial, mul_one]
    congr 1
    congr 1
    simp [op_smul_eq_mul, mul_comm, MvPolynomial.C_mul_monomial]
  have hJu (k : Fin 6) :
      J (u k) = TrivSqZeroExt.inl (v k) + TrivSqZeroExt.inr (δ k) := by
    obtain ⟨s, rfl⟩ := e.surjective k
    cases s with
    | inl j0 =>
      have hv' : v (e (Sum.inl j0)) = MvPolynomial.X j0 := by simp [v]
      have hδ' : δ (e (Sum.inl j0)) = 0 := by simp [δ]
      have hx : ∀ j : Fin 2,
          (MvPolynomial.X j0 : P).coeff (Finsupp.single j 1) =
            if j = j0 then (1 : ℂ) else 0 := by
        intro j
        rw [MvPolynomial.coeff_X]
        have h : Finsupp.single j0 1 = Finsupp.single j 1 ↔ j = j0 := by
          rw [Finsupp.single_left_inj (by norm_num)]
          exact eq_comm
        simp [h]
      have hz : ∀ j : Fin 2, ((0 : P)).coeff (Finsupp.single j 1) = 0 := by
        intro j; simp
      have hu_eq : u (e (Sum.inl j0)) = MvPolynomial.X j0 := by
        rw [hu]
        simp only [hv', hδ']
        have hterm (j : Fin 2) :
            MvPolynomial.C (TrivSqZeroExt.inl
              ((MvPolynomial.X j0 : P).coeff (Finsupp.single j 1)) +
              TrivSqZeroExt.inr (((0 : P)).coeff (Finsupp.single j 1))) *
              MvPolynomial.X j =
              if j = j0 then MvPolynomial.X j else 0 := by
          rw [hx j, hz j]
          by_cases hj : j = j0
          · simp only [TrivSqZeroExt.inr_zero, add_zero, if_pos hj]
            change MvPolynomial.C (TrivSqZeroExt.inl (1 : ℂ)) * MvPolynomial.X j =
              MvPolynomial.X j
            have hone : (TrivSqZeroExt.inl (1 : ℂ) : DualNumber ℂ) = 1 := rfl
            rw [hone]
            simp
          · simp only [if_neg hj]
            have hzero : (TrivSqZeroExt.inl (0 : ℂ) +
                TrivSqZeroExt.inr (0 : ℂ) : DualNumber ℂ) = 0 := by
              apply TrivSqZeroExt.ext <;> simp
            rw [hzero]
            simp
        simp only [hterm]
        rw [Finset.sum_eq_single j0]
        · simp
        · intro j _ hne
          simp [hne]
        · intro hj
          exact (hj (Finset.mem_univ j0)).elim
      rw [hu_eq]
      rw [hv']
      have hδ0 : δ (e (Sum.inl j0)) = 0 := hδ'
      rw [hδ0]
      change J (MvPolynomial.X j0) =
        TrivSqZeroExt.inl (MvPolynomial.X j0) + TrivSqZeroExt.inr (0 : P)
      rw [show J (MvPolynomial.X j0) =
          TrivSqZeroExt.inl (MvPolynomial.X j0) by simp [J]]
      simp
    | inr i0 =>
      have hv_coeff (j : Fin 2) :
          (v (e (Sum.inr i0))).coeff (Finsupp.single j 1) = a i0 j := by
        simp only [v, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inr,
          Matrix.toMvPolynomial, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
        rw [Finset.sum_eq_single j]
        · simp
        · intro j' _ hne
          have hneq : Finsupp.single j' 1 ≠ Finsupp.single j 1 := by
            intro h
            exact hne ((Finsupp.single_left_inj (a := j') (a' := j)
              (b := (1 : ℕ)) (by norm_num)).mp h)
          simp [hneq]
        · intro hj; exact (hj (Finset.mem_univ j)).elim
      have hδ_coeff (j : Fin 2) :
          (δ (e (Sum.inr i0))).coeff (Finsupp.single j 1) = w i0 j := by
        simp only [δ, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inr,
          Matrix.toMvPolynomial, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
        rw [Finset.sum_eq_single j]
        · simp
        · intro j' _ hne
          have hneq : Finsupp.single j' 1 ≠ Finsupp.single j 1 := by
            intro h
            exact hne ((Finsupp.single_left_inj (a := j') (a' := j)
              (b := (1 : ℕ)) (by norm_num)).mp h)
          simp [hneq]
        · intro hj; exact (hj (Finset.mem_univ j)).elim
      have hv_eq : v (e (Sum.inr i0)) =
          ∑ j : Fin 2, MvPolynomial.C (a i0 j) * MvPolynomial.X j := by
        simp only [v, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inr,
          Matrix.toMvPolynomial]
        refine Finset.sum_congr rfl fun j _ => ?_
        exact MvPolynomial.C_mul_X_eq_monomial.symm
      have hδ_eq : δ (e (Sum.inr i0)) =
          ∑ j : Fin 2, MvPolynomial.C (w i0 j) * MvPolynomial.X j := by
        simp only [δ, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inr,
          Matrix.toMvPolynomial]
        refine Finset.sum_congr rfl fun j _ => ?_
        exact MvPolynomial.C_mul_X_eq_monomial.symm
      have hu_eq : u (e (Sum.inr i0)) =
          ∑ j : Fin 2, MvPolynomial.C (TrivSqZeroExt.inl (a i0 j) +
            TrivSqZeroExt.inr (w i0 j)) * MvPolynomial.X j := by
        rw [hu]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hv_coeff, hδ_coeff]
      rw [hu_eq, hv_eq, hδ_eq, map_sum]
      have hterm (j : Fin 2) :
          J (MvPolynomial.C (TrivSqZeroExt.inl (a i0 j) +
              TrivSqZeroExt.inr (w i0 j)) * MvPolynomial.X j) =
            TrivSqZeroExt.inl (MvPolynomial.C (a i0 j) * MvPolynomial.X j) +
              TrivSqZeroExt.inr (MvPolynomial.C (w i0 j) * MvPolynomial.X j) := by
        simp only [MvPolynomial.C_mul_X_eq_monomial]
        rw [hJmono]
        simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr,
          TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr,
          add_zero, zero_add]
      rw [Finset.sum_congr rfl fun j _ => hterm j]
      simp only [Finset.sum_add_distrib]
      rw [← TrivSqZeroExt.inl_sum, ← TrivSqZeroExt.inr_sum]
  have hJQ :
      J (MvPolynomial.eval₂Hom
        ((MvPolynomial.C : DualNumber ℂ →+* MvPolynomial (Fin 2) (DualNumber ℂ)).comp
          (algebraMap ℂ (DualNumber ℂ))) u Fpoly) =
      MvPolynomial.aeval
        (fun k => TrivSqZeroExt.inl (v k) + TrivSqZeroExt.inr (δ k))
        (MvPolynomial.map (MvPolynomial.C : ℂ →+* P) Fpoly) := by
    rw [MvPolynomial.map_eval₂Hom]
    have hcoeff : J.comp ((MvPolynomial.C : DualNumber ℂ →+*
        MvPolynomial (Fin 2) (DualNumber ℂ)).comp (algebraMap ℂ (DualNumber ℂ))) =
        (algebraMap P TS).comp (MvPolynomial.C : ℂ →+* P) := by
      apply RingHom.ext
      intro c
      simp only [RingHom.comp_apply]
      change J (MvPolynomial.C ((algebraMap ℂ (DualNumber ℂ)) c)) =
        (algebraMap P TS) (MvPolynomial.C c)
      simp only [J, MvPolynomial.eval₂Hom_C]
      rw [show (algebraMap ℂ (DualNumber ℂ)) c = TrivSqZeroExt.inl c from rfl]
      rw [coeffMap_apply]
      rw [show (TrivSqZeroExt.inl c).fst = c from rfl,
        show (TrivSqZeroExt.inl c).snd = (0 : ℂ) from rfl]
      simp only [map_zero, TrivSqZeroExt.inr_zero, add_zero]
      change TrivSqZeroExt.inl (MvPolynomial.C c) =
        (algebraMap P TS) (MvPolynomial.C c)
      rw [show (algebraMap P TS) (MvPolynomial.C c) =
        TrivSqZeroExt.inl (MvPolynomial.C c) from rfl]
    have hfun : (fun i => J (u i)) =
        (fun k => TrivSqZeroExt.inl (v k) + TrivSqZeroExt.inr (δ k)) := by
      funext k; exact hJu k
    rw [MvPolynomial.aeval_def]
    change MvPolynomial.eval₂Hom (J.comp ((MvPolynomial.C : DualNumber ℂ →+*
        MvPolynomial (Fin 2) (DualNumber ℂ)).comp (algebraMap ℂ (DualNumber ℂ))))
        (fun i => J (u i)) Fpoly =
      MvPolynomial.eval₂Hom (algebraMap P TS)
        (fun k => TrivSqZeroExt.inl (v k) + TrivSqZeroExt.inr (δ k))
        (MvPolynomial.map (MvPolynomial.C : ℂ →+* P) Fpoly)
    rw [MvPolynomial.eval₂Hom_map_hom, hcoeff, hfun]
  have hcoeff_snd (p : MvPolynomial (Fin 2) (DualNumber ℂ)) (d : Fin 2 →₀ ℕ) :
      ((J p).snd).coeff d = (p.coeff d).snd := by
    conv_lhs => rw [MvPolynomial.as_sum p]
    rw [map_sum, TrivSqZeroExt.snd_sum]
    have hterm (e : Fin 2 →₀ ℕ) :
        (J (MvPolynomial.monomial e (p.coeff e))).snd =
          MvPolynomial.monomial e (p.coeff e).snd := by
      rw [hJmono]
      rw [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr]
      simp
    rw [MvPolynomial.coeff_sum]
    simp only [hterm, MvPolynomial.coeff_monomial]
    by_cases hd : d ∈ p.support
    · rw [Finset.sum_eq_single d]
      · simp
      · intro e _ hne
        split_ifs with h
        · first | exact (hne h).elim | exact (hne h.symm).elim
        · rfl
      · intro hnot
        exact (hnot hd).elim
    · have hzero : p.coeff d = 0 := by
        by_contra hne
        exact hd (MvPolynomial.mem_support_iff.mpr hne)
      rw [Finset.sum_eq_zero]
      · simp [hzero]
      · intro e he
        have hne : e ≠ d := fun h => hd (h ▸ he)
        split_ifs with h
        · first | exact (hne h).elim | exact (hne h.symm).elim
        · rfl
  rw [← hcoeff_snd _ (Finsupp.single 0 (3 - i.val) + Finsupp.single 1 i.val), hJQ]

end HodgeAtoms
