module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.euler_normalization.euler_twist
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.super_monomials
public import HodgeAtoms.Nodes.change.descendant_bulk_coefficient
public import TauCeti.Algebra.Polynomial.Laurent.TensorProduct
import HodgeAtoms.Nodes.«def».iritani.center_substitution.bridge.word_sum
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.euler_normalization.euler_twist.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.euler_normalization.novikov_completion.api
import HodgeAtoms.Nodes.«def».iritani.center_substitution.bridge.word_helpers.api
import TauCeti.Algebra.Polynomial.Laurent.Coeff
import TauCeti.Data.Nat.Choose.Basic
import Mathlib.Data.Fin.Tuple.Finset
import HodgeAtoms.Nodes.change.descendant_bulk_coefficient.words.api

public section

open scoped Classical TensorProduct

namespace HodgeAtoms

open QRR

private lemma single_sum_repr {A : Type} [Ring A] (p : LaurentPolynomial A) :
    p = ∑ c ∈ p.coeff.support, AddMonoidAlgebra.single c (p.coeff c) := by
  apply AddMonoidAlgebra.coeff_inj.mp
  rw [AddMonoidAlgebra.coeff_sum]
  simp_rw [AddMonoidAlgebra.coeff_single]
  have h := Finsupp.sum_single p.coeff
  have h' : (∑ c ∈ p.coeff.support, Finsupp.single c (p.coeff c) : ℤ →₀ A) = p.coeff := by
    simpa [Finsupp.sum] using h
  conv_lhs => rw [← h']

private lemma C_T_sum_repr {A : Type} [Ring A] (p : LaurentPolynomial A) :
    p = ∑ c ∈ p.coeff.support, LaurentPolynomial.C (p.coeff c) * LaurentPolynomial.T c := by
  conv_lhs => rw [single_sum_repr p]
  refine Finset.sum_congr rfl fun c _ => ?_
  exact LaurentPolynomial.single_eq_C_mul_T (p.coeff c) c

private lemma sum_piFinset_snoc {α R : Type*} [DecidableEq α] [AddCommMonoid R] (q : ℕ)
    (s : Fin (q+1) → Finset α) (f : (Fin (q+1) → α) → R) :
    ∑ c ∈ Fintype.piFinset s, f c =
      ∑ c ∈ Fintype.piFinset (fun j : Fin q => s j.castSucc),
        ∑ x ∈ s (Fin.last q), f (Fin.snoc c x) := by
  classical
  have hs : s = Fin.snoc (fun j : Fin q => s j.castSucc) (s (Fin.last q)) := by
    funext j
    refine Fin.lastCases ?_ (fun j => ?_) j <;> simp
  conv_lhs => rw [hs]
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_nbij (fun p : (Fin q → α) × α => Fin.snoc p.1 p.2) ?_ ?_ ?_ ?_
  · intro p hp
    have hp' := hp
    simp only [Finset.mem_product, Fintype.mem_piFinset] at hp'
    obtain ⟨hp1, hp2⟩ := hp'
    rw [Fin.snoc_mem_piFinset_snoc]
    exact ⟨hp2, Fintype.mem_piFinset.mpr hp1⟩
  · intro p hp q hq hpq
    exact Prod.ext (Fin.snoc_inj.mp hpq).1 (Fin.snoc_inj.mp hpq).2
  · intro c hc
    have hc' := Fintype.mem_piFinset.mp hc
    refine ⟨(Fin.init c, c (Fin.last q)), ?_, ?_⟩
    · refine Finset.mem_product.mpr ⟨?_, ?_⟩
      · rw [Fintype.mem_piFinset]
        intro j
        have h := hc' j.castSucc
        simp only [Fin.snoc_castSucc] at h
        exact h
      · have h := hc' (Fin.last q)
        simpa using h
    · exact Fin.snoc_init_self c
  · intro p hp
    rfl

private lemma prod_list_ofFn_eq_sum {A : Type} [Ring A] {q : ℕ}
    (P : Fin q → LaurentPolynomial A) :
    (List.ofFn fun j => P j).prod =
      ∑ c ∈ Fintype.piFinset (fun j : Fin q => (P j).coeff.support),
        AddMonoidAlgebra.single (∑ j : Fin q, c j)
          (List.ofFn fun j => (P j).coeff (c j)).prod := by
  classical
  induction q with
  | zero =>
    simp [Fintype.piFinset]
  | succ q ih =>
    rw [List.ofFn_succ_last, List.prod_append, List.prod_singleton]
    rw [ih (fun j : Fin q => P j.castSucc)]
    rw [single_sum_repr (P (Fin.last q))]
    rw [Finset.sum_mul]
    rw [Finset.sum_congr rfl fun c hc => by rw [Finset.mul_sum]]
    rw [sum_piFinset_snoc q (fun j : Fin (q+1) => (P j).coeff.support)
      (fun c => AddMonoidAlgebra.single (∑ j : Fin (q+1), c j)
        (List.ofFn fun j => (P j).coeff (c j)).prod)]
    refine Finset.sum_congr rfl fun c hc => Finset.sum_congr rfl fun x hx => ?_
    rw [AddMonoidAlgebra.single_mul_single]
    have h1 : (∑ j : Fin (q+1), (Fin.snoc c x : Fin (q+1) → ℤ) j) =
        (∑ j : Fin q, c j) + x := by
      rw [Fin.sum_univ_castSucc]
      simp
    have h2 : (List.ofFn fun j : Fin (q+1) =>
        (P j).coeff ((Fin.snoc c x : Fin (q+1) → ℤ) j)).prod =
        (List.ofFn fun j : Fin q => (P j.castSucc).coeff (c j)).prod *
          (P (Fin.last q)).coeff x := by
      rw [List.ofFn_succ_last, List.prod_append, List.prod_singleton]
      simp
    rw [h1, h2]

private lemma coeff_prod_fin {A : Type} [Ring A] {q : ℕ}
    (P : Fin q → LaurentPolynomial A) (a : ℤ) :
    ((List.ofFn fun j => P j).prod).coeff a =
      ∑ c ∈ Fintype.piFinset (fun j : Fin q => (P j).coeff.support),
        if (∑ j : Fin q, c j) = a then
          (List.ofFn fun j => (P j).coeff (c j)).prod else 0 := by
  classical
  conv_lhs => rw [prod_list_ofFn_eq_sum P]
  rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun c hc => ?_
  rw [AddMonoidAlgebra.coeff_single]
  by_cases h : (∑ j : Fin q, c j) = a <;> simp [h]

private lemma eulerStageCorrelator_snoc
    {Γ Γ' J H I : Type} [AddCommMonoid Γ'] [LinearOrder J] [Ring H] [Algebra ℂ H]
    [Fintype I]
    (ω : Γ' → ℝ) (degx : J → ℤ) (pos : J → ℕ) (degΓ : Γ' →+ ℤ)
    (corr : ∀ m : ℕ, Γ → (Fin m → H) → (Fin m → ℕ) → LaurentPolynomial ℂ)
    (φ : Module.Basis I ℂ H) (deg : I → ℕ) (n : ℕ)
    (d : Γ) (q : ℕ) (k : Fin q → ℕ) (i : I) (k₀ : ℕ)
    (t : EulerLoopStage ω degx pos H n) :
    eulerStageCorrelator ω degx pos degΓ corr φ deg n d
      (Fin.snoc (fun j : Fin q => eulerLoopCoeff ω degx pos H n (k j : ℤ) t)
        ((1 : EulerStage ω degx pos n) ⊗ₜ[ℂ] φ i))
      (Fin.snoc (α := fun _ => ℕ) k k₀)
    = ∑ w : Fin q → I,
        (List.ofFn fun j : Fin q =>
          eulerStageTwist ω degx pos degΓ
            (∑ l : Fin q, if l < j then (deg (w l) : ℤ) else 0) n
            ((φ.baseChange (EulerStage ω degx pos n)).repr
              (eulerLoopCoeff ω degx pos H n (k j : ℤ) t) (w j))).prod *
        laurentToEulerStage ω degx pos n
          (corr (q+1) d (Fin.snoc (α := fun _ => H) (fun j => φ (w j)) (φ i))
            (Fin.snoc (α := fun _ => ℕ) k k₀)) := by
  classical
  let S := EulerStage ω degx pos n
  let term : (Fin (q+1) → I) → S := fun x =>
    (List.ofFn fun j : Fin (q+1) =>
      eulerStageTwist ω degx pos degΓ
        (∑ l : Fin (q+1), if l < j then (deg (x l) : ℤ) else 0) n
        ((φ.baseChange S).repr
          ((Fin.snoc (α := fun _ : Fin (q+1) => S ⊗[ℂ] H)
            (fun j : Fin q => eulerLoopCoeff ω degx pos H n (k j : ℤ) t)
            ((1 : S) ⊗ₜ[ℂ] φ i)) j) (x j))).prod *
      laurentToEulerStage ω degx pos n
        (corr (q+1) d (fun j => φ (x j)) (Fin.snoc (α := fun _ => ℕ) k k₀))
  have hdef : eulerStageCorrelator ω degx pos degΓ corr φ deg n d
      (Fin.snoc (fun j : Fin q => eulerLoopCoeff ω degx pos H n (k j : ℤ) t)
        ((1 : S) ⊗ₜ[ℂ] φ i))
      (Fin.snoc (α := fun _ => ℕ) k k₀) = ∑ x : Fin (q+1) → I, term x := by
    rw [eulerStageCorrelator_def]
  rw [hdef]
  have hsum1 : (∑ x : Fin (q+1) → I, term x) =
      ∑ a : I, ∑ w : Fin q → I, term (Fin.snoc w a) := by
    calc (∑ x : Fin (q+1) → I, term x)
        = ∑ p : I × (Fin q → I), term (Fin.snoc p.2 p.1) := by
          refine Fintype.sum_equiv (Fin.snocEquiv (fun _ : Fin (q+1) => I)).symm
            (fun x => term x) (fun p : I × (Fin q → I) => term (Fin.snoc p.2 p.1)) ?_
          intro x
          simp only [Fin.snocEquiv_symm_apply]
          rw [show Fin.snoc (Fin.init x) (x (Fin.last q)) = x from Fin.snoc_init_self x]
      _ = ∑ a : I, ∑ w : Fin q → I, term (Fin.snoc w a) := by
          rw [Fintype.sum_prod_type]
  rw [hsum1]
  rw [Finset.sum_eq_single i]
  · refine Finset.sum_congr rfl fun w hw => ?_
    simp only [term]
    have hlast : (φ.baseChange S).repr
        ((1 : S) ⊗ₜ[ℂ] φ i) i = (1 : S) := by
      rw [Module.Basis.baseChange_repr_tmul, Module.Basis.repr_self]
      simp [Algebra.smul_def]
    rw [List.ofFn_succ_last, List.prod_append, List.prod_singleton]
    simp only [Fin.snoc_last]
    have hlasttw : eulerStageTwist ω degx pos degΓ
        (∑ l : Fin (q+1),
          if l < Fin.last q then
            (deg ((Fin.snoc (α := fun _ : Fin (q+1) => I) w i) l) : ℤ) else 0) n
        ((φ.baseChange S).repr ((1 : S) ⊗ₜ[ℂ] φ i) i) = 1 := by
      rw [hlast]
      simp
    rw [hlasttw, mul_one]
    congr 1
    · apply congrArg List.prod
      apply List.ofFn_inj.mpr
      funext j
      have hexp : (∑ l : Fin (q+1),
            if l < j.castSucc then
              (deg ((Fin.snoc (α := fun _ : Fin (q+1) => I) w i) l) : ℤ) else 0) =
          ∑ l : Fin q, if l < j then (deg (w l) : ℤ) else 0 := by
        rw [Fin.sum_univ_castSucc]
        have h0 : ¬ (Fin.last q < j.castSucc) := by
          exact not_lt.mpr (le_of_lt (Fin.castSucc_lt_last j))
        simp [h0]
      simp only [Fin.snoc_castSucc]
      rw [hexp]
    · have hfun : (fun j => φ ((Fin.snoc (α := fun _ : Fin (q+1) => I) w i) j)) =
          Fin.snoc (α := fun _ => H) (fun j => φ (w j)) (φ i) := by
        funext j
        refine Fin.lastCases ?_ (fun j => ?_) j <;> simp
      rw [hfun]
  · intro a ha hne
    refine Finset.sum_eq_zero fun w hw => ?_
    simp only [term]
    have hlast0 : (φ.baseChange S).repr
        ((1 : S) ⊗ₜ[ℂ] φ i) a = 0 := by
      rw [Module.Basis.baseChange_repr_tmul, Module.Basis.repr_self_apply]
      simp [Ne.symm hne]
    rw [List.ofFn_succ_last, List.prod_append, List.prod_singleton]
    simp only [Fin.snoc_last]
    have hlasttw : eulerStageTwist ω degx pos degΓ
        (∑ l : Fin (q+1),
          if l < Fin.last q then
            (deg ((Fin.snoc (α := fun _ : Fin (q+1) => I) w a) l) : ℤ) else 0) n
        ((φ.baseChange S).repr ((1 : S) ⊗ₜ[ℂ] φ i) a) = 0 := by
      rw [hlast0]
      simp
    rw [hlasttw, mul_zero, zero_mul]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

private def twistProd : ℤ → List ℤ → ℂ
  | _, [] => 1
  | acc, d :: rest =>
      (if Odd acc ∧ Odd d then (-1 : ℂ) else 1) * twistProd (acc + d) rest

private lemma twistProd_shift (acc : ℤ) (L : List ℤ) :
    twistProd acc L =
      (if Odd acc then
        (-1 : ℂ) ^ (L.countP (fun d => decide (Odd d))) else 1) *
        twistProd 0 L := by
  induction L generalizing acc with
  | nil => by_cases h : Odd acc <;> simp [twistProd, h]
  | cons d rest ih =>
    rw [show twistProd acc (d :: rest) =
      (if Odd acc ∧ Odd d then (-1 : ℂ) else 1) * twistProd (acc + d) rest from rfl]
    rw [ih (acc + d)]
    have hzero : ¬ Odd (0 : ℤ) := Int.not_odd_zero
    have h1 : twistProd 0 (d :: rest) =
        (if Odd d then
          (-1 : ℂ) ^ (rest.countP (fun d => decide (Odd d))) else 1) *
          twistProd 0 rest := by
      rw [show twistProd 0 (d :: rest) =
        (if Odd (0 : ℤ) ∧ Odd d then (-1 : ℂ) else 1) * twistProd (0 + d) rest from rfl]
      rw [if_neg (fun h => hzero h.1), one_mul, zero_add, ih d]
    rw [h1]
    have hscalar :
        (if Odd acc ∧ Odd d then (-1 : ℂ) else 1) *
          (if Odd (acc + d) then
            (-1 : ℂ) ^ (rest.countP (fun d => decide (Odd d))) else 1)
        = (if Odd acc then
            (-1 : ℂ) ^ ((rest.countP (fun d => decide (Odd d))) +
              (if decide (Odd d) then 1 else 0)) else 1) *
          (if Odd d then
            (-1 : ℂ) ^ (rest.countP (fun d => decide (Odd d))) else 1) := by
      by_cases ha : Odd acc <;> by_cases hd : Odd d
      · have hnot : ¬ Odd (acc + d) := Int.not_odd_iff_even.mpr (Odd.add_odd ha hd)
        have hdec : decide (Odd d) = true := by simpa using hd
        rw [show (if Odd acc ∧ Odd d then (-1 : ℂ) else 1) = -1 from by simp [ha, hd]]
        rw [show (if Odd (acc + d) then (-1 : ℂ) ^ _ else 1) = 1 from by simp [hnot]]
        rw [show (if Odd acc then (-1 : ℂ) ^ _ else 1) = (-1 : ℂ) ^
          ((rest.countP (fun d => decide (Odd d))) + 1) from by simp [ha, hdec]]
        rw [show (if Odd d then (-1 : ℂ) ^ _ else 1) = (-1 : ℂ) ^
          (rest.countP (fun d => decide (Odd d))) from by simp [hd]]
        rw [← pow_add]
        have hr : (rest.countP (fun d => decide (Odd d))) + 1 +
            (rest.countP (fun d => decide (Odd d))) =
            2 * (rest.countP (fun d => decide (Odd d))) + 1 := by omega
        rw [hr, pow_succ, pow_mul]
        norm_num
      · have hsum : Odd (acc + d) := Odd.add_even ha (Int.not_odd_iff_even.mp hd)
        simp [ha, hd, hsum]
      · have hsum : Odd (acc + d) := Even.add_odd (Int.not_odd_iff_even.mp ha) hd
        simp [ha, hd, hsum]
      · have hnot : ¬ Odd (acc + d) :=
          Int.not_odd_iff_even.mpr
            (Even.add (Int.not_odd_iff_even.mp ha) (Int.not_odd_iff_even.mp hd))
        simp [ha, hd, hnot]
    calc
      (if Odd acc ∧ Odd d then (-1 : ℂ) else 1) *
          ((if Odd (acc + d) then
            (-1 : ℂ) ^ (rest.countP (fun d => decide (Odd d))) else 1) *
            twistProd 0 rest)
        = ((if Odd acc ∧ Odd d then (-1 : ℂ) else 1) *
            (if Odd (acc + d) then
              (-1 : ℂ) ^ (rest.countP (fun d => decide (Odd d))) else 1)) *
            twistProd 0 rest := by rw [mul_assoc]
      _ = ((if Odd acc then
            (-1 : ℂ) ^ ((rest.countP (fun d => decide (Odd d))) +
              (if decide (Odd d) then 1 else 0)) else 1) *
            (if Odd d then
              (-1 : ℂ) ^ (rest.countP (fun d => decide (Odd d))) else 1)) *
            twistProd 0 rest := by rw [hscalar]
      _ = (if Odd acc then
            (-1 : ℂ) ^ ((rest.countP (fun d => decide (Odd d))) +
              (if decide (Odd d) then 1 else 0)) else 1) *
            ((if Odd d then
              (-1 : ℂ) ^ (rest.countP (fun d => decide (Odd d))) else 1) *
              twistProd 0 rest) := by rw [mul_assoc]
      _ = _ := by simp only [List.countP_cons]

private lemma twistProd_zero_choose (L : List ℤ) :
    twistProd 0 L =
      (-1 : ℂ) ^ (L.countP (fun d => decide (Odd d))).choose 2 := by
  induction L with
  | nil => simp [twistProd]
  | cons d rest ih =>
    have hzero : ¬ Odd (0 : ℤ) := Int.not_odd_zero
    rw [show twistProd 0 (d :: rest) =
      (if Odd (0 : ℤ) ∧ Odd d then (-1 : ℂ) else 1) * twistProd (0 + d) rest from rfl]
    rw [if_neg (fun h => hzero h.1), one_mul, zero_add]
    rw [twistProd_shift d rest, List.countP_cons]
    by_cases hd : Odd d
    · have hdec : decide (Odd d) = true := by simpa using hd
      have hR : rest.countP (fun d => decide (Odd d)) +
          (if decide (Odd d) then 1 else 0) =
          rest.countP (fun d => decide (Odd d)) + 1 := by simp [hdec]
      rw [hR, Nat.succ_choose_two, if_pos hd, ih, ← pow_add]
      rw [show rest.countP (fun d => decide (Odd d)) +
          (rest.countP (fun d => decide (Odd d))).choose 2 =
          (rest.countP (fun d => decide (Odd d))).choose 2 +
          rest.countP (fun d => decide (Odd d)) by omega]
    · have hdec : decide (Odd d) = false := by simp [hd]
      simp [hd, ih]

private lemma twistProd_zero (L : List ℤ) :
    twistProd 0 L =
      (-1 : ℂ) ^ ((L.countP (fun d => decide (Odd d))) *
        ((L.countP (fun d => decide (Odd d))) - 1) / 2) := by
  rw [twistProd_zero_choose, Nat.choose_two_right]

private lemma prod_twist_eq_twistProd_aux {I : Type} (deg : I → ℕ) (q : ℕ)
    (w : Fin q → I) (acc : ℤ) :
    (List.ofFn fun j : Fin q =>
      (if Odd (acc + ∑ l : Fin q, if l < j then (deg (w l) : ℤ) else 0) ∧
           Odd (deg (w j)) then (-1 : ℂ) else 1)).prod
    = twistProd acc (List.ofFn fun j : Fin q => (deg (w j) : ℤ)) := by
  induction q generalizing acc with
  | zero => simp [twistProd]
  | succ q ih =>
    rw [List.ofFn_succ, List.prod_cons]
    rw [show twistProd acc (List.ofFn fun j : Fin (q+1) => (deg (w j) : ℤ)) =
        (if Odd acc ∧ Odd (deg (w 0)) then (-1 : ℂ) else 1) *
          twistProd (acc + (deg (w 0) : ℤ))
            (List.ofFn fun j : Fin q => (deg (w j.succ) : ℤ)) from by
      rw [List.ofFn_succ]
      simp [twistProd]]
    have hs0 : (∑ l : Fin (q+1), if l < (0 : Fin (q+1)) then
        (deg (w l) : ℤ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun l _ => ?_
      simp
    have hs_succ : ∀ j : Fin q,
        (∑ l : Fin (q+1), if l < j.succ then (deg (w l) : ℤ) else 0) =
        (deg (w 0) : ℤ) +
          ∑ l : Fin q, if l < j then (deg (w l.succ) : ℤ) else 0 := by
      intro j
      rw [Fin.sum_univ_succ, if_pos (Fin.succ_pos j)]
      congr 1
      refine Finset.sum_congr rfl fun l _ => ?_
      simp [Fin.succ_lt_succ_iff]
    have hfirst : (if Odd (acc + ∑ l : Fin (q+1),
          if l < (0 : Fin (q+1)) then (deg (w l) : ℤ) else 0) ∧
        Odd (deg (w 0)) then (-1 : ℂ) else 1) =
        (if Odd acc ∧ Odd (deg (w 0)) then (-1 : ℂ) else 1) := by
      rw [hs0, add_zero]
    rw [hfirst]
    congr 1
    have htail : (List.ofFn fun j : Fin q =>
        (if Odd (acc + ∑ l : Fin (q+1), if l < j.succ then (deg (w l) : ℤ) else 0) ∧
             Odd (deg (w j.succ)) then (-1 : ℂ) else 1)).prod =
        (List.ofFn fun j : Fin q =>
        (if Odd ((acc + (deg (w 0) : ℤ)) +
              ∑ l : Fin q, if l < j then (deg (w l.succ) : ℤ) else 0) ∧
             Odd (deg (w j.succ)) then (-1 : ℂ) else 1)).prod := by
      refine congrArg List.prod (List.ofFn_inj.mpr (funext fun j => ?_))
      have harg : acc + (∑ l : Fin (q+1),
            if l < j.succ then (deg (w l) : ℤ) else 0) =
          (acc + (deg (w 0) : ℤ)) +
            ∑ l : Fin q, if l < j then (deg (w l.succ) : ℤ) else 0 := by
        rw [hs_succ j, add_assoc]
      rw [harg]
    rw [htail]
    exact ih (fun j : Fin q => w j.succ) (acc + (deg (w 0) : ℤ))

private lemma prod_inner_sign {I : Type} (deg : I → ℕ) (q : ℕ) (w : Fin q → I) :
    (List.ofFn fun j : Fin q =>
      (if Odd (∑ l : Fin q, if l < j then (deg (w l) : ℤ) else 0) ∧
           Odd (deg (w j)) then (-1 : ℂ) else 1)).prod
    = (-1 : ℂ) ^ (((List.ofFn fun j : Fin q => decide (Odd (deg (w j)))).countP id) *
        (((List.ofFn fun j : Fin q => decide (Odd (deg (w j)))).countP id) - 1) / 2) := by
  have h := prod_twist_eq_twistProd_aux deg q w 0
  simp only [zero_add] at h
  rw [h, twistProd_zero]
  congr 1
  rw [List.countP_ofFn, List.countP_ofFn]
  simp

private lemma prod_map_bool (s : ℂ) (l : List Bool) :
    (l.map fun b => if b then s else 1).prod = s ^ (l.countP id) := by
  induction l with
  | nil => simp
  | cons b rest ih =>
    rw [List.map_cons, List.prod_cons, List.countP_cons, ih]
    by_cases hb : b
    · simp [hb, pow_succ, mul_comm]
    · simp [hb]

private lemma prod_outer_sign (q : ℕ) (d : ℕ) (β : Fin q → Bool) :
    (List.ofFn fun j : Fin q =>
      (if Odd d ∧ β j = true then (-1 : ℂ) else 1)).prod
      = (-1 : ℂ) ^ ((List.ofFn β).countP id * d) := by
  have hmap : (List.ofFn fun j : Fin q =>
      (if Odd d ∧ β j = true then (-1 : ℂ) else 1)) =
      (List.ofFn β).map (fun b : Bool => if Odd d ∧ b = true then (-1 : ℂ) else 1) := by
    rw [← List.ofFn_comp']
  rw [hmap]
  by_cases hd : Odd d
  · have hf : (fun b : Bool => if Odd d ∧ b = true then (-1 : ℂ) else 1) =
        (fun b : Bool => if b then (-1 : ℂ) else 1) := by
      funext b
      by_cases hb : b <;> simp [hb, hd]
    rw [hf, prod_map_bool]
    obtain ⟨k, rfl⟩ := hd
    rw [show (List.ofFn β).countP id * (2 * k + 1) =
        (List.ofFn β).countP id + 2 * ((List.ofFn β).countP id * k) by ring,
      pow_add, pow_mul]
    norm_num
  · have hf : (fun b : Bool => if Odd d ∧ b = true then (-1 : ℂ) else 1) =
        (fun _ : Bool => (1 : ℂ)) := by
      funext b
      by_cases hb : b <;> simp [hb, hd]
    rw [hf]
    simp only [List.map_const', List.prod_replicate, one_pow]
    obtain ⟨k, rfl⟩ := Nat.not_odd_iff_even.mp hd
    rw [show (List.ofFn β).countP id * (k + k) =
        2 * ((List.ofFn β).countP id * k) by ring, pow_mul]
    norm_num

private lemma prod_outer_sign_nat {I : Type} (deg : I → ℕ) (d : ℕ) (q : ℕ) (w : Fin q → I) :
    (List.ofFn fun j : Fin q =>
      (if Odd (d : ℤ) ∧ Odd (deg (w j)) then (-1 : ℂ) else 1)).prod
      = (-1 : ℂ) ^ (((List.ofFn fun j : Fin q => decide (Odd (deg (w j)))).countP id) * d) := by
  have h := prod_outer_sign q d (fun j : Fin q => decide (Odd (deg (w j))))
  calc (List.ofFn fun j : Fin q =>
      (if Odd (d : ℤ) ∧ Odd (deg (w j)) then (-1 : ℂ) else 1)).prod
      = (List.ofFn fun j : Fin q =>
        (if Odd d ∧ (decide (Odd (deg (w j))) = true) then (-1 : ℂ) else 1)).prod := by
          refine congrArg List.prod (List.ofFn_inj.mpr (funext fun j => ?_))
          have hdj : Odd (d : ℤ) ↔ Odd d := Int.odd_natCast d
          exact if_congr ⟨fun h => ⟨hdj.mp h.1, by simpa using h.2⟩,
            fun h => ⟨hdj.mpr h.1, by simpa using h.2⟩⟩ rfl rfl
    _ = (-1 : ℂ) ^ (((List.ofFn fun j : Fin q => decide (Odd (deg (w j)))).countP id) * d) := h

private lemma prod_ofFn_smul {A : Type} [Ring A] [Algebra ℂ A] {q : ℕ}
    (c : Fin q → ℂ) (x : Fin q → A) :
    (List.ofFn fun j => c j • x j).prod =
      (List.ofFn c).prod • (List.ofFn fun j => x j).prod := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ,
      List.prod_cons, List.prod_cons, List.prod_cons]
    rw [show (c 0 • x 0) *
        (List.ofFn fun j : Fin q => c j.succ • x j.succ).prod =
        (c 0 • x 0) * ((List.ofFn fun j : Fin q => c j.succ).prod •
          (List.ofFn fun j : Fin q => x j.succ).prod) from by
      rw [ih (fun j : Fin q => c j.succ) (fun j : Fin q => x j.succ)]]
    rw [smul_mul_smul_comm]

private lemma eulerStageTwist_correlator
    {Γ Γ' J H I : Type} [AddCommMonoid Γ'] [LinearOrder J] [Ring H] [Algebra ℂ H]
    [Fintype I]
    (ω : Γ' → ℝ) (degx : J → ℤ) (pos : J → ℕ) (degΓ : Γ' →+ ℤ)
    (corr : ∀ m : ℕ, Γ → (Fin m → H) → (Fin m → ℕ) → LaurentPolynomial ℂ)
    (φ : Module.Basis I ℂ H) (deg : I → ℕ) (n : ℕ)
    (t : EulerLoopStage ω degx pos H n)
    (hpar : ∀ i' (k' : ℕ) (r : ℤ),
      eulerStageTwist ω degx pos degΓ r n
        ((φ.baseChange (EulerStage ω degx pos n)).repr
          (eulerLoopCoeff ω degx pos H n (k' : ℤ) t) i') =
      (if Odd r ∧ Odd (deg i') then (-1 : ℂ) else 1) •
        (φ.baseChange (EulerStage ω degx pos n)).repr
          (eulerLoopCoeff ω degx pos H n (k' : ℤ) t) i')
    (q : ℕ) (d : Γ) (k : Fin q → ℕ) (i : I) (k₀ : ℕ) :
    eulerStageTwist ω degx pos degΓ (deg i : ℤ) n
      (eulerStageCorrelator ω degx pos degΓ corr φ deg n d
        (Fin.snoc (fun j : Fin q => eulerLoopCoeff ω degx pos H n (k j : ℤ) t)
          ((1 : EulerStage ω degx pos n) ⊗ₜ[ℂ] φ i))
        (Fin.snoc (α := fun _ => ℕ) k k₀))
    = ∑ w : Fin q → I,
        ((-1 : ℂ) ^ (((List.ofFn fun j : Fin q => decide (Odd (deg (w j)))).countP id) *
            (deg i)) *
          (-1 : ℂ) ^ (((List.ofFn fun j : Fin q => decide (Odd (deg (w j)))).countP id) *
            (((List.ofFn fun j : Fin q => decide (Odd (deg (w j)))).countP id) - 1) / 2)) •
          ((List.ofFn fun j : Fin q =>
            (φ.baseChange (EulerStage ω degx pos n)).repr
              (eulerLoopCoeff ω degx pos H n (k j : ℤ) t) (w j)).prod *
            laurentToEulerStage ω degx pos n
              (corr (q+1) d (Fin.snoc (α := fun _ => H) (fun j => φ (w j)) (φ i))
                (Fin.snoc (α := fun _ => ℕ) k k₀))) := by
  classical
  let S := EulerStage ω degx pos n
  let T : S →ₐ[ℂ] S := eulerStageTwist ω degx pos degΓ (deg i : ℤ) n
  let coord : (Fin q → ℕ) → (Fin q → I) → (Fin q → S) := fun k w j =>
    (φ.baseChange S).repr (eulerLoopCoeff ω degx pos H n (k j : ℤ) t) (w j)
  let cum : (Fin q → I) → Fin q → ℤ := fun w j =>
    ∑ l : Fin q, if l < j then (deg (w l) : ℤ) else 0
  have hTw : ∀ (w : Fin q → I) (j : Fin q),
      T (eulerStageTwist ω degx pos degΓ (cum w j) n (coord k w j)) =
        ((if Odd (cum w j) ∧ Odd (deg (w j)) then (-1 : ℂ) else 1) *
          (if Odd (deg i : ℤ) ∧ Odd (deg (w j)) then (-1 : ℂ) else 1)) •
          coord k w j := by
    intro w j
    rw [hpar (w j) (k j) (cum w j)]
    rw [map_smul, hpar (w j) (k j) (deg i : ℤ), smul_smul]
  rw [eulerStageCorrelator_snoc ω degx pos degΓ corr φ deg n d q k i k₀ t, map_sum]
  refine Finset.sum_congr rfl fun w hw => ?_
  rw [map_mul]
  rw [eulerStageTwist_laurentToEulerStage]
  have hprod :
      T ((List.ofFn fun j : Fin q =>
          eulerStageTwist ω degx pos degΓ (cum w j) n (coord k w j)).prod) =
        (List.ofFn fun j : Fin q =>
          T (eulerStageTwist ω degx pos degΓ (cum w j) n (coord k w j))).prod := by
    rw [map_list_prod, List.map_ofFn]
    simp only [Function.comp_def]
  rw [hprod]
  have hlist :
      (List.ofFn fun j : Fin q =>
          T (eulerStageTwist ω degx pos degΓ (cum w j) n (coord k w j))) =
        List.ofFn fun j : Fin q =>
          ((if Odd (cum w j) ∧ Odd (deg (w j)) then (-1 : ℂ) else 1) *
            (if Odd (deg i : ℤ) ∧ Odd (deg (w j)) then (-1 : ℂ) else 1)) •
            coord k w j := by
    exact List.ofFn_inj.mpr (funext fun j => hTw w j)
  rw [hlist, prod_ofFn_smul]
  have hsign :
      (List.ofFn fun j : Fin q =>
          (if Odd (cum w j) ∧ Odd (deg (w j)) then (-1 : ℂ) else 1) *
            (if Odd (deg i : ℤ) ∧ Odd (deg (w j)) then (-1 : ℂ) else 1)).prod =
        (-1 : ℂ) ^ (((List.ofFn fun j : Fin q => decide (Odd (deg (w j)))).countP id) *
            (deg i)) *
          (-1 : ℂ) ^ (((List.ofFn fun j : Fin q => decide (Odd (deg (w j)))).countP id) *
            (((List.ofFn fun j : Fin q => decide (Odd (deg (w j)))).countP id) - 1) / 2) := by
    rw [List.prod_ofFn, Finset.prod_mul_distrib]
    rw [← List.prod_ofFn, ← List.prod_ofFn]
    rw [prod_outer_sign_nat deg (deg i) q w, prod_inner_sign deg q w]
    rw [mul_comm]
  rw [hsign, smul_mul_assoc]

private lemma eulerLoopCoeff_insertLaurentClass_at
    {Γ J : Type} [AddCommMonoid Γ] (ω : Γ → ℝ) (degx : J → ℤ) (pos : J → ℕ)
    {H : Type} [AddCommGroup H] [Module ℂ H] (n : ℕ) (k₀ : ℕ)
    (G : EulerStage ω degx pos n) (X : LaurentPolynomial ℂ ⊗[ℂ] H) :
    eulerLoopCoeff ω degx pos H n (-(k₀ : ℤ) - 1)
      (insertLaurentClass ω degx pos n k₀ G X) =
    TensorProduct.map
      ((LinearMap.mulRight ℂ G).comp
        (laurentToEulerStage ω degx pos n).toLinearMap) LinearMap.id X := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | tmul u h =>
    rw [insertLaurentClass_tmul, eulerLoopCoeff_def, LinearMap.rTensor_tmul]
    change (HahnSeries.single (-(k₀ : ℤ) - 1)
      (laurentToEulerStage ω degx pos n u * G)).coeff (-(k₀ : ℤ) - 1) ⊗ₜ[ℂ] h =
      ((LinearMap.mulRight ℂ G) (laurentToEulerStage ω degx pos n u)) ⊗ₜ[ℂ] h
    rw [HahnSeries.coeff_single_same]
    rfl
  | add x y hx hy =>
    rw [map_add, map_add, map_add, hx, hy]

private lemma baseChange_repr_mulRight_laurent
    {Γ J H I : Type} [AddCommMonoid Γ] [AddCommGroup H] [Module ℂ H] [Fintype I]
    (ω : Γ → ℝ) (degx : J → ℤ) (pos : J → ℕ) (φ : Module.Basis I ℂ H) (n : ℕ)
    (G : EulerStage ω degx pos n) (X : LaurentPolynomial ℂ ⊗[ℂ] H) (i₀ : I) :
    (φ.baseChange (EulerStage ω degx pos n)).repr
      (TensorProduct.map
        ((LinearMap.mulRight ℂ G).comp
          (laurentToEulerStage ω degx pos n).toLinearMap) LinearMap.id X) i₀
    = G * (φ.baseChange (EulerStage ω degx pos n)).repr
        (TensorProduct.map
          (laurentToEulerStage ω degx pos n).toLinearMap LinearMap.id X) i₀ := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | tmul u h =>
    let S := EulerStage ω degx pos n
    let c : ℂ := φ.repr h i₀
    rw [TensorProduct.map_tmul, TensorProduct.map_tmul,
      Module.Basis.baseChange_repr_tmul, Module.Basis.baseChange_repr_tmul]
    change c • (laurentToEulerStage ω degx pos n u * G) =
      G * (c • laurentToEulerStage ω degx pos n u)
    rw [Algebra.smul_def, Algebra.smul_def]
    rw [show (laurentToEulerStage ω degx pos n u * G) =
        G * laurentToEulerStage ω degx pos n u from
      (commute_laurentToEulerStage ω degx pos n u G).eq]
    rw [← mul_assoc, Algebra.commutes c G, mul_assoc]
  | add x y hx hy =>
    simp only [map_add, Finsupp.add_apply, hx, hy, mul_add]

private lemma eulerStageTwist_eulerPolyMonomial_zero_even
    {Γ J : Type} [AddCommMonoid Γ] (ω : Γ → ℝ) (degx : J → ℤ) (pos : J → ℕ)
    (degΓ : Γ →+ ℤ) (q : ℤ) (n : ℕ) (d : Γ) (hd : Even (degΓ d)) :
    eulerStageTwist ω degx pos degΓ q n
      (Ideal.Quotient.mk (novikovFiltration ω degx pos n)
        (eulerPolyMonomial Γ degx 0 d)) =
      Ideal.Quotient.mk (novikovFiltration ω degx pos n)
        (eulerPolyMonomial Γ degx 0 d) := by
  have hq : Even (q * degΓ d) := by
    obtain ⟨k, hk⟩ := hd
    exact ⟨q * k, by rw [hk]; ring⟩
  have hscalar : ((-1 : ℂ) ^ (q * degΓ d)) = 1 := by
    rw [← Int.cast_negOnePow ℂ, Int.negOnePow_even _ hq]
    simp
  rw [eulerStageTwist_eulerPolyMonomial_zero, hscalar, one_smul]

private lemma eulerStageTwist_JTerm_g
    {Γ Γ' J H I : Type} [AddCommMonoid Γ] [AddCommMonoid Γ'] [LinearOrder J]
    [Ring H] [Algebra ℂ H] [Fintype I]
    (degΓ' : Γ' →+ ℤ) (hdeg : ∀ d, Even (degΓ' d)) (ω' : Γ' → ℝ) (degx : J → ℤ)
    (pos : J → ℕ) (emb : Γ →+ Γ')
    (corr : ∀ m : ℕ, Γ → (Fin m → H) → (Fin m → ℕ) → LaurentPolynomial ℂ)
    (φ : Module.Basis I ℂ H) (deg : I → ℕ) (n : ℕ) (t : EulerLoopStage ω' degx pos H n)
    (hpar : ∀ i' (k' : ℕ) (r : ℤ),
      eulerStageTwist ω' degx pos degΓ' r n
        ((φ.baseChange (EulerStage ω' degx pos n)).repr
          (eulerLoopCoeff ω' degx pos H n (k' : ℤ) t) i') =
      (if Odd r ∧ Odd (deg i') then (-1 : ℂ) else 1) •
        (φ.baseChange (EulerStage ω' degx pos n)).repr
          (eulerLoopCoeff ω' degx pos H n (k' : ℤ) t) i')
    (q : ℕ) (d : Γ) (k : Fin q → ℕ) (i : I) (k₀ : ℕ) :
    eulerStageTwist ω' degx pos degΓ' (deg i : ℤ) n
      ((((q.factorial : ℂ)⁻¹ * (-1 : ℂ) ^ (∑ j : Fin q, k j)) •
        (Ideal.Quotient.mk (novikovFiltration ω' degx pos n)
          (eulerPolyMonomial Γ' degx 0 (emb d)) *
          laurentToEulerStage ω' degx pos n (1 : LaurentPolynomial ℂ))) *
        eulerStageCorrelator ω' degx pos degΓ' corr φ deg n d
          (Fin.snoc (fun j : Fin q => eulerLoopCoeff ω' degx pos H n (k j : ℤ) t)
            ((1 : EulerStage ω' degx pos n) ⊗ₜ[ℂ] φ i))
          (Fin.snoc (α := fun _ => ℕ) k k₀))
    = (((q.factorial : ℂ)⁻¹ * (-1 : ℂ) ^ (∑ j : Fin q, k j)) •
        (Ideal.Quotient.mk (novikovFiltration ω' degx pos n)
          (eulerPolyMonomial Γ' degx 0 (emb d)) *
        ∑ w : Fin q → I,
          ((-1 : ℂ) ^ (((List.ofFn fun j : Fin q => decide (Odd (deg (w j)))).countP id) *
              (deg i)) *
            (-1 : ℂ) ^ (((List.ofFn fun j : Fin q => decide (Odd (deg (w j)))).countP id) *
              (((List.ofFn fun j : Fin q => decide (Odd (deg (w j)))).countP id) - 1) / 2)) •
            ((List.ofFn fun j : Fin q =>
              (φ.baseChange (EulerStage ω' degx pos n)).repr
                (eulerLoopCoeff ω' degx pos H n (k j : ℤ) t) (w j)).prod *
              laurentToEulerStage ω' degx pos n
                (corr (q+1) d (Fin.snoc (α := fun _ => H) (fun j => φ (w j)) (φ i))
                  (Fin.snoc (α := fun _ => ℕ) k k₀))))) := by
  have hQ : eulerStageTwist ω' degx pos degΓ' (deg i : ℤ) n
      (Ideal.Quotient.mk (novikovFiltration ω' degx pos n)
        (eulerPolyMonomial Γ' degx 0 (emb d))) =
      Ideal.Quotient.mk (novikovFiltration ω' degx pos n)
        (eulerPolyMonomial Γ' degx 0 (emb d)) :=
    eulerStageTwist_eulerPolyMonomial_zero_even ω' degx pos degΓ' (deg i : ℤ) n (emb d)
      (hdeg (emb d))
  have hL : eulerStageTwist ω' degx pos degΓ' (deg i : ℤ) n
      (laurentToEulerStage ω' degx pos n (1 : LaurentPolynomial ℂ)) = 1 := by
    rw [map_one]
    exact map_one _
  rw [map_mul, map_smul, map_mul, hQ, hL, mul_one]
  rw [eulerStageTwist_correlator ω' degx pos degΓ' corr φ deg n t hpar q d k i k₀]
  rw [smul_mul_assoc]

private lemma baseChange_repr_eulerLoopCoeff_eulerJTerm
    {Γ Γ' J H I : Type} [AddCommMonoid Γ] [AddCommMonoid Γ'] [LinearOrder J]
    [Ring H] [Algebra ℂ H] [Fintype I]
    (degΓ' : Γ' →+ ℤ) (ω' : Γ' → ℝ) (degx : J → ℤ) (pos : J → ℕ) (emb : Γ →+ Γ')
    (corr : ∀ m : ℕ, Γ → (Fin m → H) → (Fin m → ℕ) → LaurentPolynomial ℂ)
    (φ : Module.Basis I ℂ H) (deg : I → ℕ)
    (dualClass : I → LaurentPolynomial ℂ ⊗[ℂ] H) (n : ℕ) (t : EulerLoopStage ω' degx pos H n)
    (q : ℕ) (d : Γ) (k : Fin q → ℕ) (i : I) (k₀ : ℕ) (i₀ : I) :
    let S := EulerStage ω' degx pos n
    (φ.baseChange S).repr
      (eulerLoopCoeff ω' degx pos H n (-(k₀ : ℤ) - 1)
        (eulerJTerm degΓ' ω' degx pos emb corr φ deg dualClass (fun _ => 1) n t
          ⟨q, d, k, i, k₀⟩)) i₀
    = eulerStageTwist ω' degx pos degΓ' (deg i : ℤ) n
        ((((q.factorial : ℂ)⁻¹ * (-1 : ℂ) ^ (∑ j : Fin q, k j)) •
          (Ideal.Quotient.mk (novikovFiltration ω' degx pos n)
            (eulerPolyMonomial Γ' degx 0 (emb d)) *
            laurentToEulerStage ω' degx pos n (1 : LaurentPolynomial ℂ))) *
          eulerStageCorrelator ω' degx pos degΓ' corr φ deg n d
            (Fin.snoc (fun j : Fin q => eulerLoopCoeff ω' degx pos H n (k j : ℤ) t)
              ((1 : S) ⊗ₜ[ℂ] φ i))
            (Fin.snoc (α := fun _ => ℕ) k k₀)) *
        (φ.baseChange S).repr
          (TensorProduct.map (laurentToEulerStage ω' degx pos n).toLinearMap LinearMap.id
            (dualClass i)) i₀ := by
  dsimp only
  rw [eulerJTerm_def]
  dsimp only
  rw [eulerLoopCoeff_insertLaurentClass_at ω' degx pos n k₀]
  rw [baseChange_repr_mulRight_laurent ω' degx pos φ n]

private lemma Xi_laurentToEulerStage_eq_map
    {Γ' J A : Type} [AddCommMonoid Γ'] [LinearOrder J] [Ring A] [Algebra ℂ A]
    (ω' : Γ' → ℝ) (degx : J → ℤ) (pos : J → ℕ) (n : ℕ)
    (Ξ : EulerStage ω' degx pos n →ₐ[ℂ] LaurentPolynomial A)
    (hT : ∀ a : ℤ, Ξ (laurentToEulerStage ω' degx pos n (LaurentPolynomial.T a)) =
      LaurentPolynomial.T a)
    (f : LaurentPolynomial ℂ) :
    Ξ (laurentToEulerStage ω' degx pos n f) =
      AddMonoidAlgebra.mapAlgHom ℤ (Algebra.ofId ℂ A) f := by
  have hcomp : Ξ.comp (laurentToEulerStage ω' degx pos n) =
      AddMonoidAlgebra.mapAlgHom ℤ (Algebra.ofId ℂ A) := by
    apply LaurentPolynomial.algHom_ext
    simp only [AlgHom.comp_apply]
    rw [hT 1, LaurentPolynomial.mapAlgHom_T]
  exact DFunLike.congr_fun hcomp f

private lemma Xi_baseChange_coordD_eq_sum
    {Γ' J H I A : Type} [AddCommMonoid Γ'] [LinearOrder J] [Ring H] [Algebra ℂ H]
    [Fintype I] [Ring A] [Algebra ℂ A]
    (ω' : Γ' → ℝ) (degx : J → ℤ) (pos : J → ℕ) (n : ℕ)
    (φ : Module.Basis I ℂ H) (Ξ : EulerStage ω' degx pos n →ₐ[ℂ] LaurentPolynomial A)
    (hT : ∀ a : ℤ, Ξ (laurentToEulerStage ω' degx pos n (LaurentPolynomial.T a)) =
      LaurentPolynomial.T a)
    (X : LaurentPolynomial ℂ ⊗[ℂ] H) (i₀ : I) :
    Ξ ((φ.baseChange (EulerStage ω' degx pos n)).repr
        (TensorProduct.map (laurentToEulerStage ω' degx pos n).toLinearMap LinearMap.id X) i₀)
    = AddMonoidAlgebra.mapAlgHom ℤ (Algebra.ofId ℂ A)
        (∑ c ∈ (TauCeti.laurentTensorCoeff ℂ H X).support,
          LaurentPolynomial.C (φ.repr ((TauCeti.laurentTensorCoeff ℂ H X) c) i₀) *
            LaurentPolynomial.T c) := by
  classical
  let S := EulerStage ω' degx pos n
  let F : ℤ →₀ H := TauCeti.laurentTensorCoeff ℂ H X
  have hFsum : (∑ c ∈ F.support, Finsupp.single c (F c)) = F := by
    simpa [Finsupp.sum] using Finsupp.sum_single F
  have hX : X = ∑ c ∈ F.support, LaurentPolynomial.T c ⊗ₜ[ℂ] F c := by
    calc X = (TauCeti.laurentTensorCoeff ℂ H).symm F := by
          rw [LinearEquiv.symm_apply_apply]
      _ = (TauCeti.laurentTensorCoeff ℂ H).symm
            (∑ c ∈ F.support, Finsupp.single c (F c)) := by rw [hFsum]
      _ = ∑ c ∈ F.support, (TauCeti.laurentTensorCoeff ℂ H).symm
            (Finsupp.single c (F c)) := by
          rw [map_sum]
      _ = ∑ c ∈ F.support, LaurentPolynomial.T c ⊗ₜ[ℂ] F c := by
          refine Finset.sum_congr rfl fun c _ => ?_
          exact TauCeti.laurentTensorCoeff_symm_single c (F c)
  have h1 : TensorProduct.map (laurentToEulerStage ω' degx pos n).toLinearMap LinearMap.id X =
      ∑ c ∈ F.support,
        (laurentToEulerStage ω' degx pos n (LaurentPolynomial.T c) ⊗ₜ[ℂ] F c) := by
    rw [hX, map_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp [TensorProduct.map_tmul]
  have hcoord : (φ.baseChange S).repr
      (∑ c ∈ F.support,
        (laurentToEulerStage ω' degx pos n (LaurentPolynomial.T c) ⊗ₜ[ℂ] F c)) i₀ =
      ∑ c ∈ F.support,
        (laurentToEulerStage ω' degx pos n (LaurentPolynomial.T c) *
          algebraMap ℂ S (φ.repr (F c) i₀)) := by
    rw [map_sum, Finsupp.finsetSum_apply]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Module.Basis.baseChange_repr_tmul, Algebra.smul_def, Algebra.commutes]
  change Ξ ((φ.baseChange S).repr
      (TensorProduct.map (laurentToEulerStage ω' degx pos n).toLinearMap LinearMap.id X) i₀) = _
  rw [h1, hcoord]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [map_mul, hT c, AlgHom.commutes, LaurentPolynomial.algebraMap_apply]
  rw [LaurentPolynomial.T_mul, map_mul,
    LaurentPolynomial.mapAlgHom_C, LaurentPolynomial.mapAlgHom_T]
  rfl

private lemma Xi_baseChange_coordD_eq_dual
    {Γ' J H I A : Type} [AddCommMonoid Γ'] [LinearOrder J] [Ring H] [Algebra ℂ H]
    [Fintype I] [Ring A] [Algebra ℂ A]
    (ω' : Γ' → ℝ) (degx : J → ℤ) (pos : J → ℕ) (n : ℕ)
    (φ : Module.Basis I ℂ H) (Ξ : EulerStage ω' degx pos n →ₐ[ℂ] LaurentPolynomial A)
    (hT : ∀ a : ℤ, Ξ (laurentToEulerStage ω' degx pos n (LaurentPolynomial.T a)) =
      LaurentPolynomial.T a)
    (dualClass : I → LaurentPolynomial ℂ ⊗[ℂ] H) (dual : I → LaurentPolynomial H)
    (hdual : ∀ i c, TauCeti.laurentTensorCoeff ℂ H (dualClass i) c = (dual i).coeff c)
    (i i₀ : I) :
    Ξ ((φ.baseChange (EulerStage ω' degx pos n)).repr
        (TensorProduct.map (laurentToEulerStage ω' degx pos n).toLinearMap LinearMap.id
          (dualClass i)) i₀)
    = AddMonoidAlgebra.mapAlgHom ℤ (Algebra.ofId ℂ A)
        (∑ c ∈ (dual i).coeff.support,
          LaurentPolynomial.C (φ.repr ((dual i).coeff c) i₀) *
            LaurentPolynomial.T c) := by
  have hF : TauCeti.laurentTensorCoeff ℂ H (dualClass i) = (dual i).coeff :=
    Finsupp.ext fun c => hdual i c
  rw [Xi_baseChange_coordD_eq_sum ω' degx pos n φ Ξ hT (dualClass i) i₀, hF]

private lemma Xi_eulerStageTwist_JTerm_g
    {Γ Γ' J H I A : Type} [AddCommMonoid Γ] [AddCommMonoid Γ'] [LinearOrder J]
    [Ring H] [Algebra ℂ H] [Fintype I] [Ring A] [Algebra ℂ A]
    (degΓ' : Γ' →+ ℤ) (hdeg : ∀ d, Even (degΓ' d)) (ω' : Γ' → ℝ) (degx : J → ℤ)
    (pos : J → ℕ) (emb : Γ →+ Γ')
    (corr : ∀ m : ℕ, Γ → (Fin m → H) → (Fin m → ℕ) → LaurentPolynomial ℂ)
    (φ : Module.Basis I ℂ H) (deg : I → ℕ) (n : ℕ) (t : EulerLoopStage ω' degx pos H n)
    (Ξ : EulerStage ω' degx pos n →ₐ[ℂ] LaurentPolynomial A)
    (hT : ∀ a : ℤ, Ξ (laurentToEulerStage ω' degx pos n (LaurentPolynomial.T a)) =
      LaurentPolynomial.T a)
    (u : Γ → A)
    (hu : ∀ d, Ξ (Ideal.Quotient.mk (novikovFiltration ω' degx pos n)
      (eulerPolyMonomial Γ' degx 0 (emb d))) = LaurentPolynomial.C (u d))
    (hpar : ∀ i' (k' : ℕ) (r : ℤ),
      eulerStageTwist ω' degx pos degΓ' r n
        ((φ.baseChange (EulerStage ω' degx pos n)).repr
          (eulerLoopCoeff ω' degx pos H n (k' : ℤ) t) i') =
      (if Odd r ∧ Odd (deg i') then (-1 : ℂ) else 1) •
        (φ.baseChange (EulerStage ω' degx pos n)).repr
          (eulerLoopCoeff ω' degx pos H n (k' : ℤ) t) i')
    (q : ℕ) (d : Γ) (k : Fin q → ℕ) (i : I) (k₀ : ℕ) :
    Ξ (eulerStageTwist ω' degx pos degΓ' (deg i : ℤ) n
      ((((q.factorial : ℂ)⁻¹ * (-1 : ℂ) ^ (∑ j : Fin q, k j)) •
        (Ideal.Quotient.mk (novikovFiltration ω' degx pos n)
          (eulerPolyMonomial Γ' degx 0 (emb d)) *
          laurentToEulerStage ω' degx pos n (1 : LaurentPolynomial ℂ))) *
        eulerStageCorrelator ω' degx pos degΓ' corr φ deg n d
          (Fin.snoc (fun j : Fin q => eulerLoopCoeff ω' degx pos H n (k j : ℤ) t)
            ((1 : EulerStage ω' degx pos n) ⊗ₜ[ℂ] φ i))
          (Fin.snoc (α := fun _ => ℕ) k k₀)))
    = ((q.factorial : ℂ)⁻¹ * (-1 : ℂ) ^ (∑ j : Fin q, k j)) •
        (LaurentPolynomial.C (u d) *
          ∑ w : Fin q → I,
            ((-1 : ℂ) ^ (((List.ofFn fun j : Fin q => decide (Odd (deg (w j)))).countP id) *
                (deg i)) *
              (-1 : ℂ) ^ (((List.ofFn fun j : Fin q => decide (Odd (deg (w j)))).countP id) *
                (((List.ofFn fun j : Fin q => decide (Odd (deg (w j)))).countP id) - 1) / 2)) •
              ((List.ofFn fun j : Fin q =>
                  Ξ ((φ.baseChange (EulerStage ω' degx pos n)).repr
                    (eulerLoopCoeff ω' degx pos H n (k j : ℤ) t) (w j))).prod *
                AddMonoidAlgebra.mapAlgHom ℤ (Algebra.ofId ℂ A)
                  (corr (q+1) d (Fin.snoc (α := fun _ => H) (fun j => φ (w j)) (φ i))
                    (Fin.snoc (α := fun _ => ℕ) k k₀)))) := by
  rw [eulerStageTwist_JTerm_g degΓ' hdeg ω' degx pos emb corr φ deg n t hpar q d k i k₀]
  rw [map_smul, map_mul]
  congr 1
  rw [hu d]
  congr 1
  rw [map_sum]
  refine Finset.sum_congr rfl fun w hw => ?_
  rw [map_smul, map_mul]
  congr 1
  rw [map_list_prod, List.map_ofFn]
  simp only [Function.comp_def]
  rw [Xi_laurentToEulerStage_eq_map ω' degx pos n Ξ hT]

private lemma coeff_single_mul {H : Type} [Ring H] (c : ℤ) (h : H)
    (Y : LaurentPolynomial H) (a : ℤ) :
    (AddMonoidAlgebra.single c h * Y).coeff a = h * Y.coeff (a - c) := by
  rw [AddMonoidAlgebra.coeff_mul_apply_left]
  rw [show (AddMonoidAlgebra.single c h).coeff = Finsupp.single c h from
    AddMonoidAlgebra.coeff_single c h]
  simp [Finsupp.sum_single_index, sub_eq_add_neg, add_comm]

private lemma coeff_map_algebraMap {H : Type} [Ring H] [Algebra ℂ H]
    (Q : LaurentPolynomial ℂ) (d : ℤ) :
    (AddMonoidAlgebra.map (algebraMap ℂ H).toAddMonoidHom Q).coeff d =
      algebraMap ℂ H (Q.coeff d) := by
  rw [AddMonoidAlgebra.coeff_map]
  rfl

private lemma repr_mul_map_algebraMap_coeff
    {H I : Type} [Ring H] [Algebra ℂ H] [Fintype I]
    (φ : Module.Basis I ℂ H) (P : LaurentPolynomial H) (i₀ : I)
    (Q : LaurentPolynomial ℂ) (a : ℤ) :
    φ.repr ((P * AddMonoidAlgebra.map (algebraMap ℂ H).toAddMonoidHom Q).coeff a) i₀
    = ((∑ c ∈ P.coeff.support,
          LaurentPolynomial.C (φ.repr (P.coeff c) i₀) * LaurentPolynomial.T c) * Q).coeff a := by
  classical
  conv_lhs => rw [single_sum_repr P]
  rw [Finset.sum_mul]
  rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  rw [map_sum, Finsupp.finsetSum_apply]
  rw [Finset.sum_mul]
  rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun c hc => ?_
  rw [coeff_single_mul]
  conv_rhs => rw [← LaurentPolynomial.single_eq_C_mul_T (φ.repr (P.coeff c) i₀) c]
  rw [coeff_single_mul]
  rw [coeff_map_algebraMap]
  rw [show P.coeff c * algebraMap ℂ H (Q.coeff (a - c)) =
      algebraMap ℂ H (Q.coeff (a - c)) * P.coeff c from
    (Algebra.commutes (Q.coeff (a - c)) (P.coeff c)).symm]
  rw [← Algebra.smul_def]
  rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
  rw [mul_comm]

private lemma mapAlgHom_mul_comm {A : Type} [Ring A] [Algebra ℂ A]
    (P Q : LaurentPolynomial ℂ) :
    AddMonoidAlgebra.mapAlgHom ℤ (Algebra.ofId ℂ A) P *
      AddMonoidAlgebra.mapAlgHom ℤ (Algebra.ofId ℂ A) Q =
    AddMonoidAlgebra.mapAlgHom ℤ (Algebra.ofId ℂ A) (Q * P) := by
  rw [← map_mul, mul_comm]

private lemma psi_mul_algebraMap_mul {A : Type} [Ring A] [Algebra ℂ A]
    (ψ : A →ₗ[ℂ] ℂ) (c : ℂ) (x z : A) :
    ψ (x * (algebraMap ℂ A c * z)) = c * ψ (x * z) := by
  have hcentral : x * (algebraMap ℂ A c * z) = algebraMap ℂ A c * (x * z) := by
    rw [← mul_assoc, ← Algebra.commutes c x, mul_assoc]
  rw [hcentral, ← Algebra.smul_def, map_smul, smul_eq_mul]

private lemma coeff_smul_eq_mul {A : Type} [Ring A] [Algebra ℂ A]
    (c : ℂ) (X : LaurentPolynomial A) (a : ℤ) :
    (c • X).coeff a = algebraMap ℂ A c * X.coeff a := by
  rw [Algebra.smul_def, LaurentPolynomial.algebraMap_apply, LaurentPolynomial.coeff_C_mul]

private lemma prod_mul_coeff {A : Type} [Ring A] {q : ℕ}
    (Γ : Fin q → LaurentPolynomial A) (R : LaurentPolynomial A) (a : ℤ) :
    ((List.ofFn fun j => Γ j).prod * R).coeff a =
      ∑ c ∈ Fintype.piFinset (fun j : Fin q => (Γ j).coeff.support),
        (List.ofFn fun j => (Γ j).coeff (c j)).prod *
          R.coeff (a - ∑ j : Fin q, c j) := by
  classical
  rw [prod_list_ofFn_eq_sum Γ, Finset.sum_mul]
  rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun c hc => ?_
  rw [coeff_single_mul]

private lemma descendantBulkCoefficient_map_linear {B R S : Type*} [LinearOrder B]
    [AddCommGroup R] [Module ℚ R] [AddCommGroup S] [Module ℚ S]
    (f : R →ₗ[ℚ] S) (odd : B → Bool) (m : B →₀ ℕ) (g : List B → R) :
    f (descendantBulkCoefficient odd m g) =
      descendantBulkCoefficient odd m (fun w => f (g w)) := by
  classical
  unfold descendantBulkCoefficient
  dsimp only
  split_ifs with h
  · simp
  · simp only [map_smul, map_sum]

private lemma descendantBulkCoefficient_mul_sign_const {B : Type*} [LinearOrder B]
    (odd : B → Bool) (m : B →₀ ℕ) (g : List B → ℂ) (d : ℕ) :
    descendantBulkCoefficient odd m
        (fun w => (-1 : ℂ) ^ (w.countP odd * d) * g w) =
      (-1 : ℂ) ^ (m.toMultiset.toList.countP odd * d) *
        descendantBulkCoefficient odd m g := by
  classical
  by_cases hrep : ∃ i ∈ m.support, odd i = true ∧ 1 < m i
  · rw [descendantBulkCoefficient_of_repeated odd m _ hrep,
      descendantBulkCoefficient_of_repeated odd m g hrep, mul_zero]
  · rw [descendantBulkCoefficient_eq_sum_words odd m _ hrep,
      descendantBulkCoefficient_eq_sum_words odd m g hrep]
    simp only [Rat.smul_def]
    set L := m.toMultiset.toList
    set s : ℂ := (-1 : ℂ) ^ (L.countP odd * d)
    have hcast : ∀ k : ℕ, (((-1 : ℚ) ^ k : ℚ) : ℂ) = (-1 : ℂ) ^ k := fun k => by
      rw [Rat.cast_pow, Rat.cast_neg, Rat.cast_one]
    have hconst : ∀ word ∈ L.permutations.toFinset, word.countP odd = L.countP odd := by
      intro word hw
      exact (List.mem_permutations.mp (List.mem_toFinset.mp hw)).countP_eq odd
    have hterm : ∀ word ∈ L.permutations.toFinset,
        (((-1 : ℚ) ^ (L.countP odd * (L.countP odd - 1) / 2 +
            monomialInversionCount odd word) : ℚ) : ℂ) *
          ((-1 : ℂ) ^ (word.countP odd * d) * g word)
        = s * ((((-1 : ℚ) ^ (L.countP odd * (L.countP odd - 1) / 2 +
            monomialInversionCount odd word) : ℚ) : ℂ) * g word) := by
      intro word hw
      rw [hconst word hw]
      simp only [hcast]
      ring
    rw [Finset.sum_congr rfl hterm]
    rw [← Finset.mul_sum]
    ring

private lemma multiset_countP_eq_list_countP {B : Type*} (s : Multiset B) (odd : B → Bool) :
    s.countP (fun b => odd b = true) = s.toList.countP odd := by
  conv_lhs => rw [← Multiset.coe_toList s]
  rw [Multiset.coe_countP]
  refine List.countP_congr fun b _ => ?_
  simp

private lemma negOnePow_eq_single {H : Type} [Ring H] (n : ℕ) :
    ((-1 : LaurentPolynomial H) ^ n) =
      AddMonoidAlgebra.single (0 : ℤ) ((-1 : H) ^ n) := by
  have hbase : (-1 : LaurentPolynomial H) = AddMonoidAlgebra.single (0 : ℤ) (-1 : H) := by
    rw [LaurentPolynomial.single_eq_C_mul_T (-1 : H) 0, LaurentPolynomial.T_zero, mul_one]
    simp
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, hbase, AddMonoidAlgebra.single_mul_single]
    simp [pow_succ]

private lemma negOnePow_mul_coeff {H : Type} [Ring H] (n : ℕ) (X : LaurentPolynomial H) (a : ℤ) :
    ((((-1 : LaurentPolynomial H) ^ n) * X).coeff a) = ((-1 : H) ^ n) * X.coeff a := by
  rw [negOnePow_eq_single n, coeff_single_mul]
  simp

private lemma repr_negOnePow_mul_coeff {H I : Type} [Ring H] [Algebra ℂ H] [Fintype I]
    (φ : Module.Basis I ℂ H) (n : ℕ) (X : LaurentPolynomial H) (a : ℤ) (i₀ : I) :
    φ.repr ((((-1 : LaurentPolynomial H) ^ n) * X).coeff a) i₀ =
      ((-1 : ℂ) ^ n) * φ.repr (X.coeff a) i₀ := by
  rw [negOnePow_mul_coeff]
  have hh : ((-1 : H) ^ n) = algebraMap ℂ H ((-1 : ℂ) ^ n) := by
    rw [map_pow, map_neg, map_one]
  rw [hh, ← Algebra.smul_def]
  rw [map_smul, Finsupp.smul_apply, smul_eq_mul]

private lemma LHS_summand_eq_nested
    {Γ Γ' J H I A : Type} [AddCommMonoid Γ] [AddCommMonoid Γ'] [LinearOrder J]
    [Ring H] [Algebra ℂ H] [Fintype I] [LinearOrder I] [Ring A] [Algebra ℂ A]
    (degΓ' : Γ' →+ ℤ) (hdeg : ∀ d, Even (degΓ' d)) (ω' : Γ' → ℝ) (degx : J → ℤ)
    (pos : J → ℕ) (emb : Γ →+ Γ')
    (corr : ∀ m : ℕ, Γ → (Fin m → H) → (Fin m → ℕ) → LaurentPolynomial ℂ)
    (φ : Module.Basis I ℂ H) (deg : I → ℕ)
    (dualClass : I → LaurentPolynomial ℂ ⊗[ℂ] H) (dual : I → LaurentPolynomial H)
    (hdual : ∀ i c, TauCeti.laurentTensorCoeff ℂ H (dualClass i) c = (dual i).coeff c)
    (n : ℕ) (t : EulerLoopStage ω' degx pos H n)
    (Ξ : EulerStage ω' degx pos n →ₐ[ℂ] LaurentPolynomial A) (ψ : A →ₗ[ℂ] ℂ)
    (u : Γ → A) (y : I ×ₗ (ℕ ×ₗ ℤ) → A)
    (hu : ∀ d, Ξ (Ideal.Quotient.mk (novikovFiltration ω' degx pos n)
      (eulerPolyMonomial Γ' degx 0 (emb d))) = LaurentPolynomial.C (u d))
    (hT : ∀ a, Ξ (laurentToEulerStage ω' degx pos n (LaurentPolynomial.T a)) =
      LaurentPolynomial.T a)
    (hy : ∀ i (k : ℕ) c, (Ξ ((φ.baseChange (EulerStage ω' degx pos n)).repr
      (eulerLoopCoeff ω' degx pos H n (k : ℤ) t) i)).coeff c = y (toLex (i, toLex (k, c))))
    (hpar : ∀ i (k : ℕ) (r : ℤ), eulerStageTwist ω' degx pos degΓ' r n
      ((φ.baseChange (EulerStage ω' degx pos n)).repr
        (eulerLoopCoeff ω' degx pos H n (k : ℤ) t) i) =
      (if Odd r ∧ Odd (deg i) then (-1 : ℂ) else 1) •
        (φ.baseChange (EulerStage ω' degx pos n)).repr
          (eulerLoopCoeff ω' degx pos H n (k : ℤ) t) i)
    (q : ℕ) (d : Γ) (i : I) (k₀ : ℕ) (i₀ : I) (a : ℤ) (k : Fin q → ℕ) :
    ψ ((Ξ ((φ.baseChange (EulerStage ω' degx pos n)).repr
      (eulerLoopCoeff ω' degx pos H n (-(k₀ : ℤ) - 1)
        (eulerJTerm degΓ' ω' degx pos emb corr φ deg dualClass (fun _ => 1) n t
          ⟨q, d, k, i, k₀⟩)) i₀)).coeff a)
    = ((q.factorial : ℂ)⁻¹ * (-1 : ℂ) ^ (∑ j : Fin q, k j)) *
        ∑ w : Fin q → I,
          ∑ c ∈ Fintype.piFinset (fun j : Fin q =>
              (Ξ ((φ.baseChange (EulerStage ω' degx pos n)).repr
                (eulerLoopCoeff ω' degx pos H n (k j : ℤ) t) (w j))).coeff.support),
            (((-1 : ℂ) ^ (((List.ofFn fun j : Fin q =>
                    decide (Odd (deg (w j)))).countP id) * (deg i)) *
                (-1 : ℂ) ^ (((List.ofFn fun j : Fin q =>
                    decide (Odd (deg (w j)))).countP id) *
                  (((List.ofFn fun j : Fin q =>
                    decide (Odd (deg (w j)))).countP id) - 1) / 2)) *
              (((∑ c' ∈ (dual i).coeff.support,
                  LaurentPolynomial.C (φ.repr ((dual i).coeff c') i₀) *
                    LaurentPolynomial.T c') *
                corr (q+1) d
                  (Fin.snoc (α := fun _ => H) (fun j => φ (w j)) (φ i))
                  (Fin.snoc (α := fun _ => ℕ) k k₀)).coeff
                (a - ∑ j : Fin q, c j)) *
              ψ (u d * (List.ofFn fun j : Fin q =>
                y (toLex (w j, toLex (k j, c j)))).prod)) := by
  classical
  let S := EulerStage ω' degx pos n
  let dualPy : LaurentPolynomial ℂ :=
    ∑ c' ∈ (dual i).coeff.support,
      LaurentPolynomial.C (φ.repr ((dual i).coeff c') i₀) * LaurentPolynomial.T c'
  have hcoord := baseChange_repr_eulerLoopCoeff_eulerJTerm degΓ' ω' degx pos emb corr φ
    deg dualClass n t q d k i k₀ i₀
  dsimp only at hcoord
  rw [hcoord, map_mul, Xi_eulerStageTwist_JTerm_g degΓ' hdeg ω' degx pos emb corr φ
    deg n t Ξ hT u hu hpar q d k i k₀,
    Xi_baseChange_coordD_eq_dual ω' degx pos n φ Ξ hT dualClass dual hdual i i₀]
  rw [smul_mul_assoc, mul_assoc]
  rw [Algebra.smul_def, LaurentPolynomial.algebraMap_apply, LaurentPolynomial.coeff_C_mul]
  rw [← Algebra.smul_def, map_smul, smul_eq_mul]
  congr 1
  rw [LaurentPolynomial.coeff_C_mul, Finset.sum_mul]
  simp_rw [smul_mul_assoc, mul_assoc, mapAlgHom_mul_comm]
  rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  simp_rw [coeff_smul_eq_mul]
  rw [Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun w hw => ?_
  rw [psi_mul_algebraMap_mul]
  rw [prod_mul_coeff]
  rw [Finset.mul_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c hc => ?_
  have hprod : (List.ofFn fun j : Fin q =>
        (Ξ ((φ.baseChange (EulerStage ω' degx pos n)).repr
          (eulerLoopCoeff ω' degx pos H n (k j : ℤ) t) (w j))).coeff (c j))
      = List.ofFn fun j : Fin q => y (toLex (w j, toLex (k j, c j))) := by
    refine List.ofFn_inj.mpr (funext fun j => ?_)
    exact hy (w j) (k j) (c j)
  rw [hprod, AddMonoidAlgebra.coeff_mapAlgHom, Algebra.ofId_apply]
  rw [← Algebra.commutes]
  rw [psi_mul_algebraMap_mul]
  ring

private lemma sum_triples_eq_sum_words
    {I A : Type} [Ring A] [Fintype I] [DecidableEq I] [LinearOrder I] {q M : ℕ}
    (P : I → ℕ → LaurentPolynomial A) (U : Finset (I ×ₗ (ℕ ×ₗ ℤ)))
    (hU : ∀ i k c, toLex (i, toLex (k, c)) ∈ U ↔
      k < M ∧ c ∈ (P i k).coeff.support)
    (F : (Fin q → (I ×ₗ (ℕ ×ₗ ℤ))) → ℂ) :
    ∑ k ∈ Fintype.piFinset (fun _ : Fin q => Finset.range M),
      ∑ w : Fin q → I,
        ∑ c ∈ Fintype.piFinset (fun j : Fin q => (P (w j) (k j)).coeff.support),
          F (fun j => toLex (w j, toLex (k j, c j)))
    = ∑ w' : Fin q → U, F (fun j => (w' j : I ×ₗ (ℕ ×ₗ ℤ))) := by
  classical
  let K : Finset (Fin q → ℕ) := Fintype.piFinset (fun _ : Fin q => Finset.range M)
  let W : Finset (Fin q → I) := Finset.univ
  let C : (Fin q → ℕ) → (Fin q → I) → Finset (Fin q → ℤ) := fun k w =>
    Fintype.piFinset (fun j : Fin q => (P (w j) (k j)).coeff.support)
  let T : Finset (Σ _k : Fin q → ℕ, Σ _w : Fin q → I, Fin q → ℤ) :=
    K.sigma (fun k => W.sigma (fun w => C k w))
  let f : (Σ _k : Fin q → ℕ, Σ _w : Fin q → I, Fin q → ℤ) → ℂ :=
    fun x => F (fun j => toLex (x.2.1 j, toLex (x.1 j, x.2.2 j)))
  have h1 : (∑ k ∈ Fintype.piFinset (fun _ : Fin q => Finset.range M),
      ∑ w : Fin q → I,
        ∑ c ∈ Fintype.piFinset (fun j : Fin q => (P (w j) (k j)).coeff.support),
          F (fun j => toLex (w j, toLex (k j, c j)))) =
      ∑ x ∈ T, f x := by
    change (∑ k ∈ K, ∑ w ∈ W, ∑ c ∈ C k w,
        F (fun j => toLex (w j, toLex (k j, c j)))) = ∑ x ∈ T, f x
    calc (∑ k ∈ K, ∑ w ∈ W, ∑ c ∈ C k w,
          F (fun j => toLex (w j, toLex (k j, c j))))
        = ∑ k ∈ K, ∑ y ∈ W.sigma (fun w => C k w),
            F (fun j => toLex (y.1 j, toLex (k j, y.2 j))) := by
          refine Finset.sum_congr rfl fun k hk => ?_
          exact Finset.sum_sigma' W (fun w => C k w)
            (fun w c => F (fun j => toLex (w j, toLex (k j, c j))))
      _ = ∑ x ∈ T, f x := by
          exact Finset.sum_sigma' K (fun k => W.sigma (fun w => C k w))
            (fun k y => F (fun j => toLex (y.1 j, toLex (k j, y.2 j))))
  rw [h1]
  refine Finset.sum_bij (fun x hx j => ?_) ?_ ?_ ?_ ?_
  · -- encode x j
    have hxT : x ∈ K.sigma (fun k => W.sigma (fun w => C k w)) := hx
    rcases Finset.mem_sigma.mp hxT with ⟨hk, hy⟩
    rcases Finset.mem_sigma.mp hy with ⟨hw, hcw⟩
    have hkj : x.1 j ∈ Finset.range M := Fintype.mem_piFinset.mp hk j
    have hcj : x.2.2 j ∈ (P (x.2.1 j) (x.1 j)).coeff.support :=
      Fintype.mem_piFinset.mp hcw j
    exact ⟨toLex (x.2.1 j, toLex (x.1 j, x.2.2 j)),
      (hU (x.2.1 j) (x.1 j) (x.2.2 j)).mpr ⟨Finset.mem_range.mp hkj, hcj⟩⟩
  · intro x hx
    exact Finset.mem_univ _
  · rintro ⟨kx, wx, cx⟩ hx ⟨ky, wy, cy⟩ hy hxy
    have hxy' : ∀ j, wx j = wy j ∧ kx j = ky j ∧ cx j = cy j := by
      intro j
      have h := toLex_inj.mp (congrArg Subtype.val (congrFun hxy j))
      have hw : wx j = wy j := congrArg Prod.fst h
      have h' : toLex (kx j, cx j) = toLex (ky j, cy j) := congrArg Prod.snd h
      have hkc := toLex_inj.mp h'
      exact ⟨hw, congrArg Prod.fst hkc, congrArg Prod.snd hkc⟩
    have hk : kx = ky := funext fun j => (hxy' j).2.1
    have hw : wx = wy := funext fun j => (hxy' j).1
    have hc : cx = cy := funext fun j => (hxy' j).2.2
    subst hk; subst hw; subst hc; rfl
  · intro w' hw'
    let kx : Fin q → ℕ := fun j => (ofLex (ofLex (w' j : I ×ₗ (ℕ ×ₗ ℤ))).2).1
    let wx : Fin q → I := fun j => (ofLex (w' j : I ×ₗ (ℕ ×ₗ ℤ))).1
    let cx : Fin q → ℤ := fun j => (ofLex (ofLex (w' j : I ×ₗ (ℕ ×ₗ ℤ))).2).2
    have hmemU : ∀ j, toLex (wx j, toLex (kx j, cx j)) ∈ U := by
      intro j
      have h := (w' j).2
      have hb : toLex (wx j, toLex (kx j, cx j)) = (w' j : I ×ₗ (ℕ ×ₗ ℤ)) := by
        simp [wx, kx, cx]
      rwa [hb]
    have hspec : ∀ j, kx j < M ∧ cx j ∈ (P (wx j) (kx j)).coeff.support :=
      fun j => (hU (wx j) (kx j) (cx j)).mp (hmemU j)
    have hkK : kx ∈ K := by
      refine Fintype.mem_piFinset.mpr fun j => Finset.mem_range.mpr ?_
      exact (hspec j).1
    have hwW : wx ∈ W := Finset.mem_univ wx
    have hcC : cx ∈ C kx wx := by
      refine Fintype.mem_piFinset.mpr fun j => ?_
      exact (hspec j).2
    refine ⟨⟨kx, ⟨wx, cx⟩⟩, ?_, ?_⟩
    · dsimp only [T, K, W, C]
      exact Finset.mem_sigma.mpr ⟨hkK, Finset.mem_sigma.mpr ⟨hwW, hcC⟩⟩
    · funext j
      apply Subtype.ext
      simp [wx, kx, cx]
  · intro x hx
    rfl

private lemma coeff_mul_C_T (P Q : LaurentPolynomial ℂ) (s : ℂ) (n : ℤ) (a : ℤ) :
    (P * (LaurentPolynomial.C s * LaurentPolynomial.T n * Q)).coeff a =
      s * (P * Q).coeff (a - n) := by
  rw [show P * (LaurentPolynomial.C s * LaurentPolynomial.T n * Q) =
      LaurentPolynomial.C s * ((P * Q) * LaurentPolynomial.T n) by ring]
  rw [LaurentPolynomial.coeff_C_mul, LaurentPolynomial.coeff_mul_T]

private lemma finite_finsupp_degree_support_subset {B : Type*} [DecidableEq B]
    (U : Finset B) (q : ℕ) :
    {e : B →₀ ℕ | e.degree = q ∧ e.support ⊆ U}.Finite := by
  classical
  let S : Finset (B →₀ ℕ) :=
    (Finset.univ : Finset (Fin q → U)).image
      (fun f => Multiset.toFinsupp
        ((List.ofFn fun j : Fin q => (f j : B) : List B) : Multiset B))
  refine S.finite_toSet.subset ?_
  rintro e ⟨hdeg, hsub⟩
  let L : List B := e.toMultiset.toList
  have hlen : L.length = q := by
    rw [Multiset.length_toList]
    have hcard : Multiset.card e.toMultiset = e.degree := by
      rw [Finsupp.card_toMultiset, Finsupp.degree_apply]
      rfl
    rw [hcard, hdeg]
  let f : Fin q → U := fun j =>
    ⟨L.get ⟨j.val, by omega⟩, by
      have hmemL : L.get ⟨j.val, by omega⟩ ∈ L := List.get_mem _ _
      have hmemM : L.get ⟨j.val, by omega⟩ ∈ e.toMultiset := by
        simpa only [L] using (Multiset.mem_toList.mp hmemL)
      exact hsub ((Finsupp.mem_toMultiset e _).mp hmemM)⟩
  refine Finset.mem_image.mpr ⟨f, Finset.mem_univ _, ?_⟩
  have hof : (List.ofFn fun j : Fin q => (f j : B)) = L := by
    apply List.ext_get
    · simp [hlen]
    · intro j hj1 hj2
      simp [f]
  rw [hof]
  rw [show (L : Multiset B) = Finsupp.toMultiset e from by simp [L]]
  exact Finsupp.toMultiset_toFinsupp e

private lemma superMonomial_eq_zero_of_eq_zero {B R : Type*} [LinearOrder B] [Ring R]
    [Algebra ℂ R] (x : B → R) (P : B →₀ ℕ) (i : B) (hP : i ∈ P.support) (hx : x i = 0) :
    superMonomial x P = 0 := by
  rw [superMonomial_def]
  apply List.prod_eq_zero
  have hmem : i ∈ P.toMultiset := (Finsupp.mem_toMultiset P i).mpr hP
  have hmem' : i ∈ P.toMultiset.sort (· ≤ ·) := by
    rwa [Multiset.mem_sort]
  exact List.mem_map.mpr ⟨i, hmem', hx⟩

private lemma descendantBulkCoefficient_eq_zero_of_forall_words
    {B R : Type*} [LinearOrder B] [AddCommGroup R] [Module ℚ R]
    (odd : B → Bool) (e : B →₀ ℕ) (g : List B → R)
    (hzero : ∀ word ∈ e.toMultiset.toList.permutations.toFinset, g word = 0) :
    descendantBulkCoefficient odd e g = 0 := by
  classical
  by_cases hrep : ∃ i ∈ e.support, odd i = true ∧ 1 < e i
  · exact descendantBulkCoefficient_of_repeated odd e g hrep
  · rw [descendantBulkCoefficient_eq_sum_words odd e g hrep]
    have hsum : (∑ word ∈ e.toMultiset.toList.permutations.toFinset,
        (-1 : ℚ) ^ (e.toMultiset.toList.countP odd *
          (e.toMultiset.toList.countP odd - 1) / 2 +
          monomialInversionCount odd word) • g word) = 0 := by
      refine Finset.sum_eq_zero fun word hw => ?_
      rw [hzero word hw, smul_zero]
    rw [hsum, smul_zero]

private lemma corr_snoc_congr
    {H L R : Type*}
    (corr : ∀ m : ℕ, (Fin m → H) → (Fin m → L) → R)
    {m n : ℕ} (h : m = n)
    (f : Fin m → H) (g : Fin n → H)
    (hf : ∀ j : Fin n, f (Fin.cast (by rw [h]) j) = g j)
    (h0 : H)
    (k : Fin m → L) (k' : Fin n → L)
    (hk : ∀ j : Fin n, k (Fin.cast (by rw [h]) j) = k' j)
    (k0 : L) :
    corr (m+1) (Fin.snoc f h0) (Fin.snoc k k0) =
      corr (n+1) (Fin.snoc g h0) (Fin.snoc k' k0) := by
  subst h
  have hf' : f = g := funext fun j => by
    have := hf j
    simpa [Fin.cast_refl] using this
  have hk' : k = k' := funext fun j => by
    have := hk j
    simpa [Fin.cast_refl] using this
  rw [hf', hk']

/-- The terms of the twisted J-function with `q` insertions, a curve class `d`, an output label `i`
and an output cotangent power `k₀`, read through a homomorphism `Ξ` of the stage to Laurent
polynomials over an algebra `A`. If the coefficient of `λ^c` in the coordinate `i'` of the
coefficient of `z^k` of the input becomes `y (i', k, c)`, the sum over the cotangent powers of the
insertions is the sum over the bulk monomials `e` of degree `q` of `y^e` times the coefficient of
the bulk monomial `e` in the twisted correlators. -/
theorem sum_eulerJTerm_coeff_eq {Γ Γ' J H I A : Type} [AddCommMonoid Γ] [AddCommMonoid Γ']
    [LinearOrder J] [Ring H] [Algebra ℂ H] [Fintype I] [LinearOrder I] [Ring A] [Algebra ℂ A]
    (degΓ' : Γ' →+ ℤ) (hdeg : ∀ d, Even (degΓ' d)) (ω' : Γ' → ℝ) (degx : J → ℤ)
    (pos : J → ℕ) (emb : Γ →+ Γ')
    (corr : ∀ m : ℕ, Γ → (Fin m → H) → (Fin m → ℕ) → LaurentPolynomial ℂ)
    (φ : Module.Basis I ℂ H) (deg : I → ℕ) (dualClass : I → LaurentPolynomial ℂ ⊗[ℂ] H)
    (dual : I → LaurentPolynomial H)
    (hdual : ∀ i c, TauCeti.laurentTensorCoeff ℂ H (dualClass i) c = (dual i).coeff c)
    (n : ℕ) (t : EulerLoopStage ω' degx pos H n)
    (Ξ : EulerStage ω' degx pos n →ₐ[ℂ] LaurentPolynomial A) (ψ : A →ₗ[ℂ] ℂ)
    (u : Γ → A) (y : I ×ₗ (ℕ ×ₗ ℤ) → A)
    (hu : ∀ d, Ξ (Ideal.Quotient.mk (novikovFiltration ω' degx pos n)
      (eulerPolyMonomial Γ' degx 0 (emb d))) = LaurentPolynomial.C (u d))
    (hT : ∀ a, Ξ (laurentToEulerStage ω' degx pos n (LaurentPolynomial.T a)) =
      LaurentPolynomial.T a)
    (hy : ∀ i (k : ℕ) c, (Ξ ((φ.baseChange (EulerStage ω' degx pos n)).repr
      (eulerLoopCoeff ω' degx pos H n (k : ℤ) t) i)).coeff c = y (toLex (i, toLex (k, c))))
    (hpar : ∀ i (k : ℕ) (r : ℤ), eulerStageTwist ω' degx pos degΓ' r n
      ((φ.baseChange (EulerStage ω' degx pos n)).repr
        (eulerLoopCoeff ω' degx pos H n (k : ℤ) t) i) =
      (if Odd r ∧ Odd (deg i) then (-1 : ℂ) else 1) •
        (φ.baseChange (EulerStage ω' degx pos n)).repr
          (eulerLoopCoeff ω' degx pos H n (k : ℤ) t) i)
    (hcomm : ∀ b b', y b * y b' =
      superSwapSign (fun b : I ×ₗ (ℕ ×ₗ ℤ) => (deg (ofLex b).1 : ℤ)) b b' • (y b' * y b))
    (q : ℕ) (d : Γ) (i : I) (k₀ M : ℕ)
    (hM : ∀ (x : Fin (q + 1) → H) (b : Fin (q + 1) → ℕ), (∃ j, M ≤ b j) → corr (q + 1) d x b = 0)
    (i₀ : I) (a : ℤ) :
    (Function.support (fun e : (I ×ₗ (ℕ ×ₗ ℤ)) →₀ ℕ => if e.degree = q then
        ψ (u d * superMonomial y e) *
          φ.repr (((-1 : LaurentPolynomial H) ^ ((e.toMultiset.countP
              fun b : I ×ₗ (ℕ ×ₗ ℤ) => decide (Odd (deg (ofLex b).1)) = true) * deg i) *
            (dual i * AddMonoidAlgebra.map (algebraMap ℂ H).toAddMonoidHom
              (descendantBulkCoefficient (fun b : I ×ₗ (ℕ ×ₗ ℤ) => decide (Odd (deg (ofLex b).1))) e
                fun word => LaurentPolynomial.C
                    ((-1 : ℂ) ^ (word.map fun b : I ×ₗ (ℕ ×ₗ ℤ) => (ofLex (ofLex b).2).1).sum) *
                  LaurentPolynomial.T (word.map fun b : I ×ₗ (ℕ ×ₗ ℤ) => (ofLex (ofLex b).2).2).sum *
                  corr (word.length + 1) d
                    (Fin.snoc (fun j => φ (ofLex (word.get j)).1) (φ i))
                    (Fin.snoc (fun j => (ofLex (ofLex (word.get j)).2).1) k₀)))).coeff a) i₀
      else 0)).Finite ∧
    ∑ k ∈ Fintype.piFinset (fun _ : Fin q => Finset.range M),
        ψ ((Ξ ((φ.baseChange (EulerStage ω' degx pos n)).repr
          (eulerLoopCoeff ω' degx pos H n (-(k₀ : ℤ) - 1)
            (eulerJTerm degΓ' ω' degx pos emb corr φ deg dualClass (fun _ => 1) n t
              ⟨q, d, k, i, k₀⟩)) i₀)).coeff a) =
      ∑ᶠ e : (I ×ₗ (ℕ ×ₗ ℤ)) →₀ ℕ, if e.degree = q then
        ψ (u d * superMonomial y e) *
          φ.repr (((-1 : LaurentPolynomial H) ^ ((e.toMultiset.countP
              fun b : I ×ₗ (ℕ ×ₗ ℤ) => decide (Odd (deg (ofLex b).1)) = true) * deg i) *
            (dual i * AddMonoidAlgebra.map (algebraMap ℂ H).toAddMonoidHom
              (descendantBulkCoefficient (fun b : I ×ₗ (ℕ ×ₗ ℤ) => decide (Odd (deg (ofLex b).1))) e
                fun word => LaurentPolynomial.C
                    ((-1 : ℂ) ^ (word.map fun b : I ×ₗ (ℕ ×ₗ ℤ) => (ofLex (ofLex b).2).1).sum) *
                  LaurentPolynomial.T (word.map fun b : I ×ₗ (ℕ ×ₗ ℤ) => (ofLex (ofLex b).2).2).sum *
                  corr (word.length + 1) d
                    (Fin.snoc (fun j => φ (ofLex (word.get j)).1) (φ i))
                    (Fin.snoc (fun j => (ofLex (ofLex (word.get j)).2).1) k₀)))).coeff a) i₀
      else 0 := by
  classical
  let odd : I ×ₗ (ℕ ×ₗ ℤ) → Bool := fun b => decide (Odd (deg (ofLex b).1))
  let ϑ : I ×ₗ (ℕ ×ₗ ℤ) → ℤ := fun b => (deg (ofLex b).1 : ℤ)
  let P : I → ℕ → LaurentPolynomial A := fun i' k' =>
    Ξ ((φ.baseChange (EulerStage ω' degx pos n)).repr
      (eulerLoopCoeff ω' degx pos H n (k' : ℤ) t) i')
  let dualPy : LaurentPolynomial ℂ :=
    ∑ c' ∈ (dual i).coeff.support,
      LaurentPolynomial.C (φ.repr ((dual i).coeff c') i₀) * LaurentPolynomial.T c'
  let U : Finset (I ×ₗ (ℕ ×ₗ ℤ)) :=
    (Finset.univ : Finset I).biUnion fun i' =>
      (Finset.range M).biUnion fun k' =>
        (P i' k').coeff.support.image fun c' => toLex (i', toLex (k', c'))
  have hU : ∀ i' k' c', toLex (i', toLex (k', c')) ∈ U ↔
      k' < M ∧ c' ∈ (P i' k').coeff.support := by
    intro i' k' c'
    constructor
    · intro h
      simp only [U, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_range,
        Finset.mem_image] at h
      rcases h with ⟨i'', k'', hk'', c'', hc'', heq⟩
      have h1 := toLex_inj.mp heq
      simp only [Prod.mk.injEq] at h1
      rcases h1 with ⟨rfl, h2⟩
      have h2' := toLex_inj.mp h2
      simp only [Prod.mk.injEq] at h2'
      rcases h2' with ⟨rfl, rfl⟩
      exact ⟨hk'', hc''⟩
    · rintro ⟨hk', hc'⟩
      simp only [U, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_range,
        Finset.mem_image]
      exact ⟨i', k', hk', c', hc', rfl⟩
  let g0 : List (I ×ₗ (ℕ ×ₗ ℤ)) → LaurentPolynomial ℂ := fun word =>
    LaurentPolynomial.C ((-1 : ℂ) ^
        (word.map fun b : I ×ₗ (ℕ ×ₗ ℤ) => (ofLex (ofLex b).2).1).sum) *
      LaurentPolynomial.T
        (word.map fun b : I ×ₗ (ℕ ×ₗ ℤ) => (ofLex (ofLex b).2).2).sum *
      corr (word.length + 1) d
        (Fin.snoc (fun j => φ (ofLex (word.get j)).1) (φ i))
        (Fin.snoc (fun j => (ofLex (ofLex (word.get j)).2).1) k₀)
  let cword : List (I ×ₗ (ℕ ×ₗ ℤ)) → ℂ := fun word =>
    (-1 : ℂ) ^ (word.countP odd * deg i) * (dualPy * g0 word).coeff a
  let Lℂ : LaurentPolynomial ℂ →ₗ[ℂ] ℂ :=
    (Finsupp.lapply a).comp
      ((AddMonoidAlgebra.coeffLinearEquiv ℂ).toLinearMap.comp
        (LinearMap.mulLeft ℂ dualPy))
  let L : LaurentPolynomial ℂ →ₗ[ℚ] ℂ := Lℂ.restrictScalars ℚ
  have hL : ∀ Z : LaurentPolynomial ℂ, L Z = (dualPy * Z).coeff a := by
    intro Z
    change ((AddMonoidAlgebra.coeffLinearEquiv ℂ) (dualPy * Z)) a =
      (dualPy * Z).coeff a
    rfl
  have hDesc_formula : ∀ e : (I ×ₗ (ℕ ×ₗ ℤ)) →₀ ℕ,
      descendantBulkCoefficient odd e cword =
        (-1 : ℂ) ^ (e.toMultiset.countP (fun b : I ×ₗ (ℕ ×ₗ ℤ) => odd b = true) * deg i) *
          (dualPy * descendantBulkCoefficient odd e g0).coeff a := by
    intro e
    have hcword : cword = fun word => (-1 : ℂ) ^ (word.countP odd * deg i) *
        L (g0 word) := by
      funext word
      simp only [cword, hL]
    have hmul := descendantBulkCoefficient_mul_sign_const odd e
      (fun word => L (g0 word)) (deg i)
    have hlin : L (descendantBulkCoefficient odd e g0) =
        descendantBulkCoefficient odd e (fun word => L (g0 word)) :=
      descendantBulkCoefficient_map_linear L odd e g0
    calc descendantBulkCoefficient odd e cword
        = descendantBulkCoefficient odd e (fun word =>
            (-1 : ℂ) ^ (word.countP odd * deg i) * L (g0 word)) := by
              rw [hcword]
      _ = (-1 : ℂ) ^ (e.toMultiset.toList.countP odd * deg i) *
            descendantBulkCoefficient odd e (fun word => L (g0 word)) := hmul
      _ = (-1 : ℂ) ^ (e.toMultiset.toList.countP odd * deg i) *
            L (descendantBulkCoefficient odd e g0) := by rw [← hlin]
      _ = (-1 : ℂ) ^ (e.toMultiset.toList.countP odd * deg i) *
            (dualPy * descendantBulkCoefficient odd e g0).coeff a := by rw [hL]
      _ = (-1 : ℂ) ^ (e.toMultiset.countP (fun b : I ×ₗ (ℕ ×ₗ ℤ) => odd b = true) * deg i) *
            (dualPy * descendantBulkCoefficient odd e g0).coeff a := by
              rw [multiset_countP_eq_list_countP e.toMultiset odd]
  have hTerm_body : ∀ e : (I ×ₗ (ℕ ×ₗ ℤ)) →₀ ℕ,
      ψ (u d * superMonomial y e) *
        φ.repr (((-1 : LaurentPolynomial H) ^
            ((e.toMultiset.countP fun b : I ×ₗ (ℕ ×ₗ ℤ) =>
              decide (Odd (deg (ofLex b).1)) = true) * deg i) *
          (dual i * AddMonoidAlgebra.map (algebraMap ℂ H).toAddMonoidHom
            (descendantBulkCoefficient (fun b : I ×ₗ (ℕ ×ₗ ℤ) =>
              decide (Odd (deg (ofLex b).1))) e g0))).coeff a) i₀
      = ψ (u d * superMonomial y e) * descendantBulkCoefficient odd e cword := by
    intro e
    let Q : LaurentPolynomial ℂ := descendantBulkCoefficient odd e g0
    rw [show (fun b : I ×ₗ (ℕ ×ₗ ℤ) => decide (Odd (deg (ofLex b).1))) = odd from rfl]
    rw [repr_negOnePow_mul_coeff φ
      (e.toMultiset.countP (fun b : I ×ₗ (ℕ ×ₗ ℤ) => odd b = true) * deg i)
      (dual i * AddMonoidAlgebra.map (algebraMap ℂ H).toAddMonoidHom Q) a i₀]
    rw [repr_mul_map_algebraMap_coeff φ (dual i) i₀ Q a]
    change ψ (u d * superMonomial y e) *
      ((-1 : ℂ) ^ (e.toMultiset.countP (fun b : I ×ₗ (ℕ ×ₗ ℤ) => odd b = true) * deg i) *
        (dualPy * Q).coeff a) = ψ (u d * superMonomial y e) *
          descendantBulkCoefficient odd e cword
    rw [hDesc_formula e]
  have hZeroC : ∀ e : (I ×ₗ (ℕ ×ₗ ℤ)) →₀ ℕ, e.degree = q →
      ¬ e.support ⊆ U →
      ψ (u d * superMonomial y e) * descendantBulkCoefficient odd e cword = 0 := by
    intro e hdeg hnot
    obtain ⟨b, hb, hbU⟩ := Finset.not_subset.mp hnot
    let i' : I := (ofLex b).1
    let k' : ℕ := (ofLex (ofLex b).2).1
    let c' : ℤ := (ofLex (ofLex b).2).2
    have hb_eq : b = toLex (i', toLex (k', c')) := by
      simp [i', k', c']
    have hbU' : toLex (i', toLex (k', c')) ∉ U := by
      rw [← hb_eq]
      exact hbU
    have hcond : ¬ (k' < M ∧ c' ∈ (P i' k').coeff.support) := by
      intro hc
      exact hbU' ((hU i' k' c').mpr hc)
    have hcase : M ≤ k' ∨ c' ∉ (P i' k').coeff.support := by
      by_cases hk : k' < M
      · right
        intro hc
        exact hcond ⟨hk, hc⟩
      · left
        omega
    rcases hcase with hMk | hc'
    · have hQ0 : descendantBulkCoefficient odd e g0 = 0 := by
        refine descendantBulkCoefficient_eq_zero_of_forall_words odd e g0 ?_
        intro word hw
        have hperm : word.Perm (e.toMultiset.toList) :=
          List.mem_permutations.mp (List.mem_toFinset.mp hw)
        have hb_mem_list : b ∈ e.toMultiset.toList := by
          rw [Multiset.mem_toList]
          exact (Finsupp.mem_toMultiset e b).mpr hb
        have hb_word : b ∈ word := hperm.mem_iff.mpr hb_mem_list
        obtain ⟨idx, hidx⟩ := List.mem_iff_get.mp hb_word
        have hlen : word.length = q := by
          rw [hperm.length_eq, Multiset.length_toList]
          have hcard : Multiset.card e.toMultiset = e.degree := by
            rw [Finsupp.card_toMultiset, Finsupp.degree_apply]
            rfl
          rw [hcard, hdeg]
        let xw : Fin (word.length + 1) → H :=
          Fin.snoc (fun j : Fin word.length => φ (ofLex (word.get j)).1) (φ i)
        let bw : Fin (word.length + 1) → ℕ :=
          Fin.snoc (fun j : Fin word.length => (ofLex (ofLex (word.get j)).2).1) k₀
        have hgen : ∀ (m : ℕ), m = q → ∀ (x : Fin (m+1) → H) (bb : Fin (m+1) → ℕ),
            (∃ j, M ≤ bb j) → corr (m+1) d x bb = 0 := by
          intro m hm x bb hbb
          subst hm
          exact hM x bb hbb
        have hcorr_w : corr (word.length + 1) d xw bw = 0 := by
          refine hgen word.length hlen xw bw ?_
          refine ⟨Fin.castSucc idx, ?_⟩
          simp only [bw, Fin.snoc_castSucc]
          rw [hidx]
          simpa [i', k', c'] using hMk
        have hg0w : g0 word = 0 := by
          dsimp only [g0]
          rw [hcorr_w, mul_zero]
        exact hg0w
      have hdescwt0 : descendantBulkCoefficient odd e cword = 0 := by
        rw [hDesc_formula e, hQ0]
        simp
      rw [hdescwt0, mul_zero]
    · have hyb : y b = 0 := by
        have hcoeff0 : (P i' k').coeff c' = 0 := Finsupp.notMem_support_iff.mp hc'
        have h1 : y (toLex (i', toLex (k', c'))) = 0 := by
          rw [← hy i' k' c', hcoeff0]
        rwa [← hb_eq] at h1
      have hsup0 : superMonomial y e = 0 :=
        superMonomial_eq_zero_of_eq_zero y e b hb hyb
      rw [hsup0]
      simp
  let F : (Fin q → I ×ₗ (ℕ ×ₗ ℤ)) → ℂ := fun bvec =>
    (-1 : ℂ) ^ (∑ j : Fin q, (ofLex (ofLex (bvec j)).2).1) *
      ((((-1 : ℂ) ^ (((List.ofFn fun j : Fin q =>
              decide (Odd (deg ((ofLex (bvec j)).1)))).countP id) * (deg i)) *
          (-1 : ℂ) ^ (((List.ofFn fun j : Fin q =>
              decide (Odd (deg ((ofLex (bvec j)).1)))).countP id) *
            (((List.ofFn fun j : Fin q =>
              decide (Odd (deg ((ofLex (bvec j)).1)))).countP id) - 1) / 2)) *
        ((dualPy * corr (q+1) d
            (Fin.snoc (α := fun _ => H) (fun j => φ ((ofLex (bvec j)).1)) (φ i))
            (Fin.snoc (α := fun _ => ℕ) (fun j => (ofLex (ofLex (bvec j)).2).1) k₀)).coeff
          (a - ∑ j : Fin q, (ofLex (ofLex (bvec j)).2).2))) *
        ψ (u d * (List.ofFn fun j : Fin q => y (bvec j)).prod))
  have hF_triple : ∀ (k : Fin q → ℕ) (w : Fin q → I) (c : Fin q → ℤ),
      F (fun j => toLex (w j, toLex (k j, c j))) =
        (-1 : ℂ) ^ (∑ j : Fin q, k j) *
          ((((-1 : ℂ) ^ (((List.ofFn fun j : Fin q =>
                decide (Odd (deg (w j)))).countP id) * (deg i)) *
              (-1 : ℂ) ^ (((List.ofFn fun j : Fin q =>
                  decide (Odd (deg (w j)))).countP id) *
                (((List.ofFn fun j : Fin q =>
                  decide (Odd (deg (w j)))).countP id) - 1) / 2)) *
            ((dualPy * corr (q+1) d
                (Fin.snoc (α := fun _ => H) (fun j => φ (w j)) (φ i))
                (Fin.snoc (α := fun _ => ℕ) k k₀)).coeff (a - ∑ j : Fin q, c j))) *
            ψ (u d * (List.ofFn fun j : Fin q =>
              y (toLex (w j, toLex (k j, c j)))).prod)) := by
    intro k w c
    dsimp only [F]
    simp only [ofLex_toLex]
    ac_rfl
  have hLHS_step1 :
      (∑ k ∈ Fintype.piFinset (fun _ : Fin q => Finset.range M),
          ψ ((Ξ ((φ.baseChange (EulerStage ω' degx pos n)).repr
            (eulerLoopCoeff ω' degx pos H n (-(k₀ : ℤ) - 1)
              (eulerJTerm degΓ' ω' degx pos emb corr φ deg dualClass (fun _ => 1) n t
                ⟨q, d, k, i, k₀⟩)) i₀)).coeff a)) =
        (q.factorial : ℂ)⁻¹ *
          ∑ k ∈ Fintype.piFinset (fun _ : Fin q => Finset.range M),
            ∑ w : Fin q → I,
              ∑ c ∈ Fintype.piFinset (fun j : Fin q => (P (w j) (k j)).coeff.support),
                F (fun j => toLex (w j, toLex (k j, c j))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [LHS_summand_eq_nested degΓ' hdeg ω' degx pos emb corr φ deg dualClass dual hdual
      n t Ξ ψ u y hu hT hy hpar q d i k₀ i₀ a k]
    rw [mul_assoc]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun w hw => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c hc => ?_
    exact (hF_triple k w c).symm
  have hF_U : ∀ w' : Fin q → U,
      F (fun j => (w' j : I ×ₗ (ℕ ×ₗ ℤ))) =
        ((-1 : ℂ) ^ (((List.ofFn fun j : Fin q => (w' j : I ×ₗ (ℕ ×ₗ ℤ))).countP odd) *
            (((List.ofFn fun j : Fin q => (w' j : I ×ₗ (ℕ ×ₗ ℤ))).countP odd) - 1) / 2) *
          ψ (u d * (List.ofFn fun j : Fin q => y (w' j)).prod)) *
          cword (List.ofFn fun j : Fin q => (w' j : I ×ₗ (ℕ ×ₗ ℤ))) := by
    intro w'
    let word : List (I ×ₗ (ℕ ×ₗ ℤ)) :=
      List.ofFn fun j : Fin q => (w' j : I ×ₗ (ℕ ×ₗ ℤ))
    have hcount_eq : word.countP odd =
        (List.ofFn fun j : Fin q =>
          decide (Odd (deg ((ofLex ((w' j : I ×ₗ (ℕ ×ₗ ℤ)))).1)))).countP id := by
      have hm : (List.ofFn fun j : Fin q =>
          decide (Odd (deg ((ofLex ((w' j : I ×ₗ (ℕ ×ₗ ℤ)))).1)))) =
          word.map odd := by
        dsimp only [word]
        rw [List.map_ofFn]
        rfl
      rw [hm, List.countP_map]
      rfl
    have hsumK : (word.map fun b : I ×ₗ (ℕ ×ₗ ℤ) => (ofLex (ofLex b).2).1).sum =
        ∑ j : Fin q, (ofLex (ofLex ((w' j : I ×ₗ (ℕ ×ₗ ℤ)))).2).1 := by
      dsimp only [word]
      rw [List.map_ofFn, List.sum_ofFn]
      rfl
    have hsumC : (word.map fun b : I ×ₗ (ℕ ×ₗ ℤ) => (ofLex (ofLex b).2).2).sum =
        ∑ j : Fin q, (ofLex (ofLex ((w' j : I ×ₗ (ℕ ×ₗ ℤ)))).2).2 := by
      dsimp only [word]
      rw [List.map_ofFn, List.sum_ofFn]
      rfl
    have hcorr : corr (word.length + 1) d
        (Fin.snoc (fun j => φ (ofLex (word.get j)).1) (φ i))
        (Fin.snoc (fun j => (ofLex (ofLex (word.get j)).2).1) k₀) =
        corr (q + 1) d
          (Fin.snoc (fun j => φ (ofLex ((w' j : I ×ₗ (ℕ ×ₗ ℤ)))).1) (φ i))
          (Fin.snoc (fun j => (ofLex (ofLex ((w' j : I ×ₗ (ℕ ×ₗ ℤ)))).2).1) k₀) := by
      have hlen : word.length = q := by
        dsimp only [word]
        exact List.length_ofFn
      refine corr_snoc_congr (fun m => corr m d) hlen
        (fun j : Fin word.length => φ (ofLex (word.get j)).1)
        (fun j : Fin q => φ (ofLex ((w' j : I ×ₗ (ℕ ×ₗ ℤ)))).1) ?_ (φ i)
        (fun j : Fin word.length => (ofLex (ofLex (word.get j)).2).1)
        (fun j : Fin q => (ofLex (ofLex ((w' j : I ×ₗ (ℕ ×ₗ ℤ)))).2).1) ?_ k₀
      · intro j
        dsimp only [word]
        rw [List.get_ofFn]
        rfl
      · intro j
        dsimp only [word]
        rw [List.get_ofFn]
        rfl
    dsimp only [F, cword, g0]
    rw [coeff_mul_C_T]
    rw [hsumK, hsumC, hcorr, hcount_eq]
    ac_rfl
  have hodd : ∀ b : I ×ₗ (ℕ ×ₗ ℤ), odd b = true ↔ Odd (ϑ b) := by
    intro b
    simp only [odd, ϑ, decide_eq_true_eq]
    exact (Int.odd_natCast (deg (ofLex b).1)).symm
  have hSW := sum_words_smul_eq_sum_superMonomial
    (B := I ×ₗ (ℕ ×ₗ ℤ)) (R := A) (W := ℂ)
    ϑ y odd hodd hcomm U ψ (u d) q cword
  have hSW' := hSW
  simp only [smul_eq_mul] at hSW'
  have hSum_words :
      (∑ k ∈ Fintype.piFinset (fun _ : Fin q => Finset.range M),
          ∑ w : Fin q → I,
            ∑ c ∈ Fintype.piFinset (fun j : Fin q => (P (w j) (k j)).coeff.support),
              F (fun j => toLex (w j, toLex (k j, c j))))
      = ∑ w' : Fin q → U,
          ((-1 : ℂ) ^ (((List.ofFn fun j : Fin q =>
              (w' j : I ×ₗ (ℕ ×ₗ ℤ))).countP odd) *
              (((List.ofFn fun j : Fin q =>
                (w' j : I ×ₗ (ℕ ×ₗ ℤ))).countP odd) - 1) / 2) *
            ψ (u d * (List.ofFn fun j : Fin q => y (w' j)).prod)) *
            cword (List.ofFn fun j : Fin q => (w' j : I ×ₗ (ℕ ×ₗ ℤ))) := by
    rw [sum_triples_eq_sum_words P U hU F]
    refine Finset.sum_congr rfl fun w' _ => ?_
    exact hF_U w'
  let Body : ((I ×ₗ (ℕ ×ₗ ℤ)) →₀ ℕ) → ℂ := fun e =>
    ψ (u d * superMonomial y e) *
      φ.repr (((-1 : LaurentPolynomial H) ^
        ((e.toMultiset.countP fun b : I ×ₗ (ℕ ×ₗ ℤ) =>
          decide (Odd (deg (ofLex b).1)) = true) * deg i) *
        (dual i * AddMonoidAlgebra.map (algebraMap ℂ H).toAddMonoidHom
          (descendantBulkCoefficient (fun b : I ×ₗ (ℕ ×ₗ ℤ) =>
            decide (Odd (deg (ofLex b).1))) e g0))).coeff a) i₀
  let targetFun : ((I ×ₗ (ℕ ×ₗ ℤ)) →₀ ℕ) → ℂ := fun e =>
    if e.degree = q then Body e else 0
  let swFun : ((I ×ₗ (ℕ ×ₗ ℤ)) →₀ ℕ) → ℂ := fun e =>
    if e.degree = q ∧ e.support ⊆ U then
      ψ (u d * superMonomial y e) * descendantBulkCoefficient odd e cword
    else 0
  have hpoint : ∀ e, swFun e = targetFun e := by
    intro e
    by_cases hdeg : e.degree = q
    · by_cases hsub : e.support ⊆ U
      · dsimp only [swFun, targetFun, Body]
        rw [if_pos ⟨hdeg, hsub⟩, if_pos hdeg]
        exact (hTerm_body e).symm
      · dsimp only [swFun, targetFun, Body]
        rw [if_neg (fun h : e.degree = q ∧ e.support ⊆ U => hsub h.2), if_pos hdeg]
        rw [hTerm_body e, hZeroC e hdeg hsub]
    · dsimp only [swFun, targetFun]
      rw [if_neg (fun h : e.degree = q ∧ e.support ⊆ U => hdeg h.1), if_neg hdeg]
  have hSW_eq_target :
      (∑ᶠ e : (I ×ₗ (ℕ ×ₗ ℤ)) →₀ ℕ, swFun e) =
        ∑ᶠ e : (I ×ₗ (ℕ ×ₗ ℤ)) →₀ ℕ, targetFun e :=
    finsum_congr hpoint
  have hfin : (Function.support targetFun).Finite := by
    refine (finite_finsupp_degree_support_subset U q).subset ?_
    intro e he
    have hne : targetFun e ≠ 0 := he
    by_cases hdeg : e.degree = q
    · refine ⟨hdeg, ?_⟩
      by_contra hsub
      have hzero : targetFun e = 0 := by
        dsimp only [targetFun, Body]
        rw [if_pos hdeg, hTerm_body e, hZeroC e hdeg hsub]
      exact hne hzero
    · have hzero : targetFun e = 0 := by
        dsimp only [targetFun]
        exact if_neg hdeg
      exact absurd hzero hne
  refine ⟨?_, ?_⟩
  · change (Function.support targetFun).Finite
    exact hfin
  · calc
      (∑ k ∈ Fintype.piFinset (fun _ : Fin q => Finset.range M),
          ψ ((Ξ ((φ.baseChange (EulerStage ω' degx pos n)).repr
            (eulerLoopCoeff ω' degx pos H n (-(k₀ : ℤ) - 1)
              (eulerJTerm degΓ' ω' degx pos emb corr φ deg dualClass (fun _ => 1) n t
                ⟨q, d, k, i, k₀⟩)) i₀)).coeff a))
          = (q.factorial : ℂ)⁻¹ *
              ∑ w' : Fin q → U,
                ((-1 : ℂ) ^ (((List.ofFn fun j : Fin q =>
                    (w' j : I ×ₗ (ℕ ×ₗ ℤ))).countP odd) *
                    (((List.ofFn fun j : Fin q =>
                      (w' j : I ×ₗ (ℕ ×ₗ ℤ))).countP odd) - 1) / 2) *
                  ψ (u d * (List.ofFn fun j : Fin q => y (w' j)).prod)) *
                  cword (List.ofFn fun j : Fin q => (w' j : I ×ₗ (ℕ ×ₗ ℤ))) := by
            rw [hLHS_step1, hSum_words]
      _ = (∑ᶠ e : (I ×ₗ (ℕ ×ₗ ℤ)) →₀ ℕ, swFun e) := hSW'
      _ = (∑ᶠ e : (I ×ₗ (ℕ ×ₗ ℤ)) →₀ ℕ, targetFun e) := hSW_eq_target

end HodgeAtoms
