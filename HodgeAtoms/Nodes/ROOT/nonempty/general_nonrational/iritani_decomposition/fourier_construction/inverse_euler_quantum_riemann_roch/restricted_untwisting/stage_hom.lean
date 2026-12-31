module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.word_flow
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Derivative

public section

open scoped BigOperators

namespace HodgeAtoms.QRR

variable {S : Type*} [Ring S] [Algebra ℂ S]

/-- The evaluation at a natural number of the polynomials over a ring that need not be
commutative. -/
noncomputable def evalNat (c : ℕ) : Polynomial S →ₐ[ℂ] S :=
  Polynomial.eval₂AlgHom (AlgHom.id ℂ S) (c : S) fun a => (Nat.cast_commute c a).symm

theorem evalNat_C (c : ℕ) (a : S) : evalNat c (Polynomial.C a) = a :=
  Polynomial.eval₂_C _ _

theorem evalNat_X (c : ℕ) : evalNat c (Polynomial.X : Polynomial S) = c :=
  Polynomial.eval₂_X _ _

theorem evalNat_zero (f : Polynomial S) : evalNat 0 f = f.coeff 0 := by
  induction f using Polynomial.induction_on with
  | C a => rw [evalNat_C, Polynomial.coeff_C_zero]
  | add p q hp hq => rw [map_add, hp, hq, Polynomial.coeff_add]
  | monomial n a _ =>
    rw [map_mul, map_pow, evalNat_X, evalNat_C, Nat.cast_zero, zero_pow (Nat.succ_ne_zero n),
      mul_zero, Polynomial.coeff_C_mul_X_pow, ite_eq_right (Nat.succ_ne_zero n).symm]

/-- The homomorphism from the polynomials in `λ⁻¹` and `u` to the polynomials over a stage: `λ⁻¹` goes
to its class `ε`, and `u` to `1 - X`. -/
noncomputable def stageHom (ε : S) : Polynomial (Polynomial ℂ) →ₐ[ℂ] Polynomial S :=
  Polynomial.eval₂AlgHom ((Polynomial.CAlgHom (R := ℂ) (A := S)).comp (Polynomial.aeval ε))
    (1 - Polynomial.X) fun _ => (Commute.one_right _).sub_right (Polynomial.commute_X _).symm

theorem stageHom_C (ε : S) (a : Polynomial ℂ) :
    stageHom ε (Polynomial.C a) = Polynomial.C (Polynomial.aeval ε a) :=
  Polynomial.eval₂_C _ _

theorem stageHom_X (ε : S) : stageHom ε Polynomial.X = 1 - Polynomial.X :=
  Polynomial.eval₂_X _ _

theorem evalNat_zero_stageHom (ε : S) (f : Polynomial (Polynomial ℂ)) :
    evalNat 0 (stageHom ε f) = Polynomial.aeval ε (f.eval 1) := by
  induction f using Polynomial.induction_on with
  | C a => rw [stageHom_C, evalNat_C, Polynomial.eval_C]
  | add p q hp hq => rw [map_add, map_add, hp, hq, Polynomial.eval_add, map_add]
  | monomial n a _ =>
    rw [map_mul, map_mul, map_pow, map_pow, stageHom_C, stageHom_X, evalNat_C, map_sub, map_one,
      evalNat_X]
    simp

theorem evalNat_one_stageHom (ε : S) (f : Polynomial (Polynomial ℂ)) :
    evalNat 1 (stageHom ε f) = Polynomial.aeval ε (f.eval 0) := by
  induction f using Polynomial.induction_on with
  | C a => rw [stageHom_C, evalNat_C, Polynomial.eval_C]
  | add p q hp hq => rw [map_add, map_add, hp, hq, Polynomial.eval_add, map_add]
  | monomial n a _ =>
    rw [map_mul, map_mul, map_pow, map_pow, stageHom_C, stageHom_X, evalNat_C, map_sub, map_one,
      evalNat_X]
    simp

theorem derivative_stageHom (ε : S) (f : Polynomial (Polynomial ℂ)) :
    Polynomial.derivative (stageHom ε f) = -stageHom ε (Polynomial.derivative f) := by
  induction f using Polynomial.induction_on with
  | C a => rw [stageHom_C, Polynomial.derivative_C, Polynomial.derivative_C, map_zero, neg_zero]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, map_add, neg_add]
  | monomial n a ih =>
    rw [pow_succ, ← mul_assoc]
    generalize Polynomial.C a * Polynomial.X ^ n = f at ih ⊢
    rw [map_mul, Polynomial.derivative_mul, ih, Polynomial.derivative_mul, map_add, map_mul,
      map_mul, stageHom_X]
    simp only [Polynomial.derivative_sub, Polynomial.derivative_one, Polynomial.derivative_X,
      map_one, zero_sub, mul_neg, mul_one, neg_add, neg_mul]

theorem aeval_central (ε : S) (hε : ∀ s, ε * s = s * ε) (a : Polynomial ℂ) (s : S) :
    Polynomial.aeval ε a * s = s * Polynomial.aeval ε a := by
  induction a using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, add_mul, mul_add, hp, hq]
  | monomial n c =>
    rw [Polynomial.aeval_monomial, mul_assoc, ((show Commute ε s from hε s).pow_left n).eq,
      ← mul_assoc, Algebra.commutes c s, mul_assoc]

theorem C_central (c : S) (hc : ∀ s, c * s = s * c) (f : Polynomial S) :
    Polynomial.C c * f = f * Polynomial.C c := by
  ext n
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_mul_C, hc]

theorem stageHom_central (ε : S) (hε : ∀ s, ε * s = s * ε) (f : Polynomial (Polynomial ℂ))
    (g : Polynomial S) : stageHom ε f * g = g * stageHom ε f := by
  induction f using Polynomial.induction_on with
  | C a => rw [stageHom_C, C_central _ (aeval_central ε hε a)]
  | add p q hp hq => rw [map_add, add_mul, mul_add, hp, hq]
  | monomial n a ih =>
    have hX : ∀ g : Polynomial S, (1 - Polynomial.X) * g = g * (1 - Polynomial.X) := fun g => by
      rw [sub_mul, mul_sub, one_mul, mul_one, Polynomial.X_mul]
    rw [pow_succ, ← mul_assoc, map_mul, stageHom_X, mul_assoc, hX, ← mul_assoc, ih, mul_assoc]

/-- The values of the homomorphism are even. -/
theorem aeval_even {P : ZMod 2 → AddSubgroup S} (hP : IsSuperParity P)
    (hPc : ∀ a (c : ℂ) x, x ∈ P a → c • x ∈ P a) (ε : S) (hε : ε ∈ P 0) (a : Polynomial ℂ) :
    Polynomial.aeval ε a ∈ P 0 := by
  have hpow : ∀ n : ℕ, ε ^ n ∈ P 0 := fun n => by
    induction n with
    | zero => rw [pow_zero]; exact hP.one_mem
    | succ n ih => rw [pow_succ]; simpa using hP.mul_mem 0 0 _ _ ih hε
  induction a using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | monomial n c =>
    rw [Polynomial.aeval_monomial, ← Algebra.smul_def]
    exact hPc 0 c _ (hpow n)

theorem stageHom_even {P : ZMod 2 → AddSubgroup S} (hP : IsSuperParity P)
    (hPc : ∀ a (c : ℂ) x, x ∈ P a → c • x ∈ P a) (ε : S) (hε : ε ∈ P 0)
    (f : Polynomial (Polynomial ℂ)) : ∀ n, (stageHom ε f).coeff n ∈ P 0 := by
  induction f using Polynomial.induction_on with
  | C a =>
    intro n
    rw [stageHom_C, Polynomial.coeff_C]
    split_ifs
    · exact aeval_even hP hPc ε hε a
    · exact zero_mem _
  | add p q hp hq =>
    intro n
    rw [map_add, Polynomial.coeff_add]
    exact add_mem (hp n) (hq n)
  | monomial n a ih =>
    intro m
    rw [pow_succ, ← mul_assoc, map_mul, stageHom_X, mul_sub, mul_one, Polynomial.coeff_sub]
    refine sub_mem (ih m) ?_
    cases m with
    | zero => rw [Polynomial.mul_coeff_zero, Polynomial.coeff_X_zero, mul_zero]; exact zero_mem _
    | succ m => rw [Polynomial.coeff_mul_X]; exact ih m

/-! ### Word sums under homomorphisms -/

theorem map_wordProd {T : Type*} [Ring T] (f : S →+* T) {m : ℕ} (e : Fin m → ℤ) (g : Fin m → S) :
    f (wordProd e g) = wordProd e fun i => f (g i) := by
  rw [wordProd_def, wordProd_def, map_zsmul, map_list_prod, List.map_ofFn]
  rfl

variable {Λ : Type*} [Fintype Λ] {dg : Λ → ℤ}

theorem map_wordSeries {T : Type*} [Ring T] [Algebra ℂ T] (f : S →ₐ[ℂ] T) (K : ℕ)
    (C : ∀ m, (Fin m → Λ) → S) (t : Λ → S) :
    f (wordSeries dg K C t) = wordSeries dg K (fun m w => f (C m w)) fun l => f (t l) := by
  simp only [wordSeries_def, wordSum_def, map_sum, map_smul, map_mul]
  refine Finset.sum_congr rfl fun m _ => congrArg _ (Finset.sum_congr rfl fun w _ => ?_)
  congr 1
  exact map_wordProd (f : S →+* T) _ _

theorem wordSeries_congr (K : ℕ) (C C' : ∀ m, (Fin m → Λ) → S) (t t' : Λ → S)
    (h : ∀ m, m ≤ K → ∀ w, C m w = C' m w) (ht : ∀ l, t l = t' l) :
    wordSeries dg K C t = wordSeries dg K C' t' := by
  obtain rfl : t = t' := funext ht
  simp only [wordSeries_def, wordSum_def]
  refine Finset.sum_congr rfl fun m hm => congrArg _ (Finset.sum_congr rfl fun w _ => ?_)
  rw [h m (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))]

end HodgeAtoms.QRR
