module

public import TauCeti.RingTheory.ReesAlgebra.Extended
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.Noetherian.Defs

public section

open scoped Pointwise

namespace HodgeAtoms

universe v

private lemma int_toNat_add_le (a b : ℤ) : (a + b).toNat ≤ a.toNat + b.toNat := by
  have htoInt : ((a + b).toNat : ℤ) ≤ (a.toNat : ℤ) + (b.toNat : ℤ) := by
    rcases le_or_gt 0 a with ha | ha <;> rcases le_or_gt 0 b with hb | hb
    · have h1 := Int.toNat_of_nonneg (add_nonneg ha hb)
      have h2 := Int.toNat_of_nonneg ha
      have h3 := Int.toNat_of_nonneg hb
      omega
    · by_cases hab : 0 ≤ a + b
      · have h1 := Int.toNat_of_nonneg hab
        have h2 := Int.toNat_of_nonneg ha
        have hb0 : (b.toNat : ℤ) = 0 := by
          rw [Int.toNat_of_nonpos (by omega : b ≤ 0)]
          rfl
        omega
      · have h1 : ((a + b).toNat : ℤ) = 0 := by
          rw [Int.toNat_of_nonpos (by omega)]
          rfl
        have hb0 : (0 : ℤ) ≤ b.toNat := Int.natCast_nonneg _
        have ha0 : (0 : ℤ) ≤ a.toNat := Int.natCast_nonneg _
        omega
    · by_cases hab : 0 ≤ a + b
      · have h1 := Int.toNat_of_nonneg hab
        have hb2 := Int.toNat_of_nonneg hb
        have ha0 : (a.toNat : ℤ) = 0 := by
          rw [Int.toNat_of_nonpos (by omega : a ≤ 0)]
          rfl
        omega
      · have h1 : ((a + b).toNat : ℤ) = 0 := by
          rw [Int.toNat_of_nonpos (by omega)]
          rfl
        have ha0 : (0 : ℤ) ≤ a.toNat := Int.natCast_nonneg _
        have hb0 : (0 : ℤ) ≤ b.toNat := Int.natCast_nonneg _
        omega
    · have h1 : ((a + b).toNat : ℤ) = 0 := by
        rw [Int.toNat_of_nonpos (by omega)]
        rfl
      have ha0 : (0 : ℤ) ≤ a.toNat := Int.natCast_nonneg _
      have hb0 : (0 : ℤ) ≤ b.toNat := Int.natCast_nonneg _
      omega
  exact_mod_cast htoInt

private lemma int_toNat_sub_neg (n : ℤ) :
    (n.toNat : ℤ) - ((-n).toNat : ℤ) = n := by
  rcases le_or_gt 0 n with hn | hn
  · have hn' : -n ≤ 0 := by omega
    rw [Int.toNat_of_nonneg hn, Int.toNat_of_nonpos hn']
    ring
  · have hn' : 0 ≤ -n := by omega
    rw [Int.toNat_of_nonpos (by omega : n ≤ 0), Int.toNat_of_nonneg hn']
    ring

lemma int_le_nat_of_toNat_le {a : ℤ} {n : ℕ} (h : a.toNat ≤ n) : a ≤ (n : ℤ) := by
  have ha : a ≤ (a.toNat : ℤ) := by
    rcases le_or_gt 0 a with hpos | hneg
    · exact le_of_eq (Int.toNat_of_nonneg hpos).symm
    · exact le_trans (le_of_lt hneg) (Int.natCast_nonneg _)
  have hcast : (a.toNat : ℤ) ≤ (n : ℤ) := by exact_mod_cast h
  exact ha.trans hcast

private lemma ideal_mul_swap_rearrange {R : Type v} [CommRing R] (I J : Ideal R) (a b c d : ℕ) :
    (I ^ a * J ^ b) * (I ^ c * J ^ d) =
      (I ^ a * I ^ c) * (J ^ b * J ^ d) := by
  calc
    (I ^ a * J ^ b) * (I ^ c * J ^ d)
        = I ^ a * (J ^ b * (I ^ c * J ^ d)) :=
          Ideal.mul_assoc (I := I ^ a) (J := J ^ b) (K := I ^ c * J ^ d)
    _ = I ^ a * ((J ^ b * I ^ c) * J ^ d) :=
          congrArg (fun X => I ^ a * X)
            (Ideal.mul_assoc (I := J ^ b) (J := I ^ c) (K := J ^ d)).symm
    _ = I ^ a * ((I ^ c * J ^ b) * J ^ d) := by
          rw [Ideal.mul_comm (J ^ b) (I ^ c)]
    _ = I ^ a * (I ^ c * (J ^ b * J ^ d)) := by
          rw [Ideal.mul_assoc (I := I ^ c) (J := J ^ b) (K := J ^ d)]
    _ = (I ^ a * I ^ c) * (J ^ b * J ^ d) :=
          (Ideal.mul_assoc (I := I ^ a) (J := I ^ c) (K := J ^ b * J ^ d)).symm

private lemma ideal_mul_pow_mul_le {R : Type v} [CommRing R] (I J : Ideal R) {a b c d p q : ℕ}
    (h1 : p ≤ a + c) (h2 : q ≤ b + d) :
    (I ^ a * J ^ b) * (I ^ c * J ^ d) ≤ I ^ p * J ^ q := by
  have hI : I ^ a * I ^ c ≤ I ^ p := by
    rw [← pow_add]
    exact Ideal.pow_le_pow_right h1
  have hJ : J ^ b * J ^ d ≤ J ^ q := by
    rw [← pow_add]
    exact Ideal.pow_le_pow_right h2
  rw [ideal_mul_swap_rearrange I J a b c d]
  exact Ideal.mul_mono hI hJ

/-- Double extended Rees algebra `B(I, J) = ⨁_{a,b ∈ ℤ} (I^{a⁺} J^{b⁺}) s^a t^b`
as a subalgebra of the group ring `R[ℤ × ℤ]`. -/
noncomputable def doubleExtRees {R : Type v} [CommRing R] (I J : Ideal R) :
    Subalgebra R (AddMonoidAlgebra R (ℤ × ℤ)) where
  carrier := { f | ∀ p : ℤ × ℤ, f.coeff p ∈ I ^ p.1.toNat * J ^ p.2.toNat }
  add_mem' {f g} hf hg p := by
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    exact add_mem (hf p) (hg p)
  algebraMap_mem' r p := by
    have hsingle : algebraMap R (AddMonoidAlgebra R (ℤ × ℤ)) r =
        AddMonoidAlgebra.single (0 : ℤ × ℤ) r := by
      simpa using congrFun (AddMonoidAlgebra.coe_algebraMap (R := R) (A := R)
        (M := ℤ × ℤ)) r
    rw [hsingle]
    by_cases hp : p = (0 : ℤ × ℤ)
    · subst hp
      simpa using (show r ∈ (⊤ : Submodule R R) from trivial)
    · simp [AddMonoidAlgebra.coeff_single, hp]
  mul_mem' {f g} hf hg p := by
    classical
    rw [AddMonoidAlgebra.coeff_mul]
    refine Ideal.sum_mem _ fun q _ => Ideal.sum_mem _ fun s _ => ?_
    dsimp only
    split_ifs with h
    · subst h
      have hle1 : (q + s).1.toNat ≤ q.1.toNat + s.1.toNat := by
        simpa using int_toNat_add_le q.1 s.1
      have hle2 : (q + s).2.toNat ≤ q.2.toNat + s.2.toNat := by
        simpa using int_toNat_add_le q.2 s.2
      have hmem : f.coeff q * g.coeff s ∈
          (I ^ q.1.toNat * J ^ q.2.toNat) * (I ^ s.1.toNat * J ^ s.2.toNat) :=
        Ideal.mul_mem_mul (hf q) (hg s)
      exact ideal_mul_pow_mul_le I J hle1 hle2 hmem
    · exact zero_mem _

namespace doubleExtRees

variable {R : Type v} [CommRing R] (I J : Ideal R)

private lemma mem_iff_aux {f : AddMonoidAlgebra R (ℤ × ℤ)} :
    f ∈ doubleExtRees I J ↔
      ∀ p : ℤ × ℤ, f.coeff p ∈ I ^ p.1.toNat * J ^ p.2.toNat := Iff.rfl

@[simp]
lemma mem_iff {f : AddMonoidAlgebra R (ℤ × ℤ)} :
    f ∈ doubleExtRees I J ↔
      ∀ p : ℤ × ℤ, f.coeff p ∈ I ^ p.1.toNat * J ^ p.2.toNat :=
  mem_iff_aux I J

private lemma coeff_mem_aux (f : doubleExtRees I J) (p : ℤ × ℤ) :
    ((f : doubleExtRees I J) : AddMonoidAlgebra R (ℤ × ℤ)).coeff p ∈
      I ^ p.1.toNat * J ^ p.2.toNat := f.property p

@[simp]
lemma coeff_mem (f : doubleExtRees I J) (p : ℤ × ℤ) :
    ((f : doubleExtRees I J) : AddMonoidAlgebra R (ℤ × ℤ)).coeff p ∈
      I ^ p.1.toNat * J ^ p.2.toNat :=
  coeff_mem_aux I J f p

/-- The monomial `single p c` as an element of `doubleExtRees I J`. -/
noncomputable def mono (p : ℤ × ℤ) (c : R)
    (hc : c ∈ I ^ p.1.toNat * J ^ p.2.toNat) : doubleExtRees I J :=
  ⟨AddMonoidAlgebra.single p c, by
    intro q
    by_cases hq : q = p
    · subst hq
      simpa using hc
    · simp [AddMonoidAlgebra.coeff_single, hq]⟩

private lemma mono_val_aux (p : ℤ × ℤ) (c : R)
    (hc : c ∈ I ^ p.1.toNat * J ^ p.2.toNat) :
    ((mono I J p c hc : doubleExtRees I J) : AddMonoidAlgebra R (ℤ × ℤ)) =
      AddMonoidAlgebra.single p c := rfl

@[simp]
lemma mono_val (p : ℤ × ℤ) (c : R)
    (hc : c ∈ I ^ p.1.toNat * J ^ p.2.toNat) :
    ((mono I J p c hc : doubleExtRees I J) : AddMonoidAlgebra R (ℤ × ℤ)) =
      AddMonoidAlgebra.single p c := mono_val_aux I J p c hc

lemma mono_mem_mul {p q : ℤ × ℤ} {c d : R}
    (hc : c ∈ I ^ p.1.toNat * J ^ p.2.toNat)
    (hd : d ∈ I ^ q.1.toNat * J ^ q.2.toNat) :
    c * d ∈ I ^ (p + q).1.toNat * J ^ (p + q).2.toNat := by
  have hle1 : (p + q).1.toNat ≤ p.1.toNat + q.1.toNat := by
    simpa using int_toNat_add_le p.1 q.1
  have hle2 : (p + q).2.toNat ≤ p.2.toNat + q.2.toNat := by
    simpa using int_toNat_add_le p.2 q.2
  have hmem : c * d ∈ (I ^ p.1.toNat * J ^ p.2.toNat) *
      (I ^ q.1.toNat * J ^ q.2.toNat) := Ideal.mul_mem_mul hc hd
  exact ideal_mul_pow_mul_le I J hle1 hle2 hmem

lemma mono_mul (p q : ℤ × ℤ) (c d : R)
    (hc : c ∈ I ^ p.1.toNat * J ^ p.2.toNat)
    (hd : d ∈ I ^ q.1.toNat * J ^ q.2.toNat) :
    mono I J p c hc * mono I J q d hd =
      mono I J (p + q) (c * d) (mono_mem_mul I J hc hd) := by
  apply Subtype.ext
  rw [Subalgebra.coe_mul, mono_val, mono_val, mono_val, AddMonoidAlgebra.single_mul_single]

/-- The parameter `u = s⁻¹`. -/
noncomputable def u : doubleExtRees I J :=
  ⟨AddMonoidAlgebra.single ((-1 : ℤ), (0 : ℤ)) 1, by
    intro p
    by_cases hp : p = (-1, 0)
    · subst hp
      simp
    · simp [AddMonoidAlgebra.coeff_single, hp]⟩

/-- The parameter `v = t⁻¹`. -/
noncomputable def v : doubleExtRees I J :=
  ⟨AddMonoidAlgebra.single ((0 : ℤ), (-1 : ℤ)) 1, by
    intro p
    by_cases hp : p = (0, -1)
    · subst hp
      simp
    · simp [AddMonoidAlgebra.coeff_single, hp]⟩

private lemma u_val_aux : ((u I J : doubleExtRees I J) : AddMonoidAlgebra R (ℤ × ℤ)) =
    AddMonoidAlgebra.single ((-1 : ℤ), (0 : ℤ)) (1 : R) := rfl

@[simp]
lemma u_val : ((u I J : doubleExtRees I J) : AddMonoidAlgebra R (ℤ × ℤ)) =
    AddMonoidAlgebra.single ((-1 : ℤ), (0 : ℤ)) 1 := u_val_aux I J

private lemma v_val_aux : ((v I J : doubleExtRees I J) : AddMonoidAlgebra R (ℤ × ℤ)) =
    AddMonoidAlgebra.single ((0 : ℤ), (-1 : ℤ)) (1 : R) := rfl

@[simp]
lemma v_val : ((v I J : doubleExtRees I J) : AddMonoidAlgebra R (ℤ × ℤ)) =
    AddMonoidAlgebra.single ((0 : ℤ), (-1 : ℤ)) 1 := v_val_aux I J

lemma u_pow_val (n : ℕ) :
    (((u I J) ^ n : doubleExtRees I J) : AddMonoidAlgebra R (ℤ × ℤ)) =
      AddMonoidAlgebra.single (-(n : ℤ), 0) 1 := by
  induction n with
  | zero =>
    simp [AddMonoidAlgebra.one_def]
    rfl
  | succ n ih =>
    rw [pow_succ, Subalgebra.coe_mul, ih, u_val, AddMonoidAlgebra.single_mul_single]
    congr 1
    · ext <;> simp [Nat.cast_add] <;> ring
    · simp

lemma v_pow_val (n : ℕ) :
    (((v I J) ^ n : doubleExtRees I J) : AddMonoidAlgebra R (ℤ × ℤ)) =
      AddMonoidAlgebra.single ((0 : ℤ), -(n : ℤ)) 1 := by
  induction n with
  | zero =>
    simp [AddMonoidAlgebra.one_def]
    rfl
  | succ n ih =>
    rw [pow_succ, Subalgebra.coe_mul, ih, v_val, AddMonoidAlgebra.single_mul_single]
    congr 1
    · ext <;> simp [Nat.cast_add] <;> ring
    · simp

lemma uv_pow_val (n : ℕ) :
    (((u I J * v I J) ^ n : doubleExtRees I J) : AddMonoidAlgebra R (ℤ × ℤ)) =
      AddMonoidAlgebra.single (-(n : ℤ), -(n : ℤ)) 1 := by
  induction n with
  | zero =>
    simp [AddMonoidAlgebra.one_def]
    rfl
  | succ n ih =>
    rw [pow_succ, Subalgebra.coe_mul, ih]
    have huv : ((u I J * v I J : doubleExtRees I J) :
        AddMonoidAlgebra R (ℤ × ℤ)) = AddMonoidAlgebra.single ((-1 : ℤ), (-1 : ℤ)) 1 := by
      rw [Subalgebra.coe_mul, u_val, v_val, AddMonoidAlgebra.single_mul_single]
      simp
    rw [huv, AddMonoidAlgebra.single_mul_single]
    congr 1
    · ext <;> simp [Nat.cast_add] <;> ring
    · simp

private lemma isRegular_u_aux : IsRegular (u I J) := by
  constructor
  · intro a b h
    apply Subtype.ext
    have h' := congrArg (fun x : doubleExtRees I J =>
      (x : AddMonoidAlgebra R (ℤ × ℤ))) h
    change AddMonoidAlgebra.single ((-1 : ℤ), (0 : ℤ)) 1 * (a : AddMonoidAlgebra R (ℤ × ℤ)) =
      AddMonoidAlgebra.single ((-1 : ℤ), (0 : ℤ)) 1 * (b : AddMonoidAlgebra R (ℤ × ℤ)) at h'
    have h1 : AddMonoidAlgebra.single ((1 : ℤ), (0 : ℤ)) (1 : R) *
        AddMonoidAlgebra.single ((-1 : ℤ), (0 : ℤ)) (1 : R) = 1 := by
      rw [AddMonoidAlgebra.single_mul_single]
      simp [AddMonoidAlgebra.one_def]
      rfl
    have hmul := congrArg (fun x => AddMonoidAlgebra.single ((1 : ℤ), (0 : ℤ)) (1 : R) * x) h'
    simpa [← mul_assoc, h1, one_mul] using hmul
  · intro a b h
    apply Subtype.ext
    have h' := congrArg (fun x : doubleExtRees I J =>
      (x : AddMonoidAlgebra R (ℤ × ℤ))) h
    change (a : AddMonoidAlgebra R (ℤ × ℤ)) * AddMonoidAlgebra.single ((-1 : ℤ), (0 : ℤ)) 1 =
      (b : AddMonoidAlgebra R (ℤ × ℤ)) * AddMonoidAlgebra.single ((-1 : ℤ), (0 : ℤ)) 1 at h'
    have h1 : AddMonoidAlgebra.single ((-1 : ℤ), (0 : ℤ)) (1 : R) *
        AddMonoidAlgebra.single ((1 : ℤ), (0 : ℤ)) (1 : R) = 1 := by
      rw [AddMonoidAlgebra.single_mul_single]
      simp [AddMonoidAlgebra.one_def]
      rfl
    have hmul := congrArg (fun x => x * AddMonoidAlgebra.single ((1 : ℤ), (0 : ℤ)) (1 : R)) h'
    simpa [mul_assoc, h1, mul_one] using hmul

private lemma isRegular_v_aux : IsRegular (v I J) := by
  constructor
  · intro a b h
    apply Subtype.ext
    have h' := congrArg (fun x : doubleExtRees I J =>
      (x : AddMonoidAlgebra R (ℤ × ℤ))) h
    change AddMonoidAlgebra.single ((0 : ℤ), (-1 : ℤ)) 1 * (a : AddMonoidAlgebra R (ℤ × ℤ)) =
      AddMonoidAlgebra.single ((0 : ℤ), (-1 : ℤ)) 1 * (b : AddMonoidAlgebra R (ℤ × ℤ)) at h'
    have h1 : AddMonoidAlgebra.single ((0 : ℤ), (1 : ℤ)) (1 : R) *
        AddMonoidAlgebra.single ((0 : ℤ), (-1 : ℤ)) (1 : R) = 1 := by
      rw [AddMonoidAlgebra.single_mul_single]
      simp [AddMonoidAlgebra.one_def]
      rfl
    have hmul := congrArg (fun x => AddMonoidAlgebra.single ((0 : ℤ), (1 : ℤ)) (1 : R) * x) h'
    simpa [← mul_assoc, h1, one_mul] using hmul
  · intro a b h
    apply Subtype.ext
    have h' := congrArg (fun x : doubleExtRees I J =>
      (x : AddMonoidAlgebra R (ℤ × ℤ))) h
    change (a : AddMonoidAlgebra R (ℤ × ℤ)) * AddMonoidAlgebra.single ((0 : ℤ), (-1 : ℤ)) 1 =
      (b : AddMonoidAlgebra R (ℤ × ℤ)) * AddMonoidAlgebra.single ((0 : ℤ), (-1 : ℤ)) 1 at h'
    have h1 : AddMonoidAlgebra.single ((0 : ℤ), (-1 : ℤ)) (1 : R) *
        AddMonoidAlgebra.single ((0 : ℤ), (1 : ℤ)) (1 : R) = 1 := by
      rw [AddMonoidAlgebra.single_mul_single]
      simp [AddMonoidAlgebra.one_def]
      rfl
    have hmul := congrArg (fun x => x * AddMonoidAlgebra.single ((0 : ℤ), (1 : ℤ)) (1 : R)) h'
    simpa [mul_assoc, h1, mul_one] using hmul

private lemma isRegular_uv_aux : IsRegular (u I J * v I J) := by
  have huv_val : ((u I J * v I J : doubleExtRees I J) :
      AddMonoidAlgebra R (ℤ × ℤ)) = AddMonoidAlgebra.single ((-1 : ℤ), (-1 : ℤ)) 1 := by
    rw [Subalgebra.coe_mul, u_val, v_val, AddMonoidAlgebra.single_mul_single]
    simp
  constructor
  · intro a b h
    apply Subtype.ext
    have h' : AddMonoidAlgebra.single ((-1 : ℤ), (-1 : ℤ)) (1 : R) *
          (a : AddMonoidAlgebra R (ℤ × ℤ)) =
        AddMonoidAlgebra.single ((-1 : ℤ), (-1 : ℤ)) (1 : R) *
          (b : AddMonoidAlgebra R (ℤ × ℤ)) := by
      have hraw := congrArg (fun x : doubleExtRees I J =>
        (x : AddMonoidAlgebra R (ℤ × ℤ))) h
      simpa [Subalgebra.coe_mul, u_val, v_val, AddMonoidAlgebra.single_mul_single] using hraw
    have h1 : AddMonoidAlgebra.single ((1 : ℤ), (1 : ℤ)) (1 : R) *
        AddMonoidAlgebra.single ((-1 : ℤ), (-1 : ℤ)) (1 : R) = 1 := by
      rw [AddMonoidAlgebra.single_mul_single]
      simp [AddMonoidAlgebra.one_def]
      rfl
    have hmul := congrArg (fun x => AddMonoidAlgebra.single ((1 : ℤ), (1 : ℤ)) (1 : R) * x) h'
    simpa [← mul_assoc, h1, one_mul] using hmul
  · intro a b h
    apply Subtype.ext
    have h' : (a : AddMonoidAlgebra R (ℤ × ℤ)) *
          AddMonoidAlgebra.single ((-1 : ℤ), (-1 : ℤ)) (1 : R) =
        (b : AddMonoidAlgebra R (ℤ × ℤ)) *
          AddMonoidAlgebra.single ((-1 : ℤ), (-1 : ℤ)) (1 : R) := by
      have hraw := congrArg (fun x : doubleExtRees I J =>
        (x : AddMonoidAlgebra R (ℤ × ℤ))) h
      simpa [Subalgebra.coe_mul, u_val, v_val, AddMonoidAlgebra.single_mul_single] using hraw
    have h1 : AddMonoidAlgebra.single ((-1 : ℤ), (-1 : ℤ)) (1 : R) *
        AddMonoidAlgebra.single ((1 : ℤ), (1 : ℤ)) (1 : R) = 1 := by
      rw [AddMonoidAlgebra.single_mul_single]
      simp [AddMonoidAlgebra.one_def]
      rfl
    have hmul := congrArg (fun x => x * AddMonoidAlgebra.single ((1 : ℤ), (1 : ℤ)) (1 : R)) h'
    simpa [mul_assoc, h1, mul_one] using hmul

lemma isRegular_u : IsRegular (u I J) := isRegular_u_aux I J

lemma isRegular_v : IsRegular (v I J) := isRegular_v_aux I J

lemma isRegular_uv : IsRegular (u I J * v I J) := isRegular_uv_aux I J

private noncomputable def genI (sI : Finset R) (hIspan : Ideal.span (sI : Set R) = I)
    (a : R) (ha : a ∈ sI) : doubleExtRees I J :=
  mono I J ((1 : ℤ), (0 : ℤ)) a (by
    have haI : a ∈ I := by
      rw [← hIspan]
      exact Ideal.subset_span ha
    simpa using haI)

private noncomputable def genJ (sJ : Finset R) (hJspan : Ideal.span (sJ : Set R) = J)
    (b : R) (hb : b ∈ sJ) : doubleExtRees I J :=
  mono I J ((0 : ℤ), (1 : ℤ)) b (by
    have hbJ : b ∈ J := by
      rw [← hJspan]
      exact Ideal.subset_span hb
    simpa using hbJ)

private noncomputable def singleLin (p : ℤ × ℤ) :
    R →ₗ[R] AddMonoidAlgebra R (ℤ × ℤ) where
  toFun r := AddMonoidAlgebra.single p r
  map_add' r s := AddMonoidAlgebra.single_add p r s
  map_smul' r s := by
    simpa using (AddMonoidAlgebra.smul_single' r p s).symm

private lemma adjoin_eq_top_of_generators (S : Set (doubleExtRees I J))
    (hu : u I J ∈ S) (hv : v I J ∈ S)
    (sI sJ : Finset R) (hIspan : Ideal.span (sI : Set R) = I)
    (hJspan : Ideal.span (sJ : Set R) = J)
    (hIgen : ∀ a (ha : a ∈ sI), genI I J sI hIspan a ha ∈ S)
    (hJgen : ∀ b (hb : b ∈ sJ), genJ I J sJ hJspan b hb ∈ S) :
    Algebra.adjoin R S = ⊤ := by
  classical
  let A : Subalgebra R (doubleExtRees I J) := Algebra.adjoin R S
  let Ab : Subalgebra R (AddMonoidAlgebra R (ℤ × ℤ)) :=
    A.map (doubleExtRees I J).val
  have hgenI : ∀ a (ha : a ∈ sI),
      AddMonoidAlgebra.single ((1 : ℤ), (0 : ℤ)) a ∈ Ab := by
    intro a ha
    exact Subalgebra.mem_map.mpr ⟨genI I J sI hIspan a ha,
      Algebra.subset_adjoin (hIgen a ha), rfl⟩
  have hgenJ : ∀ b (hb : b ∈ sJ),
      AddMonoidAlgebra.single ((0 : ℤ), (1 : ℤ)) b ∈ Ab := by
    intro b hb
    exact Subalgebra.mem_map.mpr ⟨genJ I J sJ hJspan b hb,
      Algebra.subset_adjoin (hJgen b hb), rfl⟩
  have hIpow : ∀ (m : ℕ) (r : R), r ∈ I ^ m →
      AddMonoidAlgebra.single ((m : ℤ), (0 : ℤ)) r ∈ Ab := by
    intro m
    induction m with
    | zero =>
      intro r hr
      have hsingle : AddMonoidAlgebra.single ((0 : ℤ), (0 : ℤ)) r ∈ Ab := by
        change AddMonoidAlgebra.single (0 : ℤ × ℤ) r ∈ Ab
        exact (Subalgebra.mem_map (f := (doubleExtRees I J).val)).mpr
          ⟨algebraMap R (doubleExtRees I J) r, A.algebraMap_mem r, by simp⟩
      exact hsingle
    | succ m ih =>
      intro r hr
      have hr' : r ∈ I ^ m * I := by
        simpa [pow_succ] using hr
      refine Submodule.mul_induction_on (M := I ^ m) (N := I) hr' ?_ ?_
      · intro x hxI y hyI
        have hxy : AddMonoidAlgebra.single (((m + 1 : ℕ) : ℤ), (0 : ℤ)) (x * y) =
            AddMonoidAlgebra.single ((m : ℤ), (0 : ℤ)) x *
              AddMonoidAlgebra.single ((1 : ℤ), (0 : ℤ)) y := by
          rw [AddMonoidAlgebra.single_mul_single]
          simp [Nat.cast_add]
        have hy_span : y ∈ Submodule.span R (sI : Set R) := by
          rw [show Submodule.span R (sI : Set R) = I from hIspan]
          exact hyI
        obtain ⟨f, hf_supp, hsum⟩ := (Submodule.mem_span_finset).mp hy_span
        have hsingle_y : AddMonoidAlgebra.single ((1 : ℤ), (0 : ℤ)) y =
            ∑ a ∈ sI, f a • AddMonoidAlgebra.single ((1 : ℤ), (0 : ℤ)) a := by
          calc
            AddMonoidAlgebra.single ((1 : ℤ), (0 : ℤ)) y
                = singleLin ((1 : ℤ), (0 : ℤ)) (∑ a ∈ sI, f a • a) := by
                  rw [hsum]
                  rfl
            _ = ∑ a ∈ sI, f a • singleLin ((1 : ℤ), (0 : ℤ)) a := by
                  rw [map_sum]
                  exact Finset.sum_congr rfl fun a _ => map_smul _ _ _
            _ = ∑ a ∈ sI, f a • AddMonoidAlgebra.single ((1 : ℤ), (0 : ℤ)) a := rfl
        have hyAb : AddMonoidAlgebra.single ((1 : ℤ), (0 : ℤ)) y ∈ Ab := by
          rw [hsingle_y]
          exact Ab.sum_mem fun a ha =>
            Ab.smul_mem (hgenI a ha) (f a)
        rw [hxy]
        exact Ab.mul_mem (ih x hxI) hyAb
      · intro x y hx hy
        rw [AddMonoidAlgebra.single_add]
        exact Ab.add_mem hx hy
  have hJpow : ∀ (n : ℕ) (r : R), r ∈ J ^ n →
      AddMonoidAlgebra.single ((0 : ℤ), (n : ℤ)) r ∈ Ab := by
    intro n
    induction n with
    | zero =>
      intro r hr
      have hsingle : AddMonoidAlgebra.single ((0 : ℤ), (0 : ℤ)) r ∈ Ab := by
        change AddMonoidAlgebra.single (0 : ℤ × ℤ) r ∈ Ab
        exact (Subalgebra.mem_map (f := (doubleExtRees I J).val)).mpr
          ⟨algebraMap R (doubleExtRees I J) r, A.algebraMap_mem r, by simp⟩
      exact hsingle
    | succ n ih =>
      intro r hr
      have hr' : r ∈ J ^ n * J := by
        simpa [pow_succ] using hr
      refine Submodule.mul_induction_on (M := J ^ n) (N := J) hr' ?_ ?_
      · intro x hxJ y hyJ
        have hxy : AddMonoidAlgebra.single ((0 : ℤ), ((n + 1 : ℕ) : ℤ)) (x * y) =
            AddMonoidAlgebra.single ((0 : ℤ), (n : ℤ)) x *
              AddMonoidAlgebra.single ((0 : ℤ), (1 : ℤ)) y := by
          rw [AddMonoidAlgebra.single_mul_single]
          simp [Nat.cast_add]
        have hy_span : y ∈ Submodule.span R (sJ : Set R) := by
          rw [show Submodule.span R (sJ : Set R) = J from hJspan]
          exact hyJ
        obtain ⟨f, hf_supp, hsum⟩ := (Submodule.mem_span_finset).mp hy_span
        have hsingle_y : AddMonoidAlgebra.single ((0 : ℤ), (1 : ℤ)) y =
            ∑ a ∈ sJ, f a • AddMonoidAlgebra.single ((0 : ℤ), (1 : ℤ)) a := by
          calc
            AddMonoidAlgebra.single ((0 : ℤ), (1 : ℤ)) y
                = singleLin ((0 : ℤ), (1 : ℤ)) (∑ a ∈ sJ, f a • a) := by
                  rw [hsum]
                  rfl
            _ = ∑ a ∈ sJ, f a • singleLin ((0 : ℤ), (1 : ℤ)) a := by
                  rw [map_sum]
                  exact Finset.sum_congr rfl fun a _ => map_smul _ _ _
            _ = ∑ a ∈ sJ, f a • AddMonoidAlgebra.single ((0 : ℤ), (1 : ℤ)) a := rfl
        have hyAb : AddMonoidAlgebra.single ((0 : ℤ), (1 : ℤ)) y ∈ Ab := by
          rw [hsingle_y]
          exact Ab.sum_mem fun b hb => Ab.smul_mem (hgenJ b hb) (f b)
        rw [hxy]
        exact Ab.mul_mem (ih x hxJ) hyAb
      · intro x y hx hy
        rw [AddMonoidAlgebra.single_add]
        exact Ab.add_mem hx hy
  have hmix : ∀ (a b : ℕ) (x : R), x ∈ I ^ a * J ^ b →
      AddMonoidAlgebra.single ((a : ℤ), (b : ℤ)) x ∈ Ab := by
    intro a b x hx
    refine Submodule.mul_induction_on (M := I ^ a) (N := J ^ b) hx ?_ ?_
    · intro u hu v hv
      have hxy : AddMonoidAlgebra.single ((a : ℤ), (b : ℤ)) (u * v) =
          AddMonoidAlgebra.single ((a : ℤ), (0 : ℤ)) u *
            AddMonoidAlgebra.single ((0 : ℤ), (b : ℤ)) v := by
        rw [AddMonoidAlgebra.single_mul_single]
        simp
      rw [hxy]
      exact Ab.mul_mem (hIpow a u hu) (hJpow b v hv)
    · intro x y hx hy
      rw [AddMonoidAlgebra.single_add]
      exact Ab.add_mem hx hy
  have huA : u I J ∈ A := Algebra.subset_adjoin hu
  have hvA : v I J ∈ A := Algebra.subset_adjoin hv
  have hmono_mem : ∀ (p : ℤ × ℤ) (c : R) (hc : c ∈ I ^ p.1.toNat * J ^ p.2.toNat),
      mono I J p c hc ∈ A := by
    intro p c hc
    let pos1 := p.1.toNat
    let pos2 := p.2.toNat
    let neg1 := (-p.1).toNat
    let neg2 := (-p.2).toNat
    have hmix_mem : AddMonoidAlgebra.single ((pos1 : ℤ), (pos2 : ℤ)) c ∈ Ab :=
      hmix pos1 pos2 c hc
    have hu_pow_Ab : (((u I J) ^ neg1 : doubleExtRees I J) :
        AddMonoidAlgebra R (ℤ × ℤ)) ∈ Ab :=
      Subalgebra.mem_map.mpr ⟨(u I J) ^ neg1, A.pow_mem huA neg1, rfl⟩
    have hv_pow_Ab : (((v I J) ^ neg2 : doubleExtRees I J) :
        AddMonoidAlgebra R (ℤ × ℤ)) ∈ Ab :=
      Subalgebra.mem_map.mpr ⟨(v I J) ^ neg2, A.pow_mem hvA neg2, rfl⟩
    have hprod_Ab : (((u I J) ^ neg1 : doubleExtRees I J) :
          AddMonoidAlgebra R (ℤ × ℤ)) *
        (((v I J) ^ neg2 : doubleExtRees I J) :
          AddMonoidAlgebra R (ℤ × ℤ)) *
        AddMonoidAlgebra.single ((pos1 : ℤ), (pos2 : ℤ)) c ∈ Ab :=
      Ab.mul_mem (Ab.mul_mem hu_pow_Ab hv_pow_Ab) hmix_mem
    have hval : (((u I J) ^ neg1 : doubleExtRees I J) :
          AddMonoidAlgebra R (ℤ × ℤ)) *
        (((v I J) ^ neg2 : doubleExtRees I J) :
          AddMonoidAlgebra R (ℤ × ℤ)) *
        AddMonoidAlgebra.single ((pos1 : ℤ), (pos2 : ℤ)) c =
          AddMonoidAlgebra.single p c := by
      rw [u_pow_val, v_pow_val, AddMonoidAlgebra.single_mul_single,
        AddMonoidAlgebra.single_mul_single]
      congr 1
      · ext
        · dsimp only [pos1, pos2, neg1, neg2]
          have h1 := int_toNat_sub_neg p.1
          simp only [Prod.fst_add, Prod.snd_add]
          omega
        · dsimp only [pos1, pos2, neg1, neg2]
          have h2 := int_toNat_sub_neg p.2
          simp only [Prod.fst_add, Prod.snd_add]
          omega
      · simp
    have hsingle_Ab : AddMonoidAlgebra.single p c ∈ Ab := by
      rw [← hval]
      exact hprod_Ab
    obtain ⟨b, hbA, hbval⟩ := Subalgebra.mem_map.mp hsingle_Ab
    have hb_eq : mono I J p c hc = b := by
      apply Subtype.ext
      rw [mono_val]
      simpa using hbval.symm
    rw [hb_eq]
    exact hbA
  have hdecomp : ∀ f : doubleExtRees I J,
      f = ∑ p ∈ ((f : AddMonoidAlgebra R (ℤ × ℤ))).coeff.support,
        mono I J p (((f : AddMonoidAlgebra R (ℤ × ℤ))).coeff p) (f.property p) := by
    intro f
    apply Subtype.ext
    have hsum := (AddMonoidAlgebra.sum_coeff_single
      (f : AddMonoidAlgebra R (ℤ × ℤ))).symm
    simpa [Finsupp.sum, mono] using hsum
  rw [eq_top_iff]
  intro f _
  rw [hdecomp f]
  exact A.sum_mem fun p hp => hmono_mem p (((f : AddMonoidAlgebra R (ℤ × ℤ))).coeff p)
    (f.property p)

/-- The double extended Rees algebra of two ideals of a Noetherian ring is of finite type. -/
theorem finiteType [IsNoetherianRing R] :
    Algebra.FiniteType R (doubleExtRees I J) := by
  classical
  obtain ⟨sI, hIspan⟩ := IsNoetherian.noetherian I
  obtain ⟨sJ, hJspan⟩ := IsNoetherian.noetherian J
  let t : Finset (doubleExtRees I J) :=
    {u I J, v I J} ∪
      (sI.attach.image (fun a => genI I J sI hIspan a.1 a.2)) ∪
      (sJ.attach.image (fun b => genJ I J sJ hJspan b.1 b.2))
  have hu : u I J ∈ (t : Set (doubleExtRees I J)) := by
    simp [t]
  have hv : v I J ∈ (t : Set (doubleExtRees I J)) := by
    simp [t]
  have hIgen : ∀ a (ha : a ∈ sI), genI I J sI hIspan a ha ∈ (t : Set (doubleExtRees I J)) := by
    intro a ha
    simp only [t, Finset.coe_union, Finset.coe_image, Set.mem_union, Set.mem_image,
      Set.mem_singleton_iff]
    refine Or.inl (Or.inr ⟨⟨a, ha⟩, Finset.mem_attach _ _, rfl⟩)
  have hJgen : ∀ b (hb : b ∈ sJ), genJ I J sJ hJspan b hb ∈ (t : Set (doubleExtRees I J)) := by
    intro b hb
    simp only [t, Finset.coe_union, Finset.coe_image, Set.mem_union, Set.mem_image,
      Set.mem_singleton_iff]
    refine Or.inr ⟨⟨b, hb⟩, Finset.mem_attach _ _, rfl⟩
  have hadj := adjoin_eq_top_of_generators I J (t : Set (doubleExtRees I J))
    hu hv sI sJ hIspan hJspan hIgen hJgen
  exact ⟨t, hadj⟩

/-- The coordinate-swap additive equivalence. -/
private def swapAdd : ℤ × ℤ ≃+ ℤ × ℤ where
  toFun p := (p.2, p.1)
  invFun p := (p.2, p.1)
  left_inv p := rfl
  right_inv p := rfl
  map_add' p q := rfl

/-- Coordinate swap `B(I, J) ≃ₐ[R] B(J, I)` exchanging `u` and `v`. -/
noncomputable def swap : doubleExtRees I J ≃ₐ[R] doubleExtRees J I := by
  let h1 : doubleExtRees I J →ₐ[R] AddMonoidAlgebra R (ℤ × ℤ) :=
    (AddMonoidAlgebra.mapDomainAlgHom R R swapAdd.toAddMonoidHom).comp
      (doubleExtRees I J).val
  let f : doubleExtRees I J →ₐ[R] doubleExtRees J I :=
    AlgHom.codRestrict h1 (doubleExtRees J I) (by
      intro x p
      have hxval : h1 x = AddMonoidAlgebra.mapDomain (swapAdd : ℤ × ℤ → ℤ × ℤ)
          (x : AddMonoidAlgebra R (ℤ × ℤ)) := by
        simp [h1, AddMonoidAlgebra.mapDomainAlgHom_apply]
      change (h1 x).coeff p ∈ J ^ p.1.toNat * I ^ p.2.toNat
      rw [hxval, AddMonoidAlgebra.coeff_mapDomain]
      change (Finsupp.mapDomain swapAdd.toEquiv
        ((x : AddMonoidAlgebra R (ℤ × ℤ)).coeff)) p ∈ J ^ p.1.toNat * I ^ p.2.toNat
      rw [Finsupp.mapDomain_equiv_apply]
      have hx := x.property (p.2, p.1)
      simpa [swapAdd, Ideal.mul_comm] using hx)
  let h2 : doubleExtRees J I →ₐ[R] AddMonoidAlgebra R (ℤ × ℤ) :=
    (AddMonoidAlgebra.mapDomainAlgHom R R swapAdd.symm.toAddMonoidHom).comp
      (doubleExtRees J I).val
  let g : doubleExtRees J I →ₐ[R] doubleExtRees I J :=
    AlgHom.codRestrict h2 (doubleExtRees I J) (by
      intro x p
      have hxval : h2 x = AddMonoidAlgebra.mapDomain (swapAdd.symm : ℤ × ℤ → ℤ × ℤ)
          (x : AddMonoidAlgebra R (ℤ × ℤ)) := by
        simp [h2, AddMonoidAlgebra.mapDomainAlgHom_apply]
      change (h2 x).coeff p ∈ I ^ p.1.toNat * J ^ p.2.toNat
      rw [hxval, AddMonoidAlgebra.coeff_mapDomain]
      change (Finsupp.mapDomain swapAdd.symm.toEquiv
        ((x : AddMonoidAlgebra R (ℤ × ℤ)).coeff)) p ∈ I ^ p.1.toNat * J ^ p.2.toNat
      rw [Finsupp.mapDomain_equiv_apply]
      have hx := x.property (p.2, p.1)
      simpa [swapAdd, Ideal.mul_comm] using hx)
  refine AlgEquiv.ofAlgHom f g ?_ ?_
  · apply AlgHom.ext
    intro x
    apply Subtype.ext
    dsimp only [f, g, h1, h2, AlgHom.comp_apply]
    change AddMonoidAlgebra.mapDomain (swapAdd : ℤ × ℤ → ℤ × ℤ)
      (AddMonoidAlgebra.mapDomain (swapAdd.symm : ℤ × ℤ → ℤ × ℤ)
        (x : AddMonoidAlgebra R (ℤ × ℤ))) = (x : AddMonoidAlgebra R (ℤ × ℤ))
    apply AddMonoidAlgebra.ext
    ext p
    rw [AddMonoidAlgebra.coeff_mapDomain, AddMonoidAlgebra.coeff_mapDomain]
    change (Finsupp.mapDomain swapAdd.toEquiv
      (Finsupp.mapDomain swapAdd.symm.toEquiv
        ((x : AddMonoidAlgebra R (ℤ × ℤ)).coeff))) p =
      ((x : AddMonoidAlgebra R (ℤ × ℤ)).coeff) p
    rw [Finsupp.mapDomain_equiv_apply, Finsupp.mapDomain_equiv_apply]
    simp [swapAdd]
  · apply AlgHom.ext
    intro x
    apply Subtype.ext
    dsimp only [f, g, h1, h2, AlgHom.comp_apply]
    change AddMonoidAlgebra.mapDomain (swapAdd.symm : ℤ × ℤ → ℤ × ℤ)
      (AddMonoidAlgebra.mapDomain (swapAdd : ℤ × ℤ → ℤ × ℤ)
        (x : AddMonoidAlgebra R (ℤ × ℤ))) = (x : AddMonoidAlgebra R (ℤ × ℤ))
    apply AddMonoidAlgebra.ext
    ext p
    rw [AddMonoidAlgebra.coeff_mapDomain, AddMonoidAlgebra.coeff_mapDomain]
    change (Finsupp.mapDomain swapAdd.symm.toEquiv
      (Finsupp.mapDomain swapAdd.toEquiv
        ((x : AddMonoidAlgebra R (ℤ × ℤ)).coeff))) p =
      ((x : AddMonoidAlgebra R (ℤ × ℤ)).coeff) p
    rw [Finsupp.mapDomain_equiv_apply, Finsupp.mapDomain_equiv_apply]
    simp [swapAdd]

@[simp]
lemma swap_u : swap I J (u I J) = v J I := by
  apply Subtype.ext
  dsimp only [swap]
  change AddMonoidAlgebra.mapDomain (swapAdd : ℤ × ℤ → ℤ × ℤ)
    (AddMonoidAlgebra.single ((-1 : ℤ), (0 : ℤ)) 1) =
    AddMonoidAlgebra.single ((0 : ℤ), (-1 : ℤ)) 1
  rw [AddMonoidAlgebra.mapDomain_single]
  rfl

@[simp]
lemma swap_v : swap I J (v I J) = u J I := by
  apply Subtype.ext
  dsimp only [swap]
  change AddMonoidAlgebra.mapDomain (swapAdd : ℤ × ℤ → ℤ × ℤ)
    (AddMonoidAlgebra.single ((0 : ℤ), (-1 : ℤ)) 1) =
    AddMonoidAlgebra.single ((-1 : ℤ), (0 : ℤ)) 1
  rw [AddMonoidAlgebra.mapDomain_single]
  rfl

/-- The coordinate swap sends a monomial with exponent `p` to the monomial with
the coordinates exchanged. -/
lemma swap_mono (p : ℤ × ℤ) (c : R)
    (hc : c ∈ I ^ p.1.toNat * J ^ p.2.toNat) :
    swap I J (mono I J p c hc) =
      mono J I (p.2, p.1) c (by simpa [Ideal.mul_comm] using hc) := by
  apply Subtype.ext
  dsimp only [swap]
  simp only [mono_val]
  change AddMonoidAlgebra.mapDomain (swapAdd : ℤ × ℤ → ℤ × ℤ)
    (AddMonoidAlgebra.single p c) =
    AddMonoidAlgebra.single (p.2, p.1) c
  rw [AddMonoidAlgebra.mapDomain_single]
  rfl

/-- The inclusion makes the ambient group ring an algebra over `doubleExtRees I J`. -/
noncomputable instance instAlgebra :
    Algebra (doubleExtRees I J) (AddMonoidAlgebra R (ℤ × ℤ)) :=
  Algebra.ofSubsemiring (doubleExtRees I J)

private lemma single_neg_mul_mem (n : ℕ) (z : AddMonoidAlgebra R (ℤ × ℤ))
    (hn : ∀ p ∈ z.coeff.support, p.1 ≤ (n : ℤ) ∧ p.2 ≤ (n : ℤ)) :
    AddMonoidAlgebra.single (-(n : ℤ), -(n : ℤ)) 1 * z ∈ doubleExtRees I J := by
  intro q
  rw [AddMonoidAlgebra.coeff_single_mul_apply]
  have hneg : -(-(n : ℤ), -(n : ℤ)) + q =
      ((n : ℤ) + q.1, (n : ℤ) + q.2) := by
    ext <;> simp <;> ring
  rw [hneg, one_mul]
  by_cases hp : ((n : ℤ) + q.1, (n : ℤ) + q.2) ∈ z.coeff.support
  · have hqmem := hn _ hp
    have hq1 : q.1 ≤ 0 := by omega
    have hq2 : q.2 ≤ 0 := by omega
    have hq1n : q.1.toNat = 0 := Int.toNat_of_nonpos hq1
    have hq2n : q.2.toNat = 0 := Int.toNat_of_nonpos hq2
    rw [hq1n, hq2n]
    simp
  · have hz : z.coeff ((n : ℤ) + q.1, (n : ℤ) + q.2) = 0 :=
      Finsupp.notMem_support_iff.mp hp
    rw [hz]
    exact zero_mem _

/-- `R[ℤ × ℤ]` is the localization of `B(I, J)` at `u * v`. -/
theorem isLocalization_uv :
    IsLocalization.Away (u I J * v I J) (AddMonoidAlgebra R (ℤ × ℤ)) := by
  classical
  have huv_val : ((u I J * v I J : doubleExtRees I J) :
      AddMonoidAlgebra R (ℤ × ℤ)) = AddMonoidAlgebra.single ((-1 : ℤ), (-1 : ℤ)) 1 := by
    rw [Subalgebra.coe_mul, u_val, v_val, AddMonoidAlgebra.single_mul_single]
    simp
  have hmap : ∀ x : doubleExtRees I J,
      algebraMap (doubleExtRees I J) (AddMonoidAlgebra R (ℤ × ℤ)) x =
        (x : AddMonoidAlgebra R (ℤ × ℤ)) := by
    intro x
    exact Algebra.algebraMap_ofSubsemiring_apply (doubleExtRees I J) x
  have hunit_val : IsUnit ((u I J * v I J : doubleExtRees I J) :
      AddMonoidAlgebra R (ℤ × ℤ)) := by
    let a : AddMonoidAlgebra R (ℤ × ℤ) := AddMonoidAlgebra.single ((-1 : ℤ), (-1 : ℤ)) 1
    let b : AddMonoidAlgebra R (ℤ × ℤ) := AddMonoidAlgebra.single ((1 : ℤ), (1 : ℤ)) 1
    have hab : a * b = 1 := by
      dsimp only [a, b]
      rw [AddMonoidAlgebra.single_mul_single]
      simp [AddMonoidAlgebra.one_def]
      rfl
    have hba : b * a = 1 := by
      dsimp only [a, b]
      rw [AddMonoidAlgebra.single_mul_single]
      simp [AddMonoidAlgebra.one_def]
      rfl
    rw [huv_val]
    exact ⟨⟨a, b, hab, hba⟩, rfl⟩
  refine IsLocalization.Away.mk (u I J * v I J) ?_ ?_ ?_
  · rw [hmap]
    exact hunit_val
  · intro z
    let n : ℕ := z.coeff.support.sup (fun p : ℤ × ℤ => max p.1.toNat p.2.toNat)
    have hn : ∀ p ∈ z.coeff.support, p.1 ≤ (n : ℤ) ∧ p.2 ≤ (n : ℤ) := by
      intro p hp
      have hmax : max p.1.toNat p.2.toNat ≤ n := Finset.le_sup (f := fun p : ℤ × ℤ =>
        max p.1.toNat p.2.toNat) hp
      exact ⟨int_le_nat_of_toNat_le (le_trans (le_max_left _ _) hmax),
        int_le_nat_of_toNat_le (le_trans (le_max_right _ _) hmax)⟩
    let a : doubleExtRees I J :=
      ⟨AddMonoidAlgebra.single (-(n : ℤ), -(n : ℤ)) 1 * z,
        single_neg_mul_mem I J n z hn⟩
    refine ⟨n, a, ?_⟩
    change z * (((u I J * v I J) ^ n : doubleExtRees I J) :
        AddMonoidAlgebra R (ℤ × ℤ)) = ((a : doubleExtRees I J) :
          AddMonoidAlgebra R (ℤ × ℤ))
    rw [uv_pow_val]
    change z * AddMonoidAlgebra.single (-(n : ℤ), -(n : ℤ)) 1 =
      AddMonoidAlgebra.single (-(n : ℤ), -(n : ℤ)) 1 * z
    exact mul_comm z _
  · intro a b h
    refine ⟨0, ?_⟩
    simp only [pow_zero, one_mul]
    apply Subtype.ext
    have h' : (a : AddMonoidAlgebra R (ℤ × ℤ)) = (b : AddMonoidAlgebra R (ℤ × ℤ)) := by
      simpa [hmap] using h
    exact h'

end doubleExtRees

end HodgeAtoms
