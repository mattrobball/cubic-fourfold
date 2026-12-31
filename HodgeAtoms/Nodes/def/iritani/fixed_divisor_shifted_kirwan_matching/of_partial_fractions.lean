module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.fixed_divisor_shifted_kirwan_matching
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.localizedZ
import HodgeAtoms.Nodes.«def».iritani.fixed_divisor_shifted_kirwan_matching.api
import HodgeAtoms.Nodes.«def».iritani.regular_fixed_divisor_kirwan_value.api
import HodgeAtoms.Nodes.«def».iritani.fixed_divisor_ordinary_discrete_mode.api
import HodgeAtoms.Nodes.«def».iritani.fixed_divisor_borel_laurent_evaluation.api
import HodgeAtoms.Nodes.«def».iritani.fixed_divisor_borel_laurent_evaluation.injective
import HodgeAtoms.Nodes.«def».iritani.fixed_divisor_borel_laurent_evaluation.translation
import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors.api
import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.localizedZ.api
import HodgeAtoms.Nodes.«def».iritani.iritani_chern_multiplier_from_cutoff

public noncomputable section

open CategoryTheory

namespace HodgeAtoms

set_option cleanup.letToHave false

/-- The product of the first `N` positive normal weights. -/
private theorem positiveWeights {R : Type*} [CommRing R] (z : R) (N : ℕ) :
    ∏ c ∈ Finset.Ioc (0 : ℤ) N, ((c : R) * z) = (N.factorial : R) * z ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
    have h : Finset.Ioc (0 : ℤ) ((N + 1 : ℕ) : ℤ) =
        insert ((N : ℤ) + 1) (Finset.Ioc (0 : ℤ) N) := by
      ext c
      simp only [Finset.mem_insert, Finset.mem_Ioc, Nat.cast_add, Nat.cast_one]
      omega
    rw [h, Finset.prod_insert (by simp), ih, Nat.factorial_succ, pow_succ]
    push_cast
    ring

/-- The product of the first `M` negative normal weights. -/
private theorem negativeWeights {R : Type*} [CommRing R] (z : R) (M : ℕ) :
    ∏ c ∈ Finset.Ioo (-((M : ℤ) + 1)) 0, ((c : R) * z) = (M.factorial : R) * (-z) ^ M := by
  induction M with
  | zero =>
    have h : Finset.Ioo (-(((0 : ℕ) : ℤ) + 1)) 0 = ∅ := by
      ext c
      simp only [Finset.mem_Ioo, Finset.notMem_empty, iff_false, Nat.cast_zero]
      omega
    rw [h]
    simp
  | succ M ih =>
    have h : Finset.Ioo (-(((M + 1 : ℕ) : ℤ) + 1)) 0 =
        insert (-((M : ℤ) + 1)) (Finset.Ioo (-((M : ℤ) + 1)) 0) := by
      ext c
      simp only [Finset.mem_insert, Finset.mem_Ioo, Nat.cast_add, Nat.cast_one]
      omega
    rw [h, Finset.prod_insert (by simp), ih, Nat.factorial_succ, pow_succ]
    push_cast
    ring

/-- Clearing central denominators from a finite partial fraction sum. -/
private theorem clearDenominators {B ι : Type*} [Ring B] [DecidableEq ι] (T : Finset ι)
    (m : ι → (Subring.center B)ˣ) (g : B) (e : ι → B) :
    (((∏ k ∈ T, m k : (Subring.center B)ˣ) : Subring.center B) : B) *
        (g + ∑ k ∈ T, e k * ((((m k)⁻¹ : (Subring.center B)ˣ) : Subring.center B) : B)) =
      (((∏ k ∈ T, m k : (Subring.center B)ˣ) : Subring.center B) : B) * g +
        ∑ k ∈ T, e k *
          (((∏ l ∈ T.erase k, m l : (Subring.center B)ˣ) : Subring.center B) : B) := by
  rw [mul_add, Finset.mul_sum]
  refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun k hk => ?_)
  have h : (∏ l ∈ T, m l) * (m k)⁻¹ = ∏ l ∈ T.erase k, m l := by
    rw [← Finset.prod_erase_mul T m hk, mul_inv_cancel_right]
  rw [← h, Units.val_mul, Subring.coe_mul, ← mul_assoc,
    ← Subring.mem_center_iff.mp (Subtype.coe_prop _) (e k), mul_assoc]

/-- A numerator and a central denominator for the translated partial fraction
expression times its Chern multiplier, with the value read at the central point. -/
private theorem shiftedValue {A B R : Type*} [Ring A] [Ring B] [CommRing R] [Algebra ℂ R]
    (κ : R →+* A) (hκ : ∀ (r : R) (x : A), Commute x (κ r)) (Φ : Polynomial A →+* B)
    (factor : ℤ → (Subring.center B)ˣ) (zu : Rˣ) (pt : R) (s : ℤ)
    (hfac : ∀ c : ℤ, (((factor c : Subring.center B)) : B) =
      Φ (Polynomial.C (s : A) * (Polynomial.X - Polynomial.C (κ pt)) +
        Polynomial.C ((c : A) * κ (zu : R))))
    (q : Polynomial A) (K : Finset ℕ+) (r : ℕ+ → A) (hr : ∀ k ∉ K, r k = 0)
    (n : ℤ) (mode : A)
    (hpos : ∀ M : ℕ, n = M → mode =
      κ (((zu⁻¹ : Rˣ) : R) ^ M * algebraMap ℂ R (M.factorial : ℂ)⁻¹) *
        (q.eval (κ pt) +
          ∑ k ∈ K, κ (((zu⁻¹ : Rˣ) : R) * algebraMap ℂ R ((M : ℂ) + k.val)⁻¹) * r k))
    (hneg : ∀ m : ℕ+, n = -(m.val : ℤ) → mode =
      κ (((m.val - 1).factorial : R) * (-(zu : R)) ^ (m.val - 1)) * r m) :
    ∃ (σ : Polynomial R) (Q : Polynomial A), IsUnit (Φ (σ.map κ)) ∧ IsUnit (σ.eval pt) ∧
      Φ (σ.map κ) * ((iritaniChernMultiplier (R := Subring.center B) factor n).1.1 *
        (Φ q + ∑ k ∈ K, Φ (Polynomial.C (r k)) *
          ((((factor (n + k.val))⁻¹ : (Subring.center B)ˣ) : Subring.center B) : B))) = Φ Q ∧
      Q.eval (κ pt) = κ (σ.eval pt) * mode := by
  classical
  let N : ℤ → Polynomial R := fun c =>
    Polynomial.C (s : R) * (Polynomial.X - Polynomial.C pt) + Polynomial.C ((c : R) * (zu : R))
  let ψ : Polynomial R →+* Polynomial A := Polynomial.mapRingHom κ
  let ι : Subring.center B → B := Subtype.val
  have hψ : ∀ σ : Polynomial R, σ.map κ = ψ σ := fun _ => rfl
  simp only [hψ]
  have hψC : ∀ x : R, ψ (Polynomial.C x) = Polynomial.C (κ x) := fun x => by
    exact Polynomial.map_C κ
  have hψX : ψ Polynomial.X = Polynomial.X := Polynomial.map_X κ
  have hΦN : ∀ c : ℤ, Φ (ψ (N c)) = ι (factor c) := by
    intro c
    refine Eq.trans (congrArg Φ ?_) (hfac c).symm
    simp only [N, map_add, map_mul, map_sub, hψC, hψX, map_intCast]
  let Ev : Polynomial A →+* A :=
    Polynomial.eval₂RingHom' (RingHom.id A) (κ pt) (fun x => hκ pt x)
  have hEv : ∀ Q : Polynomial A, Q.eval (κ pt) = Ev Q := fun _ => rfl
  have hEvC : ∀ x : A, Ev (Polynomial.C x) = x := fun x => Polynomial.eval₂_C _ _
  have hEvψ : ∀ σ : Polynomial R, Ev (ψ σ) = κ (σ.eval pt) := by
    intro σ
    rw [← hEv]
    exact Polynomial.eval_map_apply κ pt
  have heN : ∀ c : ℤ, (N c).eval pt = (c : R) * zu := by
    intro c
    simp only [N, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_C, Polynomial.eval_X, sub_self, mul_zero, zero_add]
  have hcomm : ∀ (w : Subring.center B) (x : B), x * ι w = ι w * x := fun w x =>
    Subring.mem_center_iff.mp w.property x
  have hιunit : ∀ w : (Subring.center B)ˣ, IsUnit (ι w) := fun w =>
    (Units.isUnit w).map (Subring.center B).subtype
  have hΦprod : ∀ {J : Type} (t : Finset J) (g : J → ℤ),
      Φ (ψ (∏ i ∈ t, N (g i))) = ι ((∏ i ∈ t, factor (g i) : (Subring.center B)ˣ)) := by
    intro J t g
    induction t using Finset.induction_on with
    | empty => simp [ι]
    | insert x t hx ih =>
      rw [Finset.prod_insert hx, Finset.prod_insert hx, map_mul, map_mul, ih, hΦN]
      rfl
  have hunitR : ∀ c : ℤ, c ≠ 0 → IsUnit ((c : R) * (zu : R)) := by
    intro c hc
    have h : IsUnit ((c : ℂ)) := isUnit_iff_ne_zero.mpr (by exact_mod_cast hc)
    have h' := h.map (algebraMap ℂ R)
    rw [map_intCast] at h'
    exact h'.mul zu.isUnit
  have heunit : ∀ {J : Type} (t : Finset J) (g : J → ℤ), (∀ i ∈ t, g i ≠ 0) →
      IsUnit ((∏ i ∈ t, N (g i)).eval pt) := by
    intro J t g hg
    rw [Polynomial.eval_prod]
    refine IsUnit.prod_iff.mpr fun i hi => ?_
    rw [heN]
    exact hunitR _ (hg i hi)
  by_cases hn : 0 ≤ n
  · obtain ⟨M, rfl⟩ := Int.eq_ofNat_of_zero_le hn
    have hnk : ∀ k : ℕ+, (M : ℤ) + k.val ≠ 0 := by
      intro k
      have := k.pos
      omega
    let V : (Subring.center B)ˣ := ∏ c ∈ Finset.Ioc (0 : ℤ) M, factor c
    let P : (Subring.center B)ˣ := ∏ k ∈ K, factor ((M : ℤ) + k.val)
    have hmult : iritaniChernMultiplier (R := Subring.center B) factor (M : ℤ) = V⁻¹ := by
      rw [← iritaniChernMultiplierFromCutoff (R := Subring.center B) factor (M : ℤ) 0 (by omega)]
      have h : Finset.Icc (-0 : ℤ) M = insert 0 (Finset.Ioc (0 : ℤ) M) := by
        ext c
        simp only [neg_zero, Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc]
        omega
      rw [h, Finset.prod_insert (by simp), neg_zero, Finset.Icc_self, Finset.prod_singleton,
        div_mul_cancel_left]
    let σ0 : Polynomial R := ∏ c ∈ Finset.Ioc (0 : ℤ) M, N c
    let σK : Polynomial R := ∏ k ∈ K, N ((M : ℤ) + k.val)
    let σe : ℕ+ → Polynomial R := fun k => ∏ l ∈ K.erase k, N ((M : ℤ) + l.val)
    refine ⟨σ0 * σK, ψ σK * q + ∑ k ∈ K, Polynomial.C (r k) * ψ (σe k), ?_, ?_, ?_, ?_⟩
    · rw [map_mul, map_mul, hΦprod, hΦprod (J := ℕ+)]
      exact (hιunit _).mul (hιunit _)
    · rw [Polynomial.eval_mul]
      refine (heunit _ (fun c => c) fun c hc => ?_).mul (heunit _ _ fun k _ => hnk k)
      have := (Finset.mem_Ioc.mp hc).1
      omega
    · have h1 : Φ (ψ (σ0 * σK)) = ι (P : Subring.center B) * ι (V : Subring.center B) := by
        rw [map_mul, map_mul, hΦprod, hΦprod (J := ℕ+), hcomm]
      have h2 : ι (V : Subring.center B) *
          ι (((V⁻¹ : (Subring.center B)ˣ)) : Subring.center B) = 1 := by
        change ι (((V : Subring.center B)) * ((V⁻¹ : (Subring.center B)ˣ) : Subring.center B)) = 1
        rw [Units.mul_inv]
        rfl
      rw [hmult, h1]
      change (ι (P : Subring.center B) * ι (V : Subring.center B)) *
        (ι ((V⁻¹ : (Subring.center B)ˣ) : Subring.center B) * _) = _
      rw [mul_assoc, ← mul_assoc (ι (V : Subring.center B)), h2, one_mul, map_add, map_mul, map_sum,
        hΦprod (J := ℕ+)]
      refine (clearDenominators K (fun k => factor ((M : ℤ) + k.val)) (Φ q)
        (fun k => Φ (Polynomial.C (r k)))).trans
          (congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun k _ => ?_))
      rw [map_mul, hΦprod (J := ℕ+)]
    · let PK : R := ∏ k ∈ K, ((((M : ℤ) + k.val : ℤ) : R) * zu)
      let Pe : ℕ+ → R := fun k => ∏ l ∈ K.erase k, ((((M : ℤ) + l.val : ℤ) : R) * zu)
      let u : R := ((zu⁻¹ : Rˣ) : R) ^ M * algebraMap ℂ R (M.factorial : ℂ)⁻¹
      let u' : ℕ+ → R := fun k => ((zu⁻¹ : Rˣ) : R) * algebraMap ℂ R ((M : ℂ) + k.val)⁻¹
      have hσ0 : σ0.eval pt = (M.factorial : R) * (zu : R) ^ M := by
        rw [← positiveWeights (zu : R) M, Polynomial.eval_prod]
        exact Finset.prod_congr rfl fun c _ => heN c
      have hσK : σK.eval pt = PK := by
        rw [Polynomial.eval_prod]
        exact Finset.prod_congr rfl fun k _ => heN _
      have hσe : ∀ k, (σe k).eval pt = Pe k := by
        intro k
        rw [Polynomial.eval_prod]
        exact Finset.prod_congr rfl fun l _ => heN _
      have hu : σ0.eval pt * u = 1 := by
        have h1 : (M.factorial : R) * algebraMap ℂ R (M.factorial : ℂ)⁻¹ = 1 := by
          rw [← map_natCast (algebraMap ℂ R), ← map_mul,
            mul_inv_cancel₀ (by exact_mod_cast M.factorial_ne_zero), map_one]
        have h2 : (zu : R) ^ M * ((zu⁻¹ : Rˣ) : R) ^ M = 1 := by
          rw [← mul_pow, Units.mul_inv, one_pow]
        rw [hσ0]
        calc _ = ((M.factorial : R) * algebraMap ℂ R (M.factorial : ℂ)⁻¹) *
              ((zu : R) ^ M * ((zu⁻¹ : Rˣ) : R) ^ M) := by simp only [u]; ring
          _ = 1 := by rw [h1, h2, one_mul]
      have hu' : ∀ k ∈ K, PK * u' k = Pe k := by
        intro k hk
        have h0 : ((M : ℂ) + k.val) ≠ 0 := by
          have := hnk k
          exact_mod_cast this
        have h1 : ((((M : ℤ) + k.val : ℤ) : R)) * algebraMap ℂ R ((M : ℂ) + k.val)⁻¹ = 1 := by
          have h : ((((M : ℤ) + k.val : ℤ) : R)) = algebraMap ℂ R ((M : ℂ) + k.val) := by
            rw [map_add, map_natCast, map_natCast, Int.cast_add, Int.cast_natCast,
              Int.cast_natCast]
          rw [h, ← map_mul, mul_inv_cancel₀ h0, map_one]
        have h2 : PK = Pe k * ((((M : ℤ) + k.val : ℤ) : R) * zu) :=
          (Finset.prod_erase_mul K (fun l : ℕ+ => (((M : ℤ) + l.val : ℤ) : R) * zu) hk).symm
        rw [h2]
        calc _ = Pe k * ((((M : ℤ) + k.val : ℤ) : R) * algebraMap ℂ R ((M : ℂ) + k.val)⁻¹) *
              ((zu : R) * ((zu⁻¹ : Rˣ) : R)) := by simp only [u']; ring
          _ = Pe k := by rw [h1, Units.mul_inv, mul_one, mul_one]
      have hE : Ev (ψ σK * q + ∑ k ∈ K, Polynomial.C (r k) * ψ (σe k)) =
          κ PK * Ev q + ∑ k ∈ K, r k * κ (Pe k) := by
        rw [map_add, map_mul, hEvψ, hσK, map_sum]
        refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun k _ => ?_)
        rw [map_mul, hEvC, hEvψ, hσe]
      have h1 : κ (σ0.eval pt) * κ u = 1 := by rw [← map_mul, hu, map_one]
      rw [hEv, hE, hpos M rfl, hEv, Polynomial.eval_mul, hσK, mul_comm (σ0.eval pt), map_mul,
        mul_assoc, ← mul_assoc (κ (σ0.eval pt)), h1, one_mul, mul_add, Finset.mul_sum]
      refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun k hk => ?_)
      have h2 : κ PK * κ (u' k) = κ (Pe k) := by rw [← map_mul, hu' k hk]
      rw [← mul_assoc, h2]
      exact (hκ (Pe k) (r k)).eq
  · obtain ⟨m, hm⟩ : ∃ m : ℕ+, (m.val : ℤ) = -n :=
      ⟨⟨(-n).toNat, by omega⟩, by
        change (((-n).toNat : ℕ) : ℤ) = -n
        omega⟩
    have hnm : n = -(m.val : ℤ) := by omega
    let T : Finset ℕ+ := (insert m K).erase m
    have hnk : ∀ k ∈ T, n + (k.val : ℤ) ≠ 0 := by
      intro k hk h
      apply (Finset.mem_erase.mp hk).1
      apply PNat.coe_injective
      omega
    let I : Finset ℤ := (Finset.Ioc n 0).erase 0
    let M' : (Subring.center B)ˣ := ∏ c ∈ I, factor c
    let U : (Subring.center B)ˣ := ∏ k ∈ T, factor (n + k.val)
    have h0I : (0 : ℤ) ∈ Finset.Ioc n 0 := Finset.mem_Ioc.mpr ⟨by omega, le_refl _⟩
    have hmult : iritaniChernMultiplier (R := Subring.center B) factor n = factor 0 * M' := by
      rw [← iritaniChernMultiplierFromCutoff (R := Subring.center B) factor n (-n) (by omega)]
      have h : Finset.Icc (-(-n)) 0 = insert n (Finset.Ioc n 0) := by
        ext c
        simp only [neg_neg, Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc]
        omega
      rw [h, Finset.prod_insert (by simp), neg_neg, Finset.Icc_self, Finset.prod_singleton,
        mul_div_cancel_left, Finset.mul_prod_erase _ _ h0I]
    let σ : Polynomial R := ∏ k ∈ T, N (n + k.val)
    let σe : ℕ+ → Polynomial R := fun k => ∏ l ∈ T.erase k, N (n + l.val)
    let σI : Polynomial R := ∏ c ∈ I, N c
    let G : Polynomial A := ψ σ * q + ∑ k ∈ T, Polynomial.C (r k) * ψ (σe k)
    refine ⟨σ, ψ σI * (ψ (N 0) * G + ψ σ * Polynomial.C (r m)), ?_, heunit _ _ hnk, ?_, ?_⟩
    · rw [hΦprod (J := ℕ+)]
      exact hιunit _
    · have hsum : ∑ k ∈ K, Φ (Polynomial.C (r k)) *
            ι (((factor (n + k.val))⁻¹ : (Subring.center B)ˣ)) =
          Φ (Polynomial.C (r m)) * ι (((factor 0)⁻¹ : (Subring.center B)ˣ)) +
            ∑ k ∈ T, Φ (Polynomial.C (r k)) *
              ι (((factor (n + k.val))⁻¹ : (Subring.center B)ˣ)) := by
        have h1 : ∑ k ∈ K, Φ (Polynomial.C (r k)) *
              ι (((factor (n + k.val))⁻¹ : (Subring.center B)ˣ)) =
            ∑ k ∈ insert m K, Φ (Polynomial.C (r k)) *
              ι (((factor (n + k.val))⁻¹ : (Subring.center B)ˣ)) := by
          refine Finset.sum_subset (Finset.subset_insert _ _) fun k _ hk => ?_
          rw [hr k hk, map_zero, map_zero, zero_mul]
        have h2 : n + (m.val : ℤ) = 0 := by omega
        rw [h1, ← Finset.add_sum_erase _ _ (Finset.mem_insert_self m K), h2]
      have hGΦ : Φ G = ι (U : Subring.center B) * (Φ q +
          ∑ k ∈ T, Φ (Polynomial.C (r k)) *
            ι (((factor (n + k.val))⁻¹ : (Subring.center B)ˣ))) := by
        refine Eq.trans ?_ (clearDenominators T (fun k => factor (n + k.val)) (Φ q)
          (fun k => Φ (Polynomial.C (r k)))).symm
        simp only [G]
        rw [map_add, map_mul, map_sum, hΦprod (J := ℕ+)]
        refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun k _ => ?_)
        rw [map_mul, hΦprod (J := ℕ+)]
      have hQ : Φ (ψ σI * (ψ (N 0) * G + ψ σ * Polynomial.C (r m))) =
          ι (M' : Subring.center B) * (ι (factor 0 : Subring.center B) * Φ G +
            ι (U : Subring.center B) * Φ (Polynomial.C (r m))) := by
        rw [map_mul, map_add, map_mul, map_mul, hΦprod, hΦN, hΦprod (J := ℕ+)]
      have h0 : ι (factor 0 : Subring.center B) *
          ι ((((factor 0)⁻¹ : (Subring.center B)ˣ)) : Subring.center B) = 1 := by
        change ι ((factor 0 : Subring.center B) *
          (((factor 0)⁻¹ : (Subring.center B)ˣ) : Subring.center B)) = 1
        rw [Units.mul_inv]
        rfl
      change Φ (ψ σ) * ((iritaniChernMultiplier (R := Subring.center B) factor n).1.1 *
        (Φ q + ∑ k ∈ K, Φ (Polynomial.C (r k)) *
          ι (((factor (n + k.val))⁻¹ : (Subring.center B)ˣ)))) = _
      rw [hsum, hΦprod (J := ℕ+), hmult, hQ, hGΦ]
      set g : B := Φ q + ∑ k ∈ T, Φ (Polynomial.C (r k)) *
        ι (((factor (n + k.val))⁻¹ : (Subring.center B)ˣ)) with hg
      rw [add_left_comm (Φ q), ← hg]
      change ι (U : Subring.center B) *
          ((ι (factor 0 : Subring.center B) * ι (M' : Subring.center B)) *
            (Φ (Polynomial.C (r m)) *
              ι ((((factor 0)⁻¹ : (Subring.center B)ˣ)) : Subring.center B) + g)) =
        ι (M' : Subring.center B) * (ι (factor 0 : Subring.center B) *
          (ι (U : Subring.center B) * g) +
            ι (U : Subring.center B) * Φ (Polynomial.C (r m)))
      have key : ∀ (u0 v0 m' uu x y : B), (∀ t, t * u0 = u0 * t) → (∀ t, t * m' = m' * t) →
          (∀ t, t * uu = uu * t) → u0 * v0 = 1 →
          uu * ((u0 * m') * (x * v0 + y)) = m' * (u0 * (uu * y) + uu * x) := by
        intro u0 v0 m' uu x y hu0 hm' huu h
        have h1 : u0 * (x * v0) = x := by
          rw [← mul_assoc, ← hu0 x, mul_assoc, h, mul_one]
        have h2 : uu * (u0 * m' * (x * v0 + y)) = m' * (uu * (u0 * (x * v0 + y))) := by
          rw [hm' u0, mul_assoc m', ← mul_assoc uu, ← huu m', mul_assoc m']
        rw [h2]
        refine congrArg (m' * ·) ?_
        rw [mul_add u0, h1, mul_add uu, ← mul_assoc uu u0, hu0 uu, mul_assoc u0, add_comm]
      exact key _ _ _ _ _ _ (fun t => hcomm _ t) (fun t => hcomm _ t) (fun t => hcomm _ t) h0
    · have hσI : σI.eval pt = ((m.val - 1).factorial : R) * (-(zu : R)) ^ (m.val - 1) := by
        have hI : I = Finset.Ioo (-(((m.val - 1 : ℕ) : ℤ) + 1)) 0 := by
          ext c
          have := m.pos
          simp only [I, Finset.mem_erase, Finset.mem_Ioc, Finset.mem_Ioo]
          omega
        rw [← negativeWeights (zu : R) (m.val - 1), ← hI, Polynomial.eval_prod]
        exact Finset.prod_congr rfl fun c _ => heN c
      have hN0 : (N 0).eval pt = 0 := by rw [heN, Int.cast_zero, zero_mul]
      rw [hneg m hnm, ← hσI, hEv, map_mul Ev, map_add, map_mul Ev (ψ (N 0)), map_mul Ev (ψ σ),
        hEvψ, hEvψ, hEvψ, hEvC, hN0, map_zero, zero_mul, zero_add, ← mul_assoc, ← mul_assoc,
        (hκ (σ.eval pt) (κ (σI.eval pt))).eq]

/-- The translated partial fraction expression, times its Chern multiplier, has
exactly the given mode as its regular value at the central point. -/
private theorem shiftedMatching {A B : Type*} [Ring A] [Algebra ℂ A] [Ring B]
    (κ : Subalgebra.center ℂ A →+* A)
    (hκ : ∀ (r : Subalgebra.center ℂ A) (x : A), Commute x (κ r))
    (ev : A →+* B) (lam : B) (hlam : ∀ x, Commute (ev x) lam)
    (hinj : ∀ Q : Polynomial A, Q.eval₂ ev lam = 0 → Q = 0)
    (factor : ℤ → (Subring.center B)ˣ) (zu : (Subalgebra.center ℂ A)ˣ)
    (pt : Subalgebra.center ℂ A) (s : ℤ) (hs : s * s = 1)
    (hfac : ∀ c : ℤ, (((factor c : Subring.center B)) : B) =
      (s : B) * (lam - ev (κ pt)) + ev ((c : A) * κ (zu : Subalgebra.center ℂ A)))
    (τ : B →+* B) (n : ℤ) (hτev : ∀ x, τ (ev x) = ev x)
    (hτlam : τ lam = lam + ev (((s * n : ℤ) : A) * κ (zu : Subalgebra.center ℂ A)))
    (q : Polynomial A) (a : ℕ+ →₀ A) (f : B)
    (hf : f = q.eval₂ ev lam + ∑ k ∈ a.support, ev ((s : A) * a k) *
      ((((factor k.val)⁻¹ : (Subring.center B)ˣ) : Subring.center B) : B))
    (mode : A)
    (hpos : ∀ M : ℕ, n = M → mode =
      κ (((zu⁻¹ : (Subalgebra.center ℂ A)ˣ) : Subalgebra.center ℂ A) ^ M * algebraMap ℂ (Subalgebra.center ℂ A) (M.factorial : ℂ)⁻¹) *
        (q.eval (κ pt + ((s * n : ℤ) : A) * κ (zu : Subalgebra.center ℂ A)) +
          ∑ k ∈ a.support,
            κ (((zu⁻¹ : (Subalgebra.center ℂ A)ˣ) : Subalgebra.center ℂ A) * algebraMap ℂ (Subalgebra.center ℂ A) ((M : ℂ) + k.val)⁻¹) * ((s : A) * a k)))
    (hneg : ∀ m : ℕ+, n = -(m.val : ℤ) → mode =
      κ (((m.val - 1).factorial : Subalgebra.center ℂ A) * (-(zu : Subalgebra.center ℂ A)) ^ (m.val - 1)) * ((s : A) * a m))
    (value : A) :
    (∃ (σ : Polynomial (Subalgebra.center ℂ A)) (Q : Polynomial A), IsUnit ((σ.map κ).eval₂ ev lam) ∧
      IsUnit ((σ.map κ).eval (κ pt)) ∧
      (σ.map κ).eval₂ ev lam *
        ((iritaniChernMultiplier (R := Subring.center B) factor n).1.1 * τ f) = Q.eval₂ ev lam ∧
      (σ.map κ).eval (κ pt) * value = Q.eval (κ pt)) ↔ value = mode := by
  let Φ : Polynomial A →+* B := Polynomial.eval₂RingHom' ev lam hlam
  have hΦ : ∀ Q : Polynomial A, Q.eval₂ ev lam = Φ Q := fun _ => rfl
  have hΦC : ∀ x : A, Φ (Polynomial.C x) = ev x := fun x => Polynomial.eval₂_C _ _
  have hΦX : Φ Polynomial.X = lam := Polynomial.eval₂_X _ _
  have hΦinj : Function.Injective Φ := fun x y h =>
    sub_eq_zero.mp (hinj (x - y) ((Φ.map_sub x y).trans (sub_eq_zero.mpr h)))
  let d : A := κ pt
  let z : A := κ (zu : Subalgebra.center ℂ A)
  let P : ℤ → Polynomial A := fun c => Polynomial.C (s : A) * (Polynomial.X - Polynomial.C d) +
    Polynomial.C ((c : A) * z)
  have hΦP : ∀ c : ℤ, Φ (P c) = (((factor c : Subring.center B)) : B) := by
    intro c
    rw [hfac]
    simp only [P, map_add, map_mul, map_sub, hΦC, hΦX, map_intCast, d, z]
  -- translation
  let w : A := ((s * n : ℤ) : A) * z
  have hw : ∀ x : A, Commute x w := fun x =>
    (Int.cast_commute (s * n) x).symm.mul_right (hκ zu x)
  have hSc : ∀ x : A, Commute (Polynomial.C x) (Polynomial.X + Polynomial.C w) := fun x =>
    (Polynomial.commute_X (Polynomial.C x)).symm.add_right ((hw x).map Polynomial.C)
  let S : Polynomial A →+* Polynomial A :=
    Polynomial.eval₂RingHom' Polynomial.C (Polynomial.X + Polynomial.C w) hSc
  have hSC : ∀ x : A, S (Polynomial.C x) = Polynomial.C x := fun x => Polynomial.eval₂_C _ _
  have hSX : S Polynomial.X = Polynomial.X + Polynomial.C w := Polynomial.eval₂_X _ _
  have hτΦ : ∀ Q : Polynomial A, τ (Φ Q) = Φ (S Q) := by
    have h : τ.comp Φ = Φ.comp S := by
      refine Polynomial.ringHom_ext' (RingHom.ext fun x => ?_) ?_
      · change τ (Φ (Polynomial.C x)) = Φ (S (Polynomial.C x))
        rw [hSC, hΦC, hτev]
      · change τ (Φ Polynomial.X) = Φ (S Polynomial.X)
        rw [hSX, map_add, hΦX, hΦC, hτlam]
    exact fun Q => RingHom.congr_fun h Q
  have hEvS : (S q).eval d = q.eval (d + w) := by
    have hc : ∀ x : A, Commute x (d + w) := fun x => (hκ pt x).add_right (hw x)
    let Ev : Polynomial A →+* A := Polynomial.eval₂RingHom' (RingHom.id A) d (fun x => hκ pt x)
    have h : Ev.comp S = Polynomial.eval₂RingHom' (RingHom.id A) (d + w) hc := by
      refine Polynomial.ringHom_ext' (RingHom.ext fun x => ?_) ?_
      · change Ev (S (Polynomial.C x)) = (Polynomial.C x).eval₂ (RingHom.id A) (d + w)
        rw [hSC, Polynomial.eval₂_C]
        exact Polynomial.eval₂_C _ _
      · change Ev (S Polynomial.X) = Polynomial.X.eval₂ (RingHom.id A) (d + w)
        have h1 : Ev Polynomial.X = d := Polynomial.eval₂_X _ _
        have h2 : Ev (Polynomial.C w) = w := Polynomial.eval₂_C _ _
        rw [hSX, map_add, h1, h2, Polynomial.eval₂_X]
    exact RingHom.congr_fun h q
  have hsw : (s : A) * w = (n : A) * z := by
    change (s : A) * (((s * n : ℤ) : A) * z) = _
    rw [← mul_assoc, ← Int.cast_mul, ← mul_assoc, hs, one_mul]
  have hshuffle : ∀ (u v e g h : Polynomial A),
      u * (v + e - g) + h = u * (v - g) + (u * e + h) := by
    intro u v e g h
    rw [mul_sub, mul_add, mul_sub]
    abel
  have hτP : ∀ c : ℤ, S (P c) = P (c + n) := by
    intro c
    simp only [P]
    rw [map_add, map_mul, map_sub, hSC, hSC, hSC, hSX]
    refine (hshuffle _ _ _ _ _).trans (congrArg₂ (· + ·) rfl ?_)
    rw [← map_mul Polynomial.C (s : A) w, hsw, ← map_add, Int.cast_add, add_mul, add_comm]
  have hτinv : ∀ c : ℤ,
      τ ((((factor c)⁻¹ : (Subring.center B)ˣ) : Subring.center B) : B) =
        ((((factor (n + c))⁻¹ : (Subring.center B)ˣ) : Subring.center B) : B) := by
    intro c
    let U : (Subring.center B)ˣ →* Bˣ := Units.map (Subring.center B).subtype.toMonoidHom
    have h : Units.map τ.toMonoidHom (U (factor c)) = U (factor (n + c)) := by
      apply Units.ext
      change τ ((factor c : Subring.center B) : B) = ((factor (n + c) : Subring.center B) : B)
      rw [← hΦP, ← hΦP, hτΦ, hτP, add_comm]
    exact congrArg (fun v : Bˣ => ((v⁻¹ : Bˣ) : B)) h
  -- the translated partial fraction expression
  let r : ℕ+ → A := fun k => (s : A) * a k
  have hf' : f = Φ q + ∑ k ∈ a.support, Φ (Polynomial.C (r k)) *
      ((((factor k.val)⁻¹ : (Subring.center B)ˣ) : Subring.center B) : B) := by
    refine hf.trans (congrArg₂ (· + ·) (hΦ q) (Finset.sum_congr rfl fun k _ => ?_))
    rw [hΦC]
  have hτf : τ f = Φ (S q) + ∑ k ∈ a.support, Φ (Polynomial.C (r k)) *
      ((((factor (n + k.val))⁻¹ : (Subring.center B)ˣ) : Subring.center B) : B) := by
    rw [hf', map_add, hτΦ, map_sum]
    refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun k _ => ?_)
    rw [map_mul, hΦC, hτev, hτinv]
  have hsupp : ∀ k ∉ a.support, r k = 0 := by
    intro k hk
    have : a k = 0 := Finsupp.notMem_support_iff.mp hk
    simp only [r, this, mul_zero]
  obtain ⟨σ, Q, hu, hEu, hQ, hval⟩ := shiftedValue κ hκ Φ factor zu pt s
    (fun c => (hΦP c).symm) (S q) a.support r hsupp n mode
    (fun M hM => by
      rw [hEvS]
      exact hpos M hM)
    hneg
  rw [← hτf] at hQ
  simp only [hΦ]
  have hEv : ∀ σ : Polynomial (Subalgebra.center ℂ A), (σ.map κ).eval d = κ (σ.eval pt) := fun σ =>
    Polynomial.eval_map_apply κ pt
  have hunit : IsUnit ((σ.map κ).eval d) := by
    rw [hEv]
    exact hEu.map κ
  constructor
  · rintro ⟨σ', Q', _, hEu', hQ', hval'⟩
    have hcc : σ.map κ * σ'.map κ = σ'.map κ * σ.map κ := by
      rw [← Polynomial.map_mul, ← Polynomial.map_mul, mul_comm]
    have hPQ : σ.map κ * Q' = σ'.map κ * Q := by
      apply hΦinj
      calc Φ (σ.map κ * Q') = Φ (σ.map κ * σ'.map κ) *
            ((iritaniChernMultiplier (R := Subring.center B) factor n).1.1 * τ f) := by
            rw [map_mul, map_mul, ← hQ']
            exact (mul_assoc _ _ _).symm
        _ = Φ (σ'.map κ * σ.map κ) *
            ((iritaniChernMultiplier (R := Subring.center B) factor n).1.1 * τ f) := by rw [hcc]
        _ = Φ (σ'.map κ * Q) := by
            rw [map_mul, map_mul, ← hQ]
            exact mul_assoc _ _ _
    let Ev : Polynomial A →+* A := Polynomial.eval₂RingHom' (RingHom.id A) d (fun x => hκ pt x)
    have h : (σ.map κ).eval d * Q'.eval d = (σ'.map κ).eval d * Q.eval d := by
      have h := congrArg Ev hPQ
      rwa [map_mul, map_mul] at h
    have hc : Commute ((σ.map κ).eval d) ((σ'.map κ).eval d) := by
      rw [hEv, hEv]
      exact (Commute.all (σ.eval pt) (σ'.eval pt)).map κ
    refine (hunit.mul hEu').mul_left_cancel ?_
    calc (σ.map κ).eval d * (σ'.map κ).eval d * value
        = (σ.map κ).eval d * Q'.eval d := by rw [mul_assoc, hval']
      _ = (σ'.map κ).eval d * Q.eval d := h
      _ = (σ'.map κ).eval d * (σ.map κ).eval d * mode := by
          rw [mul_assoc, hEv σ, ← hval]
      _ = _ := by rw [hc.eq]
  · rintro rfl
    refine ⟨σ, Q, hu, hunit, hQ, ?_⟩
    change (σ.map κ).eval d * _ = Q.eval d
    rw [hEv]
    exact hval.symm

/-- On a fixed component, partial fractions with signed central normal factors
give the whole geometric matching. -/
theorem fixedDivisorShiftedKirwanMatching_of_partialFractions (F : Type) [TopologicalSpace F] :
    letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
    letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
    let A := LaurentPolynomial (OrdinaryCohomologyRing F ℂ)
    let B := LocalizedBorelLoopCohomology F ℂ
    ∀ (exceptional : Option {d : Subalgebra.center ℂ A // IsNilpotent d}) (normal : ℤ → B)
      (factor : ℤ → (Subring.center B)ˣ), (∀ c, (factor c).val.val = normal c) →
      (∀ c : ℤ, normal c = exceptional.elim (-(localizedLambda F) + (c : ℂ) • localizedZ F)
        (fun d => localizedLambda F - fixedDivisorBorelLaurentEvaluation F d.val.val +
          (c : ℂ) • localizedZ F)) →
      ∀ f : B, FixedDivisorBorelPartialFractions F
        (fun k => if (exceptional.map Subtype.val).isNone then -normal k.val else normal k.val) f →
      FixedDivisorShiftedKirwanMatching F exceptional normal f := by
  let : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
  let : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
  intro A B exceptional normal factor hfac hnormal f hf
  rw [fixedDivisorShiftedKirwanMatching_iff]
  refine ⟨hf, factor, hfac, fun p a _ hpres =>
    ⟨fixedDivisorNormalizedExpansionAgreement_of_module F exceptional p a, fun n value => ?_⟩⟩
  -- the normal coordinate data
  let R : Type := ↥(Subalgebra.center ℂ A)
  let D : Option R := exceptional.map Subtype.val
  let pt : R := D.getD 0
  let d : A := pt.val
  let ev := fixedDivisorBorelLaurentEvaluation F
  let lam : B := localizedLambda F
  let s : ℤ := if D.isNone then -1 else 1
  let κ : R →+* A := (Subalgebra.center ℂ A).val.toRingHom
  have hs : s * s = 1 := by
    cases h : D.isNone <;> simp [s, h]
  have hzev : ev (LaurentPolynomial.T 1) = localizedZ F := by
    have h := (fixedDivisorBorelLaurentEvaluation_spec F).2.2 1
    rw [pow_one, Nat.cast_one] at h
    rw [localizedZ_def]
    exact h
  have hzsmul : ∀ m : ℤ, (m : ℂ) • localizedZ F = ev ((m : A) * LaurentPolynomial.T 1) := by
    intro m
    rw [map_mul, map_intCast, hzev]
    exact (Algebra.smul_def _ _).trans (congrArg (· * localizedZ F) (map_intCast (algebraMap ℂ B) m))
  have hnorm : ∀ c : ℤ, normal c = (s : B) * (lam - ev d) + ev ((c : A) * LaurentPolynomial.T 1) := by
    intro c
    rw [hnormal c, ← hzsmul]
    cases exceptional with
    | none =>
      have hd : d = 0 := rfl
      have hs1 : s = -1 := rfl
      rw [hd, hs1, map_zero, sub_zero, Int.cast_neg, Int.cast_one]
      exact congrArg₂ (· + ·) (neg_one_mul lam).symm rfl
    | some e =>
      have hd : d = e.val.val := rfl
      have hs1 : s = 1 := rfl
      rw [hd, hs1, Int.cast_one]
      exact congrArg₂ (· + ·) (one_mul _).symm rfl
  have hlamc : ∀ x : A, Commute (ev x) lam := by
    intro x
    change ev x * localizedLambda F = localizedLambda F * ev x
    rw [localizedLambda_def]
    exact (Algebra.commutes _ _).symm
  -- the loop variable as a central unit
  have hT : ∀ i : ℤ, (LaurentPolynomial.T i : A) ∈ Subalgebra.center ℂ A := fun i =>
    Subalgebra.mem_center_iff.mpr fun b => (LaurentPolynomial.commute_T i b).eq.symm
  let zu : Rˣ := ⟨⟨LaurentPolynomial.T 1, hT 1⟩, ⟨LaurentPolynomial.T (-1), hT (-1)⟩,
    Subtype.ext (by
      change (LaurentPolynomial.T 1 : A) * LaurentPolynomial.T (-1) = 1
      rw [← LaurentPolynomial.T_add]; norm_num),
    Subtype.ext (by
      change (LaurentPolynomial.T (-1) : A) * LaurentPolynomial.T 1 = 1
      rw [← LaurentPolynomial.T_add]; norm_num)⟩
  -- translation in the equivariant variable
  have htr := localizedBorelTranslate_fixedDivisorBorelLaurentEvaluation F (-(s * n))
  have hsubneg : ∀ {A' B' : Type} [Ring A'] [Ring B'] (φ : A' →+* B') (l : B') (t : A') (k : ℤ),
      l - φ (((-k : ℤ) : A') * t) = l + φ ((k : A') * t) := by
    intro A' B' _ _ φ l t k
    rw [Int.cast_neg, neg_mul, map_neg, sub_neg_eq_add]
  have hτlam : localizedBorelTranslate F (fun _ _ => rfl) (-(s * n)) lam =
      lam + ev (((s * n : ℤ) : A) * LaurentPolynomial.T 1) := by
    refine htr.2.trans ?_
    refine (congrArg (lam - ·) (hzsmul (-(s * n)))).trans ?_
    exact hsubneg ev lam (LaurentPolynomial.T 1) (s * n)
  have hinv : ∀ k : ℕ+,
      Ring.inverse (if D.isNone then -normal k.val else normal k.val) =
        (s : B) * ((((factor k.val)⁻¹ : (Subring.center B)ˣ) : Subring.center B) : B) := by
    intro k
    let U : Bˣ := Units.map (Subring.center B).subtype.toMonoidHom (factor k.val)
    have hU : normal k.val = (U : B) := (hfac _).symm
    have hUinv : ((((factor k.val)⁻¹ : (Subring.center B)ˣ) : Subring.center B) : B) =
        ((U⁻¹ : Bˣ) : B) := rfl
    rw [hUinv, hU]
    cases h : D.isNone with
    | false =>
      have hs1 : s = 1 := by simp [s, h]
      rw [hs1, Int.cast_one]
      exact (Ring.inverse_unit U).trans (one_mul _).symm
    | true =>
      have hs1 : s = -1 := by simp [s, h]
      rw [hs1, Int.cast_neg, Int.cast_one]
      exact (Ring.inverse_unit (-U)).trans (neg_one_mul _).symm
  have hf' : f = p.eval₂ ev lam + ∑ k ∈ a.support, ev ((s : A) * a k) *
      ((((factor k.val)⁻¹ : (Subring.center B)ˣ) : Subring.center B) : B) := by
    refine hpres.trans (congrArg₂ (· + ·) (Polynomial.eval₂_eq_sum).symm ?_)
    refine Finset.sum_congr rfl fun k _ => ?_
    change ev (a k) * Ring.inverse (if D.isNone then -normal k.val else normal k.val) = _
    rw [hinv, ← mul_assoc]
    refine congrArg (· * _) ?_
    rw [map_mul, map_intCast]
    exact ((Int.cast_commute s (ev (a k))).eq).symm
  have hj : (if D.isNone then -n else n) = s * n := by
    cases h : D.isNone <;> simp [s, h]
  have hmode := fixedDivisorOrdinaryDiscreteMode_coefficients F D p a
  have hsign : D.elim (-1 : A) (fun _ => 1) = (s : A) := by
    cases exceptional with
    | none =>
      have hs1 : s = -1 := rfl
      rw [hs1, Int.cast_neg, Int.cast_one]
      rfl
    | some e =>
      have hs1 : s = 1 := rfl
      rw [hs1, Int.cast_one]
      rfl
  have hwv : ∀ M : ℕ, n = M → D.elim (-((M : A) * LaurentPolynomial.T 1))
      (fun e => (M : A) * LaurentPolynomial.T 1 + e.val) =
        d + ((s * n : ℤ) : A) * LaurentPolynomial.T 1 := by
    intro M hM
    rw [hM]
    cases exceptional with
    | none =>
      have hs1 : s = -1 := rfl
      have hd : d = 0 := rfl
      change -((M : A) * LaurentPolynomial.T 1) = d + ((s * M : ℤ) : A) * LaurentPolynomial.T 1
      have h : ∀ {A' : Type} [Ring A'] (t : A') (m : ℕ),
          -((m : A') * t) = 0 + ((-1 * (m : ℤ) : ℤ) : A') * t := by
        intro A' _ t m
        rw [zero_add, neg_one_mul, Int.cast_neg, Int.cast_natCast, neg_mul]
      rw [hd, hs1]
      exact h _ M
    | some e =>
      have hs1 : s = 1 := rfl
      change (M : A) * LaurentPolynomial.T 1 + d = d + ((s * M : ℤ) : A) * LaurentPolynomial.T 1
      rw [hs1, one_mul, Int.cast_natCast, add_comm]
  change RegularFixedDivisorKirwanValue F pt
      ((iritaniChernMultiplier (R := Subring.center B) factor n).1.1 *
        localizedBorelTranslate F (fun _ _ => rfl) (-(if D.isNone then -n else n)) f) value ↔
    value = fixedDivisorOrdinaryDiscreteMode F D p a n
  rw [hj, regularFixedDivisorKirwanValue_iff]
  have hκ : ∀ (r : R) (x : A), Commute x (κ r) := fun r x =>
    Subalgebra.mem_center_iff.mp r.property x
  have hinj : ∀ Q : Polynomial A, Q.eval₂ ev lam = 0 → Q = 0 :=
    fixedDivisorBorelLaurentEvaluation_eval₂_injective F
  have hfac' : ∀ c : ℤ, (((factor c : Subring.center B)) : B) =
      (s : B) * (lam - ev (κ pt)) + ev ((c : A) * κ (zu : R)) :=
    fun c => (hfac c).trans (hnorm c)
  let τ : B →+* B := (localizedBorelTranslate F (fun _ _ => rfl) (-(s * n))).toRingEquiv.toRingHom
  have hτev : ∀ x, τ (ev x) = ev x := htr.1
  have hτlam' : τ lam = lam + ev (((s * n : ℤ) : A) * κ (zu : R)) := hτlam
  have hpos : ∀ M : ℕ, n = M → fixedDivisorOrdinaryDiscreteMode F D p a n =
      κ (((zu⁻¹ : Rˣ) : R) ^ M * algebraMap ℂ R (M.factorial : ℂ)⁻¹) *
        (p.eval (κ pt + ((s * n : ℤ) : A) * κ (zu : R)) +
          ∑ k ∈ a.support,
            κ (((zu⁻¹ : Rˣ) : R) * algebraMap ℂ R ((M : ℂ) + k.val)⁻¹) * ((s : A) * a k)) := by
    intro M hM
    have h := hmode.1 M
    rw [← hM, hwv M hM, hsign] at h
    refine h.trans ?_
    have hz : κ (((zu⁻¹ : Rˣ) : R) ^ M) = LaurentPolynomial.T (-n) := by
      rw [map_pow]
      change (LaurentPolynomial.T (-1) : A) ^ M = _
      rw [LaurentPolynomial.T_pow, mul_neg_one, hM]
    rw [map_mul κ, hz]
    rfl
  have hneg : ∀ m : ℕ+, n = -(m.val : ℤ) → fixedDivisorOrdinaryDiscreteMode F D p a n =
      κ (((m.val - 1).factorial : R) * (-(zu : R)) ^ (m.val - 1)) * ((s : A) * a m) := by
    intro m hm
    rw [hm, hmode.2 m, hsign]
    rfl
  have key := shiftedMatching (A := A) (B := B) κ hκ ev lam hlamc hinj factor zu pt s hs
    hfac' τ n hτev hτlam' p a f hf' (fixedDivisorOrdinaryDiscreteMode F D p a n) hpos hneg value
  exact key

end HodgeAtoms
