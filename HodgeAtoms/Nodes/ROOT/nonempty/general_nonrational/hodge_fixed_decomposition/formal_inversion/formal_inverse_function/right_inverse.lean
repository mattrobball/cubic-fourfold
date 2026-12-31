module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.MvPowerSeries.Substitution
import TauCeti.RingTheory.MvPowerSeries.Order

public section

namespace HodgeAtoms

/-- Right inverse in the formal inverse function theorem: a finite family of power series with zero
constant terms and bijective linear part has a substitution right inverse with zero constant terms
whose own linear part is bijective, and substituting that inverse into the original family is the
identity on power series in the target variables. -/
@[blueprint "HodgeAtoms.mvPowerSeries_rightInverse"]
theorem mvPowerSeries_rightInverse {B : Type} [CommRing B] {σ τ : Type} [Fintype σ] [Fintype τ]
    (g : τ → MvPowerSeries σ B) (hg0 : ∀ i, MvPowerSeries.constantCoeff (g i) = 0)
    (hlin : Function.Bijective (fun v : σ → B => fun i : τ =>
      ∑ α : σ, MvPowerSeries.coeff (Finsupp.single α 1) (g i) * v α)) :
    ∃ (hg : MvPowerSeries.HasSubst g) (inv : σ → MvPowerSeries τ B)
      (hinv : MvPowerSeries.HasSubst inv),
      (∀ α, MvPowerSeries.constantCoeff (inv α) = 0) ∧
      Function.Bijective (fun v : τ → B => fun α : σ =>
        ∑ i : τ, MvPowerSeries.coeff (Finsupp.single i 1) (inv α) * v i) ∧
      (MvPowerSeries.substAlgHom (R := B) hinv).comp
        (MvPowerSeries.substAlgHom (R := B) hg) = AlgHom.id B _ := by
  classical
  -- The matrix of linear coefficients, and the tail of `g` after its linear part.
  let Lmat : τ → σ → B := fun i α => MvPowerSeries.coeff (Finsupp.single α 1) (g i)
  have hLmat : ∀ i α, Lmat i α = MvPowerSeries.coeff (Finsupp.single α 1) (g i) :=
    fun i α => rfl
  let N : τ → MvPowerSeries σ B :=
    fun i => g i - ∑ α : σ, MvPowerSeries.C (Lmat i α) * MvPowerSeries.X α
  have hN : ∀ i, N i = g i - ∑ α : σ, MvPowerSeries.C (Lmat i α) * MvPowerSeries.X α :=
    fun i => rfl
  have hgdecomp : ∀ i, g i =
      (∑ α : σ, MvPowerSeries.C (Lmat i α) * MvPowerSeries.X α) + N i := by
    intro i
    rw [hN i]
    abel
  -- A monomial of total degree `1` is a single variable.
  have hdeg1 : ∀ {d : σ →₀ ℕ}, d.degree = 1 → ∃ α, d = Finsupp.single α 1 := by
    intro d hd
    classical
    have hd0 : d ≠ 0 := by
      intro h
      rw [h] at hd
      simp at hd
    obtain ⟨α, hαmem⟩ := Finsupp.support_nonempty_iff.mpr hd0
    have hαpos : 0 < d α := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hαmem)
    have hdeg : d.degree = d α + ∑ β ∈ d.support.erase α, d β := by
      rw [Finsupp.degree_apply, ← Finset.add_sum_erase _ _ hαmem]
    have hα1 : d α = 1 := by
      have hle : d α ≤ d.degree := by
        rw [Finsupp.degree_apply]
        exact Finset.single_le_sum (fun β _ => Nat.zero_le _) hαmem
      omega
    refine ⟨α, ?_⟩
    ext β
    by_cases hβα : β = α
    · subst hβα
      simp [hα1]
    · have hβ0 : d β = 0 := by
        by_contra hne
        have hβmem : β ∈ d.support.erase α :=
          Finset.mem_erase.mpr ⟨hβα, Finsupp.mem_support_iff.mpr hne⟩
        have hsum0 : ∑ γ ∈ d.support.erase α, d γ = 0 := by omega
        have hz := (Finset.sum_eq_zero_iff_of_nonneg
          (fun γ _ => Nat.zero_le _)).mp hsum0 β hβmem
        exact hne hz
      have hsingle : (Finsupp.single α (1 : ℕ)) β = 0 :=
        Finsupp.single_eq_of_ne hβα
      rw [hβ0, hsingle]
  have hdeg0 : ∀ {d : σ →₀ ℕ}, d.degree = 0 → d = 0 := by
    intro d hd
    ext α
    simp only [Finsupp.zero_apply]
    by_contra hne
    have hαmem : α ∈ d.support := Finsupp.mem_support_iff.mpr hne
    have hle : d α ≤ d.degree := by
      rw [Finsupp.degree_apply]
      exact Finset.single_le_sum (fun β _ => Nat.zero_le _) hαmem
    omega
  -- The tail has no monomials of degree `< 2`.
  have hNcoeff : ∀ (i : τ) (e : σ →₀ ℕ), e.degree < 2 →
      MvPowerSeries.coeff e (N i) = 0 := by
    intro i e he
    rw [hN i, map_sub]
    rcases (by omega : e.degree = 0 ∨ e.degree = 1) with hdeg | hdeg
    · obtain rfl : e = 0 := hdeg0 hdeg
      have hg0' : MvPowerSeries.coeff (0 : σ →₀ ℕ) (g i) = 0 := by
        rw [MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
        exact hg0 i
      have hsum0 : MvPowerSeries.coeff (0 : σ →₀ ℕ)
          (∑ α : σ, MvPowerSeries.C (Lmat i α) * MvPowerSeries.X α) = 0 := by
        rw [MvPowerSeries.coeff_zero_eq_constantCoeff_apply, map_sum]
        apply Finset.sum_eq_zero
        intro α _
        simp
      rw [hg0', hsum0, sub_self]
    · obtain ⟨α, rfl⟩ := hdeg1 hdeg
      have hsum1 : MvPowerSeries.coeff (Finsupp.single α 1)
          (∑ β : σ, MvPowerSeries.C (Lmat i β) * MvPowerSeries.X β) = Lmat i α := by
        rw [map_sum]
        simp only [MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_X]
        refine (Finset.sum_eq_single α ?_ ?_).trans ?_
        · intro β _ hβα
          have hne : ¬ (Finsupp.single α 1 = Finsupp.single β 1) := by
            simp [Finsupp.single_eq_single_iff, Ne.symm hβα]
          simp [hne]
        · simp
        · simp
      rw [hsum1, ← hLmat i α, sub_self]
  have hN0 : ∀ i, MvPowerSeries.constantCoeff (N i) = 0 := by
    intro i
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact hNcoeff i 0 (by simp)
  -- The linear part as a linear equivalence, and the inverse matrix.
  let Lmap : (σ → B) →ₗ[B] (τ → B) :=
    { toFun := fun v i => ∑ α : σ, MvPowerSeries.coeff (Finsupp.single α 1) (g i) * v α
      map_add' := by
        intro x y
        funext i
        simp only [Pi.add_apply]
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun α _ => by rw [mul_add]
      map_smul' := by
        intro c x
        funext i
        simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun α _ => by ring }
  let e : (σ → B) ≃ₗ[B] (τ → B) := LinearEquiv.ofBijective Lmap hlin
  have he : ∀ (v : σ → B) (i : τ),
      e v i = ∑ α : σ, MvPowerSeries.coeff (Finsupp.single α 1) (g i) * v α :=
    fun v i => rfl
  let InvMat : σ → τ → B := fun α j => (e.symm (Pi.single j (1 : B))) α
  have hInvMat : ∀ α j, InvMat α j = (e.symm (Pi.single j (1 : B))) α :=
    fun α j => rfl
  have hA : ∀ i j, (∑ α : σ, Lmat i α * InvMat α j) =
      (Pi.single j (1 : B) : τ → B) i := by
    intro i j
    have h := congrFun (LinearEquiv.apply_symm_apply e (Pi.single j (1 : B))) i
    rw [he] at h
    exact h
  -- Substitution into `g` splits off its linear part.
  have hCX : ∀ (u : σ → MvPowerSeries τ B) (hu : MvPowerSeries.HasSubst u) (c : B) (α : σ),
      MvPowerSeries.subst u (MvPowerSeries.C c * MvPowerSeries.X α) =
        MvPowerSeries.C c * u α := by
    intro u hu c α
    rw [MvPowerSeries.subst_mul hu, MvPowerSeries.subst_C, MvPowerSeries.subst_X hu]
  have hgsubst : ∀ (u : σ → MvPowerSeries τ B) (hu : MvPowerSeries.HasSubst u) (i : τ),
      MvPowerSeries.subst u (g i) =
        (∑ α : σ, MvPowerSeries.C (Lmat i α) * u α) + MvPowerSeries.subst u (N i) := by
    intro u hu i
    rw [hgdecomp i, ← MvPowerSeries.substAlgHom_apply hu, map_add, map_sum,
      MvPowerSeries.substAlgHom_apply hu (N i)]
    congr 1
    apply Finset.sum_congr rfl
    intro α _
    rw [MvPowerSeries.substAlgHom_apply, hCX u hu]
  -- The iterates `inv^(k+1) = L⁻¹ (X - N(inv^k))`, starting from `0`.
  let seq : ℕ → σ → MvPowerSeries τ B :=
    fun k => Nat.rec (motive := fun _ => σ → MvPowerSeries τ B) (fun _ => 0)
      (fun _ ih α => ∑ i : τ, MvPowerSeries.C (InvMat α i) *
        (MvPowerSeries.X i - MvPowerSeries.subst ih (N i))) k
  have seq_zero_app : ∀ α, seq 0 α = 0 := fun α => rfl
  have seq_succ_app : ∀ k α, seq (k + 1) α =
      ∑ i : τ, MvPowerSeries.C (InvMat α i) *
        (MvPowerSeries.X i - MvPowerSeries.subst (seq k) (N i)) := fun k α => rfl
  have hseqC : ∀ k α, MvPowerSeries.constantCoeff (seq k α) = 0 := by
    intro k
    induction k with
    | zero =>
      intro α
      rw [seq_zero_app]
      simp
    | succ k ih =>
      intro α
      rw [seq_succ_app, map_sum]
      apply Finset.sum_eq_zero
      intro i _
      have hsub0 : MvPowerSeries.constantCoeff (MvPowerSeries.subst (seq k) (N i)) = 0 :=
        MvPowerSeries.constantCoeff_subst_eq_zero
          (MvPowerSeries.hasSubst_of_constantCoeff_zero ih) ih (hN0 i)
      simp [hsub0]
  have hCmul : ∀ (c : B) (f : MvPowerSeries τ B) (m : ℕ∞),
      m ≤ f.order → m ≤ (MvPowerSeries.C c * f).order := by
    intro c f m hm
    refine le_trans ?_ MvPowerSeries.le_order_mul
    exact hm.trans le_add_self
  -- Key step: substituting into the tail gains one degree of agreement.
  have key : ∀ (k : ℕ) (u v : σ → MvPowerSeries τ B),
      (∀ α, MvPowerSeries.constantCoeff (u α) = 0) →
      (∀ α, MvPowerSeries.constantCoeff (v α) = 0) →
      (∀ α, ((k : ℕ) : ℕ∞) ≤ (u α - v α).order) →
      ∀ i, (((k + 1 : ℕ)) : ℕ∞) ≤
        (MvPowerSeries.subst u (N i) - MvPowerSeries.subst v (N i)).order := by
    intro k u v hu0 hv0 hagree i
    have huHas := MvPowerSeries.hasSubst_of_constantCoeff_zero hu0
    have hvHas := MvPowerSeries.hasSubst_of_constantCoeff_zero hv0
    apply MvPowerSeries.le_order
    intro e he
    have hek : e.degree < k + 1 := by exact_mod_cast he
    rw [map_sub, MvPowerSeries.coeff_subst huHas, MvPowerSeries.coeff_subst hvHas,
      sub_eq_zero]
    apply finsum_congr
    intro d
    by_cases hd2 : d.degree < 2
    · rw [hNcoeff i d hd2]
      simp
    · have hdge : 2 ≤ d.degree := Nat.le_of_not_lt hd2
      have hprod : (((k + 1 : ℕ)) : ℕ∞) ≤
          ((d.prod fun α n => (u α) ^ n) - (d.prod fun α n => (v α) ^ n)).order := by
        obtain ⟨α0, hα0ne⟩ : ∃ α, d α ≠ 0 := by
          by_contra hc
          simp only [not_exists, not_not] at hc
          have hd0 : d = 0 := Finsupp.ext hc
          rw [hd0] at hdge
          simp at hdge
        have hα0mem : α0 ∈ d.support := Finsupp.mem_support_iff.mpr hα0ne
        have hα0pos : 0 < d α0 := Nat.pos_of_ne_zero hα0ne
        have hα0le : d α0 ≤ d.degree := by
          rw [Finsupp.degree_apply]
          exact Finset.single_le_sum (fun β _ => Nat.zero_le _) hα0mem
        have hPu : d.prod (fun α n => (u α) ^ n) =
            (u α0) ^ (d α0) * ∏ α ∈ d.support.erase α0, (u α) ^ (d α) := by
          rw [Finsupp.prod]
          exact (Finset.mul_prod_erase _ _ hα0mem).symm
        have hPv : d.prod (fun α n => (v α) ^ n) =
            (v α0) ^ (d α0) * ∏ α ∈ d.support.erase α0, (v α) ^ (d α) := by
          rw [Finsupp.prod]
          exact (Finset.mul_prod_erase _ _ hα0mem).symm
        have hhead : (((k + d α0 - 1 : ℕ)) : ℕ∞) ≤
            ((u α0) ^ (d α0) - (v α0) ^ (d α0)).order :=
          MvPowerSeries.le_order_pow_sub_pow (hu0 α0) (hv0 α0) (hagree α0)
        have hRord : (((d.degree - d α0 : ℕ)) : ℕ∞) ≤
            (∏ α ∈ d.support.erase α0, (u α) ^ (d α)).order := by
          have hsum : (((∑ α ∈ d.support.erase α0, d α : ℕ)) : ℕ∞) ≤
              (∏ α ∈ d.support.erase α0, (u α) ^ (d α)).order := by
            calc (((∑ α ∈ d.support.erase α0, d α : ℕ)) : ℕ∞)
                = ∑ α ∈ d.support.erase α0, ((d α : ℕ) : ℕ∞) := by
                  rw [Nat.cast_sum]
              _ ≤ ∑ α ∈ d.support.erase α0, ((u α) ^ (d α)).order :=
                  Finset.sum_le_sum fun α _ =>
                    MvPowerSeries.le_order_pow_of_constantCoeff_eq_zero (d α) (hu0 α)
              _ ≤ (∏ α ∈ d.support.erase α0, (u α) ^ (d α)).order :=
                  MvPowerSeries.le_order_prod _ _
          have hdeg_eq : (∑ α ∈ d.support.erase α0, d α) = d.degree - d α0 := by
            have h1 := Finset.add_sum_erase d.support (fun α => d α) hα0mem
            rw [Finsupp.degree_apply]
            omega
          rwa [hdeg_eq] at hsum
        have hRdiff : ((k : ℕ) : ℕ∞) ≤
            ((∏ α ∈ d.support.erase α0, (u α) ^ (d α)) -
              (∏ α ∈ d.support.erase α0, (v α) ^ (d α))).order := by
          apply MvPowerSeries.le_order_prod_sub_prod
          intro α hαmem
          have hαpos : 0 < d α :=
            Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Finset.mem_of_mem_erase hαmem))
          have hpow := MvPowerSeries.le_order_pow_sub_pow (hu0 α) (hv0 α) (hagree α)
            (k := d α)
          refine le_trans ?_ hpow
          exact_mod_cast (by omega : k ≤ k + d α - 1)
        have hheadord : ((d α0 : ℕ) : ℕ∞) ≤ ((v α0) ^ (d α0)).order :=
          MvPowerSeries.le_order_pow_of_constantCoeff_eq_zero _ (hv0 α0)
        rw [hPu, hPv]
        apply MvPowerSeries.le_order_mul_sub_mul
        · have hle1 : (((k + 1 : ℕ)) : ℕ∞) ≤
              (((k + d α0 - 1) + (d.degree - d α0) : ℕ) : ℕ∞) := by
            exact_mod_cast (by omega : k + 1 ≤ (k + d α0 - 1) + (d.degree - d α0))
          rw [Nat.cast_add] at hle1
          exact hle1.trans (add_le_add hhead hRord)
        · have hle2 : (((k + 1 : ℕ)) : ℕ∞) ≤ ((d α0 : ℕ) : ℕ∞) + ((k : ℕ) : ℕ∞) := by
            rw [← Nat.cast_add]
            exact_mod_cast (by omega : k + 1 ≤ d α0 + k)
          exact hle2.trans (add_le_add hheadord hRdiff)
      have hcoeff : MvPowerSeries.coeff e (d.prod fun α n => (u α) ^ n) =
          MvPowerSeries.coeff e (d.prod fun α n => (v α) ^ n) :=
        MvPowerSeries.coeff_eq_of_lt_order_sub
          (lt_of_lt_of_le (by exact_mod_cast hek) hprod)
      rw [hcoeff]
  -- Consecutive iterates agree in one more degree each step.
  have hstab : ∀ k α, ((k : ℕ) : ℕ∞) ≤ (seq (k + 1) α - seq k α).order := by
    intro k
    induction k with
    | zero =>
      intro α
      simp
    | succ k ih =>
      intro α
      have hid : seq (k + 1 + 1) α - seq (k + 1) α =
          ∑ i : τ, MvPowerSeries.C (InvMat α i) *
            (MvPowerSeries.subst (seq k) (N i) -
              MvPowerSeries.subst (seq (k + 1)) (N i)) := by
        rw [seq_succ_app (k + 1) α, seq_succ_app k α, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro i _
        ring
      rw [hid]
      apply MvPowerSeries.le_order_sum
      intro i _
      have hagree : ∀ β, ((k : ℕ) : ℕ∞) ≤ (seq k β - seq (k + 1) β).order := by
        intro β
        rw [← neg_sub (seq (k + 1) β) (seq k β), MvPowerSeries.order_neg]
        exact ih β
      have hdiff := key k (seq k) (seq (k + 1)) (hseqC k) (hseqC (k + 1)) hagree i
      exact hCmul _ _ _ hdiff
  -- The limit of the iterates.
  have hex : ∀ α, ∃ g : MvPowerSeries τ B,
      ∀ n : ℕ, ((n : ℕ) : ℕ∞) ≤ (g - seq n α).order :=
    fun α => MvPowerSeries.exists_forall_le_order_sub (f := fun n => seq n α)
      (fun n => hstab n α)
  choose inv hinvclose using hex
  have hinv0 : ∀ α, MvPowerSeries.constantCoeff (inv α) = 0 := by
    intro α
    have h1 := hinvclose α 1
    have hc : MvPowerSeries.coeff (0 : τ →₀ ℕ) (inv α) =
        MvPowerSeries.coeff (0 : τ →₀ ℕ) (seq 1 α) :=
      MvPowerSeries.coeff_eq_of_lt_order_sub (lt_of_lt_of_le (by simp) h1)
    rw [MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
      MvPowerSeries.coeff_zero_eq_constantCoeff_apply, hseqC 1 α] at hc
    exact hc
  have hinvHas : MvPowerSeries.HasSubst inv :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero hinv0
  -- The limit satisfies the fixed-point equation.
  have hfix : ∀ α, inv α =
      ∑ i : τ, MvPowerSeries.C (InvMat α i) *
        (MvPowerSeries.X i - MvPowerSeries.subst inv (N i)) := by
    intro α
    ext e
    have hlt : ((e.degree : ℕ) : ℕ∞) < (((e.degree + 2 : ℕ)) : ℕ∞) := by
      exact_mod_cast (show e.degree < e.degree + 2 by omega)
    have step1 : MvPowerSeries.coeff e (inv α) =
        MvPowerSeries.coeff e (seq (e.degree + 2) α) :=
      MvPowerSeries.coeff_eq_of_lt_order_sub
        (lt_of_lt_of_le hlt (hinvclose α (e.degree + 2)))
    have hagree : ∀ β, (((e.degree + 1 : ℕ)) : ℕ∞) ≤
        (seq (e.degree + 1) β - inv β).order := by
      intro β
      rw [← neg_sub (inv β) (seq (e.degree + 1) β), MvPowerSeries.order_neg]
      exact hinvclose β (e.degree + 1)
    have hdiff2 : (((e.degree + 2 : ℕ)) : ℕ∞) ≤
        ((∑ i : τ, MvPowerSeries.C (InvMat α i) *
          (MvPowerSeries.X i - MvPowerSeries.subst inv (N i))) -
          seq (e.degree + 2) α).order := by
      have hid : (∑ i : τ, MvPowerSeries.C (InvMat α i) *
            (MvPowerSeries.X i - MvPowerSeries.subst inv (N i))) -
          seq (e.degree + 2) α =
          ∑ i : τ, MvPowerSeries.C (InvMat α i) *
            (MvPowerSeries.subst (seq (e.degree + 1)) (N i) -
              MvPowerSeries.subst inv (N i)) := by
        have hseqeq : seq (e.degree + 2) α =
            ∑ i : τ, MvPowerSeries.C (InvMat α i) *
              (MvPowerSeries.X i - MvPowerSeries.subst (seq (e.degree + 1)) (N i)) :=
          seq_succ_app (e.degree + 1) α
        rw [hseqeq, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro i _
        ring
      rw [hid]
      apply MvPowerSeries.le_order_sum
      intro i _
      have hdiff := key (e.degree + 1) (seq (e.degree + 1)) inv
        (hseqC (e.degree + 1)) hinv0 hagree i
      exact hCmul _ _ _ hdiff
    have step2 : MvPowerSeries.coeff e
        (∑ i : τ, MvPowerSeries.C (InvMat α i) *
          (MvPowerSeries.X i - MvPowerSeries.subst inv (N i))) =
        MvPowerSeries.coeff e (seq (e.degree + 2) α) :=
      MvPowerSeries.coeff_eq_of_lt_order_sub (lt_of_lt_of_le hlt hdiff2)
    rw [step1, step2]
  -- Applying the linear part to the fixed-point equation.
  have hlincomb : ∀ i, (∑ α : σ, MvPowerSeries.C (Lmat i α) * inv α) =
      MvPowerSeries.X i - MvPowerSeries.subst inv (N i) := by
    intro i
    have hterm : ∀ α, MvPowerSeries.C (Lmat i α) * inv α =
        ∑ j : τ, MvPowerSeries.C (Lmat i α * InvMat α j) *
          (MvPowerSeries.X j - MvPowerSeries.subst inv (N j)) := by
      intro α
      rw [hfix α, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [← mul_assoc, ← map_mul]
    calc (∑ α : σ, MvPowerSeries.C (Lmat i α) * inv α)
        = ∑ α : σ, ∑ j : τ, MvPowerSeries.C (Lmat i α * InvMat α j) *
            (MvPowerSeries.X j - MvPowerSeries.subst inv (N j)) := by
          simp_rw [hterm]
      _ = ∑ j : τ, ∑ α : σ, MvPowerSeries.C (Lmat i α * InvMat α j) *
            (MvPowerSeries.X j - MvPowerSeries.subst inv (N j)) :=
          Finset.sum_comm
      _ = ∑ j : τ, MvPowerSeries.C ((Pi.single j (1 : B) : τ → B) i) *
            (MvPowerSeries.X j - MvPowerSeries.subst inv (N j)) := by
          apply Finset.sum_congr rfl
          intro j _
          rw [← Finset.sum_mul, ← map_sum, hA i j]
      _ = MvPowerSeries.X i - MvPowerSeries.subst inv (N i) := by
          refine (Finset.sum_eq_single i ?_ ?_).trans ?_
          · intro j _ hji
            simp only [Pi.single_apply, ite_eq_right (Ne.symm hji), map_zero, zero_mul]
          · simp
          · simp
  have hsub_id : ∀ i, MvPowerSeries.subst inv (g i) = MvPowerSeries.X i := by
    intro i
    rw [hgsubst inv hinvHas i, hlincomb i, sub_add_cancel]
  -- The linear part of the inverse is the inverse matrix.
  have hcoeff1 : ∀ α i, MvPowerSeries.coeff (Finsupp.single i 1) (inv α) = InvMat α i := by
    intro α i
    have hsubst0 : ∀ j, MvPowerSeries.coeff (Finsupp.single i 1)
        (MvPowerSeries.subst inv (N j)) = 0 := by
      intro j
      have hagree1 : ∀ β, ((1 : ℕ) : ℕ∞) ≤ (inv β - (0 : σ → MvPowerSeries τ B) β).order := by
        intro β
        simp only [Pi.zero_apply, sub_zero]
        exact MvPowerSeries.one_le_order_iff_constCoeff_eq_zero.mpr (hinv0 β)
      have hord := key 1 inv 0 hinv0 (fun β => by simp) hagree1 j
      rw [MvPowerSeries.subst_zero_of_constantCoeff_zero (hN0 j), sub_zero] at hord
      refine MvPowerSeries.coeff_of_lt_order (lt_of_lt_of_le ?_ hord)
      exact_mod_cast (show (Finsupp.single i 1).degree < 2 by simp)
    rw [hfix α, map_sum]
    have hterm : ∀ j : τ, MvPowerSeries.coeff (Finsupp.single i 1)
        (MvPowerSeries.C (InvMat α j) *
          (MvPowerSeries.X j - MvPowerSeries.subst inv (N j))) =
        InvMat α j * MvPowerSeries.coeff (Finsupp.single i 1) (MvPowerSeries.X j) := by
      intro j
      rw [MvPowerSeries.coeff_C_mul, map_sub, hsubst0 j, sub_zero]
    simp_rw [hterm]
    refine (Finset.sum_eq_single i ?_ ?_).trans ?_
    · intro j _ hji
      have hne : ¬ (Finsupp.single i 1 = Finsupp.single j 1) := by
        simp [Finsupp.single_eq_single_iff, Ne.symm hji]
      simp [MvPowerSeries.coeff_X, hne]
    · simp
    · simp [MvPowerSeries.coeff_X]
  have hLinvfun : (fun w : τ → B => fun α : σ =>
        ∑ i : τ, MvPowerSeries.coeff (Finsupp.single i 1) (inv α) * w i) = ⇑e.symm := by
    funext w α
    simp_rw [hcoeff1]
    have hw : w = ∑ i : τ, w i • Pi.single i (1 : B) := by
      ext j
      simp [Pi.single_apply]
    calc (∑ i : τ, InvMat α i * w i) = ∑ i : τ, w i * InvMat α i :=
          Finset.sum_congr rfl fun i _ => mul_comm _ _
      _ = (∑ i : τ, w i • e.symm (Pi.single i (1 : B))) α := by
          rw [Finset.sum_apply]
          apply Finset.sum_congr rfl
          intro i _
          simp only [hInvMat, Pi.smul_apply, smul_eq_mul]
      _ = (e.symm w) α := by
          conv_rhs => rw [hw]
          rw [map_sum, Finset.sum_apply, Finset.sum_apply]
          apply Finset.sum_congr rfl
          intro i _
          rw [map_smul]
  have hbij : Function.Bijective (fun w : τ → B => fun α : σ =>
      ∑ i : τ, MvPowerSeries.coeff (Finsupp.single i 1) (inv α) * w i) := by
    rw [hLinvfun]
    exact e.symm.toEquiv.bijective
  refine ⟨MvPowerSeries.hasSubst_of_constantCoeff_zero hg0, inv, hinvHas, hinv0, hbij, ?_⟩
  refine AlgHom.ext fun f => ?_
  simp only [AlgHom.comp_apply, AlgHom.id_apply, MvPowerSeries.substAlgHom_apply]
  rw [MvPowerSeries.subst_comp_subst_apply
    (MvPowerSeries.hasSubst_of_constantCoeff_zero hg0) hinvHas]
  have hX : (fun i => MvPowerSeries.subst inv (g i)) =
      (MvPowerSeries.X : τ → MvPowerSeries τ B) := funext hsub_id
  rw [hX]
  exact congrFun MvPowerSeries.subst_self f

end HodgeAtoms
