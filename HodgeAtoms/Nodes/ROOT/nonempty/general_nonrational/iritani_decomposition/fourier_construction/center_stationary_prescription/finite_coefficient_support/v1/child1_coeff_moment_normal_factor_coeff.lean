module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».weighted_stationary_gaussian_series.api
public import HodgeAtoms.Nodes.Concepts.BernoulliStirlingStationaryExpansion
public import Mathlib.RingTheory.PowerSeries.Binomial
import TauCeti.RingTheory.PowerSeries.Substitution
public section
open scoped BigOperators
namespace HodgeAtoms
/-- Normal-factor coefficient expansion: the coefficient at `N` of the center normal
factor is the finsum over normal indices (root-logarithm multiplicities, binomial
orders, Stirling orders and inverse orders) of total normal degree `N` of the
product of the root-logarithm, binomial, Bernoulli-Stirling and inverse-root
factors. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.center_stationary_prescription.finite_coefficient_support.v1.child1_coeff_moment.normal_factor_coeff"]
theorem centerStationaryNormalFactorCoeffFinsum {R : Type*} [CommRing R]
    [Algebra ℚ R] (r : ℕ) (z : Rˣ) (ε : Fin r → R) (N : ℕ) :
    PowerSeries.coeff N (weightedStationaryNormalFactor
        (fun i : Option (Fin r) => i.elim 1 (fun _ => -1))
        (fun i : Option (Fin r) => i.elim 0 ε) z) =
      ∑ᶠ t : (Fin r → ℕ →₀ ℕ) × (Fin r → ℕ) × (Option (Fin r) → ℕ) × (Fin r → ℕ),
        if (∑ a, (t.1 a).sum fun k n => (k + 1) * n) +
            (∑ a, (t.2.1 a + t.2.2.2 a)) + (∑ a : Option (Fin r), t.2.2.1 a) = N then
          (∏ a, (t.1 a).prod fun k n =>
            (-(ε a) * ↑(z⁻¹ : Rˣ) * (-(ε a)) ^ (k + 1) *
              algebraMap ℚ R (((-1 : ℚ) ^ (k + 2)) /
                (((k + 1 : ℕ) : ℚ) * (k + 2 : ℕ)))) ^ n *
              algebraMap ℚ R ((n.factorial : ℚ)⁻¹)) *
          (∏ a, algebraMap ℚ R (PowerSeries.coeff (t.2.1 a)
              (PowerSeries.binomialSeries ℚ (-1 / 2 : ℚ))) *
            (-(ε a)) ^ t.2.1 a) *
          (∏ a : Option (Fin r), algebraMap ℚ R (PowerSeries.coeff (t.2.2.1 a)
              bernoulliStirlingStationaryExpansion) *
            (a.elim (z : R) (fun _ => -(z : R))) ^ t.2.2.1 a) *
          (∏ a, algebraMap ℚ R (PowerSeries.coeff (t.2.2.2 a)
              (PowerSeries.binomialSeries ℚ (-(t.2.2.1 (some a) : ℚ)))) *
            (-(ε a)) ^ t.2.2.2 a)
        else 0 := by
  classical
  set Wdeg : (ℕ →₀ ℕ) → ℕ := fun u => u.sum fun k n => (k + 1) * n with hWdeg
  set bf : Fin r → ℕ → R := fun a k => -(ε a) * ↑(z⁻¹ : Rˣ) * (-(ε a)) ^ (k + 1) *
    algebraMap ℚ R (((-1 : ℚ) ^ (k + 2)) / (((k + 1 : ℕ) : ℚ) * (k + 2 : ℕ))) with hbf
  set Deg : ((Fin r → ℕ →₀ ℕ) × (Fin r → ℕ) × (Option (Fin r) → ℕ) × (Fin r → ℕ)) → ℕ :=
    fun t => (∑ a, Wdeg (t.1 a)) + (∑ a, (t.2.1 a + t.2.2.2 a)) +
      (∑ a : Option (Fin r), t.2.2.1 a) with hDeg
  set TermG : ((Fin r → ℕ →₀ ℕ) × (Fin r → ℕ) × (Option (Fin r) → ℕ) × (Fin r → ℕ)) → R :=
    fun t => (∏ a, (t.1 a).prod fun k n => (bf a k) ^ n *
        algebraMap ℚ R ((n.factorial : ℚ)⁻¹)) *
      (∏ a, algebraMap ℚ R (PowerSeries.coeff (t.2.1 a)
        (PowerSeries.binomialSeries ℚ (-1 / 2 : ℚ))) * (-(ε a)) ^ t.2.1 a) *
      (∏ a : Option (Fin r), algebraMap ℚ R (PowerSeries.coeff (t.2.2.1 a)
          bernoulliStirlingStationaryExpansion) *
        (a.elim (z : R) (fun _ => -(z : R))) ^ t.2.2.1 a) *
      (∏ a, algebraMap ℚ R (PowerSeries.coeff (t.2.2.2 a)
          (PowerSeries.binomialSeries ℚ (-(t.2.2.1 (some a) : ℚ)))) *
        (-(ε a)) ^ t.2.2.2 a) with hTermG
  set RT : Fin r → ((ℕ × ℕ) × (ℕ × ℕ) × (ℕ →₀ ℕ) × (ℕ × ℕ)) → R :=
    fun a x => ((x.2.2.1).prod fun k n => (bf a k) ^ n *
        algebraMap ℚ R ((n.factorial : ℚ)⁻¹)) *
      (algebraMap ℚ R (PowerSeries.coeff x.2.1.2
        (PowerSeries.binomialSeries ℚ (-1 / 2 : ℚ))) * (-(ε a)) ^ x.2.1.2) *
      (algebraMap ℚ R (PowerSeries.coeff x.2.2.2.1
          bernoulliStirlingStationaryExpansion) * (-(z : R)) ^ x.2.2.2.1) *
      (algebraMap ℚ R (PowerSeries.coeff x.2.2.2.2
          (PowerSeries.binomialSeries ℚ (-(x.2.2.2.1 : ℚ)))) *
        (-(ε a)) ^ x.2.2.2.2) with hRT
  set Conds : ((ℕ × ℕ) × (Fin r →₀ ℕ) × (Fin r → ((ℕ × ℕ) × (ℕ × ℕ) × (ℕ →₀ ℕ) × (ℕ × ℕ)))) → Prop :=
    fun y => y.1.1 + y.1.2 = N ∧ (∑ a, y.2.1 a) = y.1.2 ∧ ∀ a,
      ((y.2.2 a).1.1 + (y.2.2 a).1.2 = y.2.1 a ∧
        (y.2.2 a).2.1.1 + (y.2.2 a).2.1.2 = (y.2.2 a).1.1 ∧
        Wdeg (y.2.2 a).2.2.1 = (y.2.2 a).2.1.1 ∧
        (y.2.2 a).2.2.2.1 + (y.2.2 a).2.2.2.2 = (y.2.2 a).1.2) with hConds
  set forget : ((ℕ × ℕ) × (Fin r →₀ ℕ) × (Fin r → ((ℕ × ℕ) × (ℕ × ℕ) × (ℕ →₀ ℕ) × (ℕ × ℕ)))) →
      ((Fin r → ℕ →₀ ℕ) × (Fin r → ℕ) × (Option (Fin r) → ℕ) × (Fin r → ℕ)) :=
    fun y => ((fun a => (y.2.2 a).2.2.1), (fun a => (y.2.2 a).2.1.2),
      (fun i => i.elim y.1.1 (fun a => (y.2.2 a).2.2.2.1)),
      (fun a => (y.2.2 a).2.2.2.2)) with hforget
  set BigTerm : ((ℕ × ℕ) × (Fin r →₀ ℕ) × (Fin r → ((ℕ × ℕ) × (ℕ × ℕ) × (ℕ →₀ ℕ) × (ℕ × ℕ)))) → R :=
    fun y => (algebraMap ℚ R (PowerSeries.coeff y.1.1 bernoulliStirlingStationaryExpansion) *
        (z : R) ^ y.1.1) * ∏ a, RT a (y.2.2 a) with hBigTerm
  set rwgt : Option (Fin r) → ℚˣ := fun i => i.elim 1 (fun _ => -1) with hrwgt
  set rts : Option (Fin r) → R := fun i => i.elim 0 ε with hrts
  set aInvF : Option (Fin r) → PowerSeries R :=
    fun i => PowerSeries.C (algebraMap ℚ R (↑((rwgt i)⁻¹) : ℚ)) * PowerSeries.X with haInvF
  set yyF : Option (Fin r) → PowerSeries R :=
    fun i => PowerSeries.C (rts i) * aInvF i with hyyF
  set Lf : PowerSeries ℚ := PowerSeries.mk fun k : ℕ =>
    if k = 0 then (0 : ℚ) else (-1 : ℚ) ^ (k + 1) / ((k : ℚ) * (k + 1 : ℕ)) with hLf
  set φF : Option (Fin r) → PowerSeries R :=
    fun i => PowerSeries.C (-(rts i) * ↑(z⁻¹ : Rˣ)) * PowerSeries.subst (yyF i) Lf with hφF
  set σF : Option (Fin r) → PowerSeries R :=
    fun i => PowerSeries.C (z : R) * aInvF i * PowerSeries.invOfUnit (1 + yyF i) 1 with hσF
  set FF : Option (Fin r) → PowerSeries R :=
    fun i => PowerSeries.subst (φF i) (PowerSeries.exp R) *
      PowerSeries.subst (yyF i) (PowerSeries.binomialSeries R (-1 / 2 : ℚ)) *
      PowerSeries.subst (σF i) bernoulliStirlingStationaryExpansion with hFF
  have hG1 : ∀ {α β : Type} (f : α × β → R), (Function.support f).Finite →
      (∑ᶠ p, f p) = ∑ᶠ a, ∑ᶠ b, f (a, b) := by
    intro α β f hf
    have key : ∀ p, p ∉ hf.toFinset → f p = 0 := fun p hp =>
      Function.notMem_support.mp (fun hsupp => hp ((Set.Finite.mem_toFinset hf).mpr hsupp))
    calc (∑ᶠ p, f p) = ∑ p ∈ hf.toFinset, f p :=
          finsum_eq_sum_of_support_subset f
            (fun p hp => (Set.Finite.mem_toFinset hf).mpr hp)
      _ = ∑ p ∈ hf.toFinset.image Prod.fst ×ˢ hf.toFinset.image Prod.snd, f p :=
          Finset.sum_subset
            (fun p hp => Finset.mem_product.mpr
              ⟨Finset.mem_image_of_mem Prod.fst hp, Finset.mem_image_of_mem Prod.snd hp⟩)
            (fun p _ hp => key p hp)
      _ = ∑ a ∈ hf.toFinset.image Prod.fst,
            ∑ b ∈ hf.toFinset.image Prod.snd, f (a, b) :=
          Finset.sum_product _ _ _
      _ = ∑ᶠ a, ∑ᶠ b, f (a, b) := by
          rw [finsum_eq_sum_of_support_subset (fun a => ∑ᶠ b, f (a, b)) (s :=
            hf.toFinset.image Prod.fst) ?_]
          · apply Finset.sum_congr rfl
            intro a _
            exact (finsum_eq_sum_of_support_subset (fun b => f (a, b))
              (fun b hb => Finset.mem_image_of_mem Prod.snd
                ((Set.Finite.mem_toFinset hf).mpr hb))).symm
          · intro a ha
            rw [Function.mem_support] at ha
            by_contra hmem
            apply ha
            have hz : ∀ b, f (a, b) = 0 := fun b => by_contra (fun hb =>
              hmem (Finset.mem_image_of_mem Prod.fst
                ((Set.Finite.mem_toFinset hf).mpr hb)))
            rw [finsum_congr hz]
            exact finsum_eq_sum_of_support_subset (fun _ : β => (0 : R))
              (s := ∅) (fun b hb => (hb (rfl)).elim) |>.trans Finset.sum_empty
  have hGmul : ∀ {α β : Type} (f : α → R) (g : β → R),
      (Function.support f).Finite → (Function.support g).Finite →
      (∑ᶠ a, f a) * (∑ᶠ b, g b) = ∑ᶠ p : α × β, f p.1 * g p.2 := by
    intro α β f g hf hg
    calc (∑ᶠ a, f a) * (∑ᶠ b, g b)
        = (∑ a ∈ hf.toFinset, f a) * (∑ b ∈ hg.toFinset, g b) := by
          rw [finsum_eq_sum_of_support_subset f
            (fun a ha => (Set.Finite.mem_toFinset hf).mpr ha),
            finsum_eq_sum_of_support_subset g
            (fun b hb => (Set.Finite.mem_toFinset hg).mpr hb)]
      _ = ∑ a ∈ hf.toFinset, ∑ b ∈ hg.toFinset, f a * g b :=
          Finset.sum_mul_sum _ _ _ _
      _ = ∑ p ∈ hf.toFinset ×ˢ hg.toFinset, f p.1 * g p.2 :=
          (Finset.sum_product hf.toFinset hg.toFinset
            (fun p : α × β => f p.1 * g p.2)).symm
      _ = ∑ᶠ p : α × β, f p.1 * g p.2 :=
          (finsum_eq_sum_of_support_subset _
            (fun p hp => Finset.mem_product.mpr
              ⟨(Set.Finite.mem_toFinset hf).mpr (left_ne_zero_of_mul hp),
                (Set.Finite.mem_toFinset hg).mpr (right_ne_zero_of_mul hp)⟩)).symm
  have hGprod : ∀ {κ : Type} (f : Fin r → κ → R),
      (∀ a, (Function.support (f a)).Finite) →
      (∏ a, ∑ᶠ j, f a j) = ∑ᶠ x : Fin r → κ, ∏ a, f a (x a) := by
    intro κ f hf
    calc (∏ a, ∑ᶠ j, f a j)
        = ∏ a, ∑ j ∈ (hf a).toFinset, f a j := by
          apply Finset.prod_congr rfl
          intro a _
          exact finsum_eq_sum_of_support_subset _
            (fun j hj => (Set.Finite.mem_toFinset (hf a)).mpr hj)
      _ = ∑ x ∈ Fintype.piFinset (fun a => (hf a).toFinset), ∏ a, f a (x a) :=
          Finset.prod_univ_sum _ _
      _ = ∑ᶠ x : Fin r → κ, ∏ a, f a (x a) :=
          (finsum_eq_sum_of_support_subset _ (fun x hx => by
            rw [Finset.mem_coe, Fintype.mem_piFinset]
            intro a
            rw [Set.Finite.mem_toFinset]
            exact fun hf0 => hx (Finset.prod_eq_zero (Finset.mem_univ a) hf0))).symm
  have hAntidiag : ∀ (F : ℕ × ℕ → R) (M : ℕ),
      (∑ᶠ p, if p.1 + p.2 = M then F p else 0) =
        ∑ p ∈ Finset.HasAntidiagonal.antidiagonal M, F p := by
    intro F M
    calc (∑ᶠ p, if p.1 + p.2 = M then F p else 0)
        = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal M,
            (if p.1 + p.2 = M then F p else 0) :=
          finsum_eq_sum_of_support_subset _ (fun p hp => by
            rw [Finset.mem_coe, Finset.HasAntidiagonal.mem_antidiagonal]
            by_contra hne
            exact hp (if_neg hne))
      _ = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal M, F p :=
          Finset.sum_congr rfl (fun p hp =>
            if_pos (Finset.HasAntidiagonal.mem_antidiagonal.mp hp))
  have hFsuppAntidiag : ∀ (F : (Fin r →₀ ℕ) → R) (q : ℕ),
      (∑ᶠ l, if (∑ a, l a) = q then F l else 0) =
        ∑ l ∈ Finset.finsuppAntidiag Finset.univ q, F l := by
    intro F q
    calc (∑ᶠ l, if (∑ a, l a) = q then F l else 0)
        = ∑ l ∈ Finset.finsuppAntidiag Finset.univ q,
            (if (∑ a, l a) = q then F l else 0) :=
          finsum_eq_sum_of_support_subset _ (fun l hl => by
            rw [Finset.mem_coe, Finset.mem_finsuppAntidiag]
            refine ⟨?_, Finset.subset_univ _⟩
            by_contra hne
            exact hl (if_neg hne))
      _ = ∑ l ∈ Finset.finsuppAntidiag Finset.univ q, F l :=
          Finset.sum_congr rfl (fun l hl =>
            if_pos (Finset.mem_finsuppAntidiag.mp hl).1)
  have hsubtype : ∀ {α : Type} (p : α → Prop) (G : α → R),
      (∑ᶠ t, if p t then G t else 0) = ∑ᶠ t : {t // p t}, G t.1 := by
    intro α p G
    rw [finsum_subtype_eq_finsum_cond]
    apply finsum_congr
    intro i
    by_cases hi : p i
    · rw [if_pos hi]
      exact (finsum_eq_single (fun _ : p i => G i) hi
        (fun x hx => absurd (Subsingleton.elim x hi) hx)).symm
    · rw [if_neg hi]
      have : IsEmpty (p i) := ⟨fun h => hi h⟩
      exact (finsum_of_isEmpty (fun _ : p i => G i)).symm
  have hprodite : ∀ {ι : Type} [Fintype ι] (P : ι → Prop) (T : ι → R),
      (∏ a, if P a then T a else 0) = if ∀ a, P a then ∏ a, T a else 0 := by
    intro ι _ P T
    by_cases h : ∀ a, P a
    · rw [if_pos h]
      exact Finset.prod_congr rfl (fun a _ => if_pos (h a))
    · rw [if_neg h]
      push_neg at h
      obtain ⟨a, ha⟩ := h
      exact Finset.prod_eq_zero (Finset.mem_univ a) (if_neg ha)
  have hbasefin : ∀ M : ℕ, {u : ℕ →₀ ℕ | Wdeg u ≤ M}.Finite := by
    intro M
    show {u : ℕ →₀ ℕ | u.sum (fun k n => (k + 1) * n) ≤ M}.Finite
    have hterm : ∀ (a : ℕ →₀ ℕ), a.sum (fun k n => (k + 1) * n) ≤ M → ∀ k : ℕ,
        a k ≠ 0 → (k + 1) * a k ≤ M := by
      intro a ha k hk
      refine le_trans ?_ ha
      exact Finset.single_le_sum (f := fun i => (i + 1) * a i)
        (fun i _ => Nat.zero_le _) (Finsupp.mem_support_iff.mpr hk)
    have hle : ∀ (a : ℕ →₀ ℕ), a.sum (fun k n => (k + 1) * n) ≤ M → ∀ k : ℕ,
        a k ≤ M := by
      intro a ha k
      by_cases hk : a k = 0
      · rw [hk]; exact Nat.zero_le _
      · have h2 : a k ≤ (k + 1) * a k := by
          calc a k = 1 * a k := (one_mul _).symm
            _ ≤ (k + 1) * a k := Nat.mul_le_mul_right _ (by omega)
        have ht := hterm a ha k hk
        omega
    have hzero : ∀ (a : ℕ →₀ ℕ), a.sum (fun k n => (k + 1) * n) ≤ M → ∀ k : ℕ,
        M ≤ k → a k = 0 := by
      intro a ha k hkM
      by_contra hne
      have h1 : k + 1 ≤ (k + 1) * a k := by
        calc k + 1 = (k + 1) * 1 := (mul_one _).symm
          _ ≤ (k + 1) * a k :=
            Nat.mul_le_mul_left _ (Nat.one_le_iff_ne_zero.mpr hne)
      have ht := hterm a ha k hne
      omega
    refine Set.Finite.of_finite_image
      (f := fun a (k : Fin M) =>
        (⟨min (a k.val) M, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ : Fin (M + 1))) ?_ ?_
    · exact Set.finite_univ.subset (Set.subset_univ _)
    · intro a ha b hb hab
      ext k
      by_cases hk : k < M
      · have hv := congrArg Fin.val (congrFun hab ⟨k, hk⟩)
        dsimp only at hv
        rw [Nat.min_eq_left (hle a ha k), Nat.min_eq_left (hle b hb k)] at hv
        exact hv
      · rw [hzero a ha k (by omega), hzero b hb k (by omega)]
  have hdegfin : {t | Deg t ≤ N}.Finite := by
    have hfinA : (Set.univ.pi fun _ : Fin r => {u : ℕ →₀ ℕ | Wdeg u ≤ N}).Finite :=
      Set.Finite.pi (fun _ => hbasefin N)
    have hfinB : (Set.univ.pi fun _ : Fin r => Set.Iic N).Finite :=
      Set.Finite.pi (fun _ => Set.finite_Iic N)
    have hfinC : (Set.univ.pi fun _ : Option (Fin r) => Set.Iic N).Finite :=
      Set.Finite.pi (fun _ => Set.finite_Iic N)
    have hfinS : ((Set.univ.pi fun _ : Fin r => {u : ℕ →₀ ℕ | Wdeg u ≤ N}) ×ˢ
        ((Set.univ.pi fun _ : Fin r => Set.Iic N) ×ˢ
          ((Set.univ.pi fun _ : Option (Fin r) => Set.Iic N) ×ˢ
            (Set.univ.pi fun _ : Fin r => Set.Iic N)))).Finite :=
      hfinA.prod (hfinB.prod (hfinC.prod hfinB))
    refine hfinS.subset (fun t ht => ?_)
    have ht' : (∑ a, Wdeg (t.1 a)) + (∑ a, (t.2.1 a + t.2.2.2 a)) +
        (∑ a : Option (Fin r), t.2.2.1 a) ≤ N := ht
    have hW : ∀ a, Wdeg (t.1 a) ≤ N := fun a =>
      le_trans (Finset.single_le_sum (f := fun a => Wdeg (t.1 a))
        (fun a _ => Nat.zero_le _) (Finset.mem_univ a)) (by omega)
    have hB : ∀ a, t.2.1 a + t.2.2.2 a ≤ N := fun a =>
      le_trans (Finset.single_le_sum (f := fun a => t.2.1 a + t.2.2.2 a)
        (fun a _ => Nat.zero_le _) (Finset.mem_univ a)) (by omega)
    have hS : ∀ i, t.2.2.1 i ≤ N := fun i =>
      le_trans (Finset.single_le_sum (f := fun i => t.2.2.1 i)
        (fun i _ => Nat.zero_le _) (Finset.mem_univ i)) (by omega)
    refine Set.mem_prod.mpr ⟨Set.mem_univ_pi.mpr hW, Set.mem_prod.mpr
      ⟨Set.mem_univ_pi.mpr (fun a => by have hBa := hB a; show t.2.1 a ≤ N; omega),
        Set.mem_prod.mpr ⟨Set.mem_univ_pi.mpr hS,
          Set.mem_univ_pi.mpr (fun a => by have hBa := hB a; show t.2.2.2 a ≤ N; omega)⟩⟩⟩
  have h1R : ∀ (f : PowerSeries R) (c : R) (n : ℕ),
      PowerSeries.coeff n (PowerSeries.subst (PowerSeries.C c * PowerSeries.X) f) =
        c ^ n * PowerSeries.coeff n f := by
    intro f c n
    have hsub : PowerSeries.HasSubst (PowerSeries.C c * PowerSeries.X) :=
      PowerSeries.HasSubst.of_constantCoeff_zero (by show PowerSeries.constantCoeff (PowerSeries.C c * PowerSeries.X) = 0; rw [map_mul, PowerSeries.constantCoeff_X, mul_zero])
    have hpow : ∀ d : ℕ, (PowerSeries.C c * PowerSeries.X) ^ d =
        PowerSeries.C (c ^ d) * PowerSeries.X ^ d := fun d => by
      rw [mul_pow, ← map_pow]
    rw [PowerSeries.coeff_subst' hsub f n,
      finsum_eq_single _ n (fun d hd => by
        rw [hpow d, PowerSeries.coeff_C_mul_X_pow, if_neg (fun h => hd h.symm),
          smul_zero]),
      hpow n, PowerSeries.coeff_C_mul_X_pow, if_pos rfl, smul_eq_mul, mul_comm]
  have h1Q : ∀ (f : PowerSeries ℚ) (c : R) (n : ℕ),
      PowerSeries.coeff n (PowerSeries.subst (PowerSeries.C c * PowerSeries.X) f) =
        algebraMap ℚ R (PowerSeries.coeff n f) * c ^ n := by
    intro f c n
    have hsub : PowerSeries.HasSubst (PowerSeries.C c * PowerSeries.X) :=
      PowerSeries.HasSubst.of_constantCoeff_zero (by show PowerSeries.constantCoeff (PowerSeries.C c * PowerSeries.X) = 0; rw [map_mul, PowerSeries.constantCoeff_X, mul_zero])
    have hpow : ∀ d : ℕ, (PowerSeries.C c * PowerSeries.X) ^ d =
        PowerSeries.C (c ^ d) * PowerSeries.X ^ d := fun d => by
      rw [mul_pow, ← map_pow]
    rw [PowerSeries.coeff_subst' hsub f n,
      finsum_eq_single _ n (fun d hd => by
        rw [hpow d, PowerSeries.coeff_C_mul_X_pow, if_neg (fun h => hd h.symm),
          smul_zero]),
      hpow n, PowerSeries.coeff_C_mul_X_pow, if_pos rfl, Algebra.smul_def]
  have hBinMap : ∀ (c : ℚ) (n : ℕ),
      PowerSeries.coeff n (PowerSeries.binomialSeries R c) =
        algebraMap ℚ R (PowerSeries.coeff n (PowerSeries.binomialSeries ℚ c)) := by
    intro c n
    simp [PowerSeries.binomialSeries_coeff, Algebra.smul_def]
  have h2 : ∀ (φ : PowerSeries R) (b : ℕ → R), PowerSeries.coeff 0 φ = 0 →
      (∀ k, PowerSeries.coeff (k + 1) φ = b k) → ∀ e,
      PowerSeries.coeff e (PowerSeries.subst φ (PowerSeries.exp R)) =
        ∑ᶠ u : ℕ →₀ ℕ, if Wdeg u = e then
          u.prod (fun k n => b k ^ n * algebraMap ℚ R ((n.factorial : ℚ)⁻¹)) else 0 := by
    intro φ b h0 hb e
    have hccφ : PowerSeries.constantCoeff φ = 0 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
      exact h0
    set P : PowerSeries R := ∑ k ∈ Finset.range e,
      PowerSeries.C (b k) * PowerSeries.X ^ (k + 1) with hP
    have hcoeffP : ∀ i, i ≤ e → PowerSeries.coeff i P = PowerSeries.coeff i φ := by
      intro i hi
      rcases i with _ | j
      · rw [h0, hP, map_sum]
        exact Finset.sum_eq_zero (fun k _ => by
          rw [PowerSeries.coeff_C_mul_X_pow, if_neg (by omega : ¬ (0 = k + 1))])
      · have hj : j ∈ Finset.range e := Finset.mem_range.mpr (by omega)
        rw [hb j, hP, map_sum, Finset.sum_eq_single j]
        · rw [PowerSeries.coeff_C_mul_X_pow, if_pos rfl]
        · intro k _ hk
          rw [PowerSeries.coeff_C_mul_X_pow, if_neg (by omega : ¬ (j + 1 = k + 1))]
        · intro hj'
          exact absurd hj hj'
    have hpow_le : ∀ d i, i ≤ e →
        PowerSeries.coeff i (φ ^ d) = PowerSeries.coeff i (P ^ d) := by
      intro d
      induction d with
      | zero =>
        intro i _
        simp
      | succ d ih =>
        intro i hi
        rw [pow_succ, pow_succ, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
        apply Finset.sum_congr rfl
        intro p hp
        have hp' := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
        rw [ih p.1 (by omega), hcoeffP p.2 (by omega)]
    have hexp : PowerSeries.coeff e (PowerSeries.subst φ (PowerSeries.exp R)) =
        ∑ d ∈ Finset.range (e + 1), algebraMap ℚ R (1 / ((d.factorial : ℚ))) *
          PowerSeries.coeff e (P ^ d) := by
      rw [PowerSeries.coeff_subst_eq_sum_range (PowerSeries.exp R) hccφ e]
      apply Finset.sum_congr rfl
      intro d _
      rw [PowerSeries.coeff_exp, hpow_le d e le_rfl, Algebra.smul_def]
      simp
    have hPd : ∀ d, PowerSeries.coeff e (P ^ d) =
        ∑ f ∈ Finset.piAntidiag (Finset.range e) d,
          (if (∑ k ∈ Finset.range e, (k + 1) * f k) = e then
            (((Nat.multinomial (Finset.range e) f : R)) *
              ∏ k ∈ Finset.range e, b k ^ f k) else 0) := by
      intro d
      rw [hP, Finset.sum_pow_eq_sum_piAntidiag, map_sum]
      apply Finset.sum_congr rfl
      intro f _
      have hprod : (∏ k ∈ Finset.range e,
            (PowerSeries.C (b k) * PowerSeries.X ^ (k + 1)) ^ (f k)) =
          PowerSeries.C (∏ k ∈ Finset.range e, b k ^ f k) *
            PowerSeries.X ^ (∑ k ∈ Finset.range e, (k + 1) * (f k)) := by
        calc (∏ k ∈ Finset.range e,
              (PowerSeries.C (b k) * PowerSeries.X ^ (k + 1)) ^ (f k))
            = ∏ k ∈ Finset.range e,
                (PowerSeries.C (b k ^ f k) * PowerSeries.X ^ ((k + 1) * (f k))) :=
              Finset.prod_congr rfl (fun k _ => by
                rw [mul_pow, ← map_pow, ← pow_mul])
          _ = (∏ k ∈ Finset.range e, PowerSeries.C (b k ^ f k)) *
                (∏ k ∈ Finset.range e, PowerSeries.X ^ ((k + 1) * (f k))) :=
              Finset.prod_mul_distrib
          _ = PowerSeries.C (∏ k ∈ Finset.range e, b k ^ f k) *
                PowerSeries.X ^ (∑ k ∈ Finset.range e, (k + 1) * (f k)) := by
              rw [← map_prod, Finset.prod_pow_eq_pow_sum]
      have hcast : ((Nat.multinomial (Finset.range e) f : PowerSeries R)) =
          PowerSeries.C ((Nat.multinomial (Finset.range e) f : R)) :=
        (map_natCast PowerSeries.C _).symm
      rw [hprod, hcast, ← mul_assoc, ← map_mul, PowerSeries.coeff_C_mul_X_pow]
      by_cases hW : (∑ k ∈ Finset.range e, (k + 1) * f k) = e
      · rw [if_pos hW, if_pos hW.symm]
      · rw [if_neg hW, if_neg (fun he => hW he.symm)]
    have halg : ∀ (d : ℕ) (f : ℕ → ℕ), f ∈ Finset.piAntidiag (Finset.range e) d →
        algebraMap ℚ R (1 / ((d.factorial : ℚ))) *
          (if (∑ k ∈ Finset.range e, (k + 1) * f k) = e then
            (((Nat.multinomial (Finset.range e) f : R)) *
              ∏ k ∈ Finset.range e, b k ^ f k) else 0) =
          if (∑ k ∈ Finset.range e, (k + 1) * f k) = e then
            ∏ k ∈ Finset.range e, (b k ^ f k *
              algebraMap ℚ R (((f k).factorial : ℚ)⁻¹)) else 0 := by
      intro d f hf
      by_cases hW : (∑ k ∈ Finset.range e, (k + 1) * f k) = e
      · rw [if_pos hW, if_pos hW]
        have hf1 : ((d.factorial : ℚ)) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
        have hf2 : (∏ k ∈ Finset.range e, ((f k).factorial : ℚ)) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr (fun k _ =>
            Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
        have hd : d = ∑ k ∈ Finset.range e, f k :=
          (Finset.mem_piAntidiag.mp hf).1.symm
        have hspecQ : ((∏ k ∈ Finset.range e, ((f k).factorial : ℚ)) *
            ((Nat.multinomial (Finset.range e) f : ℕ) : ℚ)) =
            (((∑ k ∈ Finset.range e, f k).factorial : ℕ) : ℚ) := by
          exact_mod_cast Nat.multinomial_spec (s := Finset.range e) (f := f)
        have hℚ : ((Nat.multinomial (Finset.range e) f : ℕ) : ℚ) =
            ((d.factorial : ℚ)) / ∏ k ∈ Finset.range e, ((f k).factorial : ℚ) := by
          rw [eq_div_iff hf2, mul_comm, hd]
          exact hspecQ
        have hcast : ((Nat.multinomial (Finset.range e) f : R)) =
            algebraMap ℚ R (((Nat.multinomial (Finset.range e) f : ℕ) : ℚ)) :=
          (map_natCast (algebraMap ℚ R) _).symm
        calc algebraMap ℚ R (1 / ((d.factorial : ℚ))) *
              (((Nat.multinomial (Finset.range e) f : R)) *
                ∏ k ∈ Finset.range e, b k ^ f k)
            = algebraMap ℚ R (1 / ((d.factorial : ℚ))) *
                algebraMap ℚ R (((Nat.multinomial (Finset.range e) f : ℕ) : ℚ)) *
                ∏ k ∈ Finset.range e, b k ^ f k := by
              rw [hcast, ← mul_assoc]
          _ = algebraMap ℚ R (∏ k ∈ Finset.range e, (((f k).factorial : ℚ)⁻¹)) *
                ∏ k ∈ Finset.range e, b k ^ f k := by
              rw [← map_mul, hℚ]
              congr 1
              rw [Finset.prod_inv_distrib]
              field_simp
          _ = ∏ k ∈ Finset.range e, (b k ^ f k *
                algebraMap ℚ R (((f k).factorial : ℚ)⁻¹)) := by
              rw [map_prod, Finset.prod_mul_distrib, mul_comm]
      · rw [if_neg hW, if_neg hW, mul_zero]
    set emb : (ℕ → ℕ) → (ℕ →₀ ℕ) :=
      fun f => ∑ k ∈ Finset.range e, Finsupp.single k (f k) with hemb
    have hemb_apply : ∀ f j, emb f j = if j ∈ Finset.range e then f j else 0 := by
      intro f j
      show (∑ k ∈ Finset.range e, Finsupp.single k (f k)) j = _
      rw [Finsupp.finsetSum_apply]
      by_cases hj : j ∈ Finset.range e
      · rw [if_pos hj, Finset.sum_eq_single j]
        · exact Finsupp.single_eq_same
        · intro k _ hk
          rw [Finsupp.single_apply, if_neg hk]
        · intro hj'
          exact absurd hj hj'
      · rw [if_neg hj]
        apply Finset.sum_eq_zero
        intro k hk
        rw [Finsupp.single_apply]
        split_ifs with hkj
        · subst hkj
          exact absurd hk hj
        · rfl
    have hemb_supp : ∀ f, (emb f).support ⊆ Finset.range e := by
      intro f k hk
      by_contra hkr
      replace hk : emb f k ≠ 0 := Finsupp.mem_support_iff.mp hk
      exact hk (by rw [hemb_apply, if_neg hkr])
    have hemb_W : ∀ f, Wdeg (emb f) =
        ∑ k ∈ Finset.range e, (k + 1) * (f k) := by
      intro f
      show (emb f).sum (fun k n => (k + 1) * n) = _
      rw [Finsupp.sum_of_support_subset _ (hemb_supp f) (fun k n => (k + 1) * n) (fun k _ => Nat.mul_zero _)]
      exact Finset.sum_congr rfl (fun k hk => by rw [hemb_apply, if_pos hk])
    have hemb_prod : ∀ f, (emb f).prod
          (fun k n => b k ^ n * algebraMap ℚ R ((n.factorial : ℚ)⁻¹)) =
        ∏ k ∈ Finset.range e, (b k ^ f k *
          algebraMap ℚ R (((f k).factorial : ℚ)⁻¹)) := by
      intro f
      rw [Finsupp.prod_of_support_subset _ (hemb_supp f) (fun k n => b k ^ n * algebraMap ℚ R ((n.factorial : ℚ)⁻¹)) (fun k _ => by simp)]
      exact Finset.prod_congr rfl (fun k hk => by rw [hemb_apply, if_pos hk])
    set T : Finset (ℕ →₀ ℕ) := (Finset.range (e + 1)).biUnion
      (fun d => (Finset.piAntidiag (Finset.range e) d).image emb) with hT
    have hRHS : (∑ᶠ u : ℕ →₀ ℕ, if Wdeg u = e then
          u.prod (fun k n => b k ^ n * algebraMap ℚ R ((n.factorial : ℚ)⁻¹)) else 0) =
        ∑ u ∈ T, (if Wdeg u = e then
          u.prod (fun k n => b k ^ n * algebraMap ℚ R ((n.factorial : ℚ)⁻¹)) else 0) := by
      apply finsum_eq_sum_of_support_subset
      intro u hu
      rw [Finset.mem_coe, hT, Finset.mem_biUnion]
      have hWu : Wdeg u = e := by
        by_contra hc
        exact hu (if_neg hc)
      have hsupp : u.support ⊆ Finset.range e := by
        intro k hk
        replace hk : u k ≠ 0 := Finsupp.mem_support_iff.mp hk
        by_contra hke
        rw [Finset.mem_range] at hke
        push_neg at hke
        have htermle : (k + 1) * (u k) ≤ Wdeg u :=
          Finset.single_le_sum (f := fun i => (i + 1) * u i)
            (fun i _ => Nat.zero_le _) (Finsupp.mem_support_iff.mpr hk)
        have h1 : k + 1 ≤ (k + 1) * (u k) := by
          calc k + 1 = (k + 1) * 1 := (mul_one _).symm
            _ ≤ (k + 1) * (u k) :=
              Nat.mul_le_mul_left _ (Nat.one_le_iff_ne_zero.mpr hk)
        omega
      have hdle : (∑ k ∈ Finset.range e, u k) ≤ e := by
        have h2 : (∑ k ∈ Finset.range e, (k + 1) * (u k)) = e := by
          calc (∑ k ∈ Finset.range e, (k + 1) * (u k))
              = u.sum (fun k n => (k + 1) * n) :=
                (Finsupp.sum_of_support_subset u hsupp (fun k n => (k + 1) * n) (fun k _ => Nat.mul_zero _)).symm
            _ = e := hWu
        have h1 : (∑ k ∈ Finset.range e, u k) ≤
            ∑ k ∈ Finset.range e, (k + 1) * (u k) :=
          Finset.sum_le_sum (fun k _ => by
            calc u k = 1 * (u k) := (one_mul _).symm
              _ ≤ (k + 1) * (u k) := Nat.mul_le_mul_right _ (by omega))
        omega
      refine ⟨∑ k ∈ Finset.range e, u k, Finset.mem_range.mpr (by omega), ?_⟩
      rw [Finset.mem_image]
      refine ⟨⇑u, Finset.mem_piAntidiag.mpr ⟨rfl, fun k hk =>
        hsupp (Finsupp.mem_support_iff.mpr hk)⟩, ?_⟩
      ext j
      rw [hemb_apply]
      by_cases hj : j ∈ Finset.range e
      · rw [if_pos hj]
      · rw [if_neg hj]
        by_contra hne
        exact hj (hsupp (Finsupp.mem_support_iff.mpr (fun h => hne h.symm)))
    have hTsum : (∑ u ∈ T, (if Wdeg u = e then
          u.prod (fun k n => b k ^ n * algebraMap ℚ R ((n.factorial : ℚ)⁻¹)) else 0)) =
        ∑ d ∈ Finset.range (e + 1),
          ∑ f ∈ Finset.piAntidiag (Finset.range e) d,
            (if (∑ k ∈ Finset.range e, (k + 1) * f k) = e then
              ∏ k ∈ Finset.range e, (b k ^ f k *
                algebraMap ℚ R (((f k).factorial : ℚ)⁻¹)) else 0) := by
      rw [hT, Finset.sum_biUnion]
      · apply Finset.sum_congr rfl
        intro d _
        rw [Finset.sum_image]
        · exact Finset.sum_congr rfl (fun f _ => by rw [hemb_W, hemb_prod])
        · intro f hf g hg hfg
          ext k
          have hkk := congrArg (fun u : ℕ →₀ ℕ => u k) hfg
          rw [hemb_apply, hemb_apply] at hkk
          by_cases hk : k ∈ Finset.range e
          · rw [if_pos hk, if_pos hk] at hkk
            exact hkk
          · have hf0 : f k = 0 := by
              by_contra hne
              exact hk ((Finset.mem_piAntidiag.mp hf).2 k hne)
            have hg0 : g k = 0 := by
              by_contra hne
              exact hk ((Finset.mem_piAntidiag.mp hg).2 k hne)
            rw [hf0, hg0]
      · intro d1 _ d2 _ hd
        refine Finset.disjoint_left.mpr (fun u hu1 hu2 => ?_)
        rw [Finset.mem_image] at hu1 hu2
        obtain ⟨f, hf, rfl⟩ := hu1
        obtain ⟨g, hg, hgg⟩ := hu2
        apply hd
        calc d1 = ∑ k ∈ Finset.range e, f k :=
              ((Finset.mem_piAntidiag.mp hf).1).symm
          _ = ∑ k ∈ Finset.range e, (emb f) k :=
              (Finset.sum_congr rfl (fun k hk => by
                rw [hemb_apply, if_pos hk])).symm
          _ = ∑ k ∈ Finset.range e, (emb g) k := by rw [← hgg]
          _ = ∑ k ∈ Finset.range e, g k :=
              Finset.sum_congr rfl (fun k hk => by
                rw [hemb_apply, if_pos hk])
          _ = d2 := (Finset.mem_piAntidiag.mp hg).1
    calc PowerSeries.coeff e (PowerSeries.subst φ (PowerSeries.exp R))
        = ∑ d ∈ Finset.range (e + 1), algebraMap ℚ R (1 / ((d.factorial : ℚ))) *
            PowerSeries.coeff e (P ^ d) := hexp
      _ = ∑ d ∈ Finset.range (e + 1),
            ∑ f ∈ Finset.piAntidiag (Finset.range e) d,
              (if (∑ k ∈ Finset.range e, (k + 1) * f k) = e then
                ∏ k ∈ Finset.range e, (b k ^ f k *
                  algebraMap ℚ R (((f k).factorial : ℚ)⁻¹)) else 0) := by
          apply Finset.sum_congr rfl
          intro d _
          rw [hPd d, Finset.mul_sum]
          exact Finset.sum_congr rfl (fun f hf => halg d f hf)
      _ = ∑ᶠ u : ℕ →₀ ℕ, if Wdeg u = e then
            u.prod (fun k n => b k ^ n * algebraMap ℚ R ((n.factorial : ℚ)⁻¹)) else 0 := by
          rw [← hTsum]
          exact hRHS.symm
  have hyy_some : ∀ a, yyF (some a) =
      PowerSeries.C (-(ε a)) * PowerSeries.X := by
    intro a
    have hw : rwgt (some a) = -1 := rfl
    have hr : rts (some a) = ε a := rfl
    have halg : algebraMap ℚ R (↑((-1 : ℚˣ)⁻¹) : ℚ) = -1 := by simp
    show PowerSeries.C (rts (some a)) * aInvF (some a) = _
    rw [hr, haInvF]
    dsimp only
    rw [hw, halg, ← mul_assoc, ← map_mul, show ε a * (-1) = -(ε a) from by ring]
  have haInv_some : ∀ a, aInvF (some a) =
      PowerSeries.C (-1) * PowerSeries.X := by
    intro a
    have hw : rwgt (some a) = -1 := rfl
    have halg : algebraMap ℚ R (↑((-1 : ℚˣ)⁻¹) : ℚ) = -1 := by simp
    rw [haInvF]
    dsimp only
    rw [hw, halg]
  have hLfcoeff : ∀ k, PowerSeries.coeff (k + 1) Lf =
      ((-1 : ℚ) ^ (k + 2)) / (((k + 1 : ℕ) : ℚ) * ((k + 2 : ℕ) : ℚ)) := by
    intro k
    rw [hLf, PowerSeries.coeff_mk, if_neg (by omega : ¬ (k + 1 = 0))]
  have hφcoeff : ∀ a k, PowerSeries.coeff (k + 1) (φF (some a)) = bf a k := by
    intro a k
    have hr : rts (some a) = ε a := rfl
    show PowerSeries.coeff (k + 1)
        (PowerSeries.C (-(rts (some a)) * ↑(z⁻¹ : Rˣ)) *
          PowerSeries.subst (yyF (some a)) Lf) = bf a k
    rw [hr, PowerSeries.coeff_C_mul, hyy_some, h1Q, hLfcoeff k, hbf]
    dsimp only
    ring
  have hφ0 : ∀ a, PowerSeries.coeff 0 (φF (some a)) = 0 := by
    intro a
    have hr : rts (some a) = ε a := rfl
    show PowerSeries.coeff 0
        (PowerSeries.C (-(rts (some a)) * ↑(z⁻¹ : Rˣ)) *
          PowerSeries.subst (yyF (some a)) Lf) = 0
    rw [hr, PowerSeries.coeff_C_mul, hyy_some, h1Q]
    simp [hLf]
  have hσsome : ∀ a, σF (some a) = PowerSeries.C (-(z : R)) * PowerSeries.X *
      PowerSeries.invOfUnit (1 + PowerSeries.C (-(ε a)) * PowerSeries.X) 1 := by
    intro a
    show PowerSeries.C (z : R) * aInvF (some a) *
        PowerSeries.invOfUnit (1 + yyF (some a)) 1 = _
    rw [haInv_some, hyy_some, ← mul_assoc, ← map_mul,
      show (z : R) * (-1) = -(z : R) from by ring]
  have hStirRoot : ∀ a (l : ℕ),
      PowerSeries.coeff l (PowerSeries.subst (σF (some a))
        bernoulliStirlingStationaryExpansion) =
        ∑ᶠ p : ℕ × ℕ, if p.1 + p.2 = l then
          algebraMap ℚ R (PowerSeries.coeff p.1 bernoulliStirlingStationaryExpansion) *
            (-(z : R)) ^ p.1 *
          (algebraMap ℚ R (PowerSeries.coeff p.2
              (PowerSeries.binomialSeries ℚ (-(p.1 : ℚ)))) *
            (-(ε a)) ^ p.2) else 0 := by
    intro a l
    have hccyy : PowerSeries.constantCoeff
        (PowerSeries.C (-(ε a)) * PowerSeries.X) = 0 := by
      rw [map_mul, PowerSeries.constantCoeff_X, mul_zero]
    have hsubyy : PowerSeries.HasSubst (PowerSeries.C (-(ε a)) * PowerSeries.X) :=
      PowerSeries.HasSubst.of_constantCoeff_zero hccyy
    have hτpow : ∀ s : ℕ,
        (PowerSeries.invOfUnit (1 + PowerSeries.C (-(ε a)) * PowerSeries.X) 1) ^ s =
          PowerSeries.subst (PowerSeries.C (-(ε a)) * PowerSeries.X)
            (PowerSeries.binomialSeries R (-(s : ℚ))) := by
      intro s
      have hcc1 : PowerSeries.constantCoeff
          (1 + PowerSeries.C (-(ε a)) * PowerSeries.X) = ((1 : Rˣ) : R) := by
        simp [hccyy]
      have hpow1 : (1 + PowerSeries.C (-(ε a)) * PowerSeries.X) ^ s *
          (PowerSeries.invOfUnit (1 + PowerSeries.C (-(ε a)) * PowerSeries.X) 1) ^ s = 1 := by
        rw [← mul_pow, PowerSeries.mul_invOfUnit _ _ hcc1, one_pow]
      have hpow2 : (1 + PowerSeries.C (-(ε a)) * PowerSeries.X) ^ s *
          PowerSeries.subst (PowerSeries.C (-(ε a)) * PowerSeries.X)
            (PowerSeries.binomialSeries R (-(s : ℚ))) = 1 := by
        calc (1 + PowerSeries.C (-(ε a)) * PowerSeries.X) ^ s *
              PowerSeries.subst (PowerSeries.C (-(ε a)) * PowerSeries.X)
                (PowerSeries.binomialSeries R (-(s : ℚ)))
            = PowerSeries.subst (PowerSeries.C (-(ε a)) * PowerSeries.X)
                (((1 + PowerSeries.X) ^ s) *
                  PowerSeries.binomialSeries R (-(s : ℚ))) := by
              rw [PowerSeries.subst_mul hsubyy,
                PowerSeries.subst_pow hsubyy, PowerSeries.subst_add hsubyy,
                PowerSeries.subst_one, PowerSeries.subst_X hsubyy]
          _ = PowerSeries.subst (PowerSeries.C (-(ε a)) * PowerSeries.X)
                (PowerSeries.binomialSeries R ((s : ℚ)) *
                  PowerSeries.binomialSeries R (-(s : ℚ))) := by
              rw [(PowerSeries.binomialSeries_nat (R := ℚ) (A := R) s).symm]
          _ = PowerSeries.subst (PowerSeries.C (-(ε a)) * PowerSeries.X)
                (PowerSeries.binomialSeries R (((s : ℚ)) + (-(s : ℚ)))) := by
              rw [← PowerSeries.binomialSeries_add]
          _ = 1 := by
              rw [show ((s : ℚ)) + (-(s : ℚ)) = 0 from by ring,
                PowerSeries.binomialSeries_zero, PowerSeries.subst_one]
      calc (PowerSeries.invOfUnit (1 + PowerSeries.C (-(ε a)) * PowerSeries.X) 1) ^ s
          = (PowerSeries.invOfUnit (1 + PowerSeries.C (-(ε a)) * PowerSeries.X) 1) ^ s *
              ((1 + PowerSeries.C (-(ε a)) * PowerSeries.X) ^ s *
                PowerSeries.subst (PowerSeries.C (-(ε a)) * PowerSeries.X)
                  (PowerSeries.binomialSeries R (-(s : ℚ)))) := by
            rw [hpow2, mul_one]
        _ = ((1 + PowerSeries.C (-(ε a)) * PowerSeries.X) ^ s *
              (PowerSeries.invOfUnit (1 + PowerSeries.C (-(ε a)) * PowerSeries.X) 1) ^ s) *
              PowerSeries.subst (PowerSeries.C (-(ε a)) * PowerSeries.X)
                (PowerSeries.binomialSeries R (-(s : ℚ))) := by ring
        _ = PowerSeries.subst (PowerSeries.C (-(ε a)) * PowerSeries.X)
              (PowerSeries.binomialSeries R (-(s : ℚ))) := by
            rw [hpow1, one_mul]
    have hsubσ : PowerSeries.HasSubst (PowerSeries.C (-(z : R)) * PowerSeries.X *
        PowerSeries.invOfUnit (1 + PowerSeries.C (-(ε a)) * PowerSeries.X) 1) :=
      PowerSeries.HasSubst.of_constantCoeff_zero (by
        show PowerSeries.constantCoeff (PowerSeries.C (-(z : R)) * PowerSeries.X *
          PowerSeries.invOfUnit (1 + PowerSeries.C (-(ε a)) * PowerSeries.X) 1) = 0
        rw [map_mul, map_mul, PowerSeries.constantCoeff_X, mul_zero, zero_mul])
    have hσpow : ∀ s : ℕ, (PowerSeries.C (-(z : R)) * PowerSeries.X *
        PowerSeries.invOfUnit (1 + PowerSeries.C (-(ε a)) * PowerSeries.X) 1) ^ s =
        PowerSeries.C ((-(z : R)) ^ s) * PowerSeries.X ^ s *
          (PowerSeries.invOfUnit (1 + PowerSeries.C (-(ε a)) * PowerSeries.X) 1) ^ s :=
      fun s => by rw [mul_pow, mul_pow, ← map_pow]
    have hcoeffτ : ∀ (s m : ℕ),
        PowerSeries.coeff m
            ((PowerSeries.invOfUnit (1 + PowerSeries.C (-(ε a)) * PowerSeries.X) 1) ^ s) =
          (-(ε a)) ^ m * algebraMap ℚ R (PowerSeries.coeff m
            (PowerSeries.binomialSeries ℚ (-(s : ℚ)))) := by
      intro s m
      rw [hτpow s, h1R, hBinMap]
    have hterm : ∀ s : ℕ,
        PowerSeries.coeff s bernoulliStirlingStationaryExpansion •
          PowerSeries.coeff l ((PowerSeries.C (-(z : R)) * PowerSeries.X *
            PowerSeries.invOfUnit (1 + PowerSeries.C (-(ε a)) * PowerSeries.X) 1) ^ s) =
          ∑ᶠ m : ℕ, if s + m = l then
            algebraMap ℚ R (PowerSeries.coeff s bernoulliStirlingStationaryExpansion) *
              (-(z : R)) ^ s *
            (algebraMap ℚ R (PowerSeries.coeff m
                (PowerSeries.binomialSeries ℚ (-(s : ℚ)))) *
              (-(ε a)) ^ m) else 0 := by
      intro s
      have hcs : PowerSeries.coeff l ((PowerSeries.C (-(z : R)) * PowerSeries.X *
          PowerSeries.invOfUnit (1 + PowerSeries.C (-(ε a)) * PowerSeries.X) 1) ^ s) =
          (-(z : R)) ^ s * (if s ≤ l then PowerSeries.coeff (l - s)
            ((PowerSeries.invOfUnit (1 + PowerSeries.C (-(ε a)) * PowerSeries.X) 1) ^ s)
            else 0) := by
        rw [hσpow s, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
      rw [hcs, finsum_eq_single _ (l - s) (fun m hm => by
        by_cases hsm : s + m = l
        · exact absurd (by omega : m = l - s) hm
        · rw [if_neg hsm])]
      by_cases hs : s ≤ l
      · rw [if_pos hs, if_pos (by omega : s + (l - s) = l), hcoeffτ s (l - s),
          Algebra.smul_def]
        ring
      · rw [if_neg hs, if_neg (by omega : ¬ (s + (l - s) = l)), mul_zero, smul_zero]
    have hsupp : (Function.support (fun p : ℕ × ℕ => if p.1 + p.2 = l then
        algebraMap ℚ R (PowerSeries.coeff p.1 bernoulliStirlingStationaryExpansion) *
          (-(z : R)) ^ p.1 *
        (algebraMap ℚ R (PowerSeries.coeff p.2
            (PowerSeries.binomialSeries ℚ (-(p.1 : ℚ)))) *
          (-(ε a)) ^ p.2) else 0)).Finite :=
      (Finset.range (l + 1) ×ˢ Finset.range (l + 1)).finite_toSet.subset (fun p hp => by
        have hpl : p.1 + p.2 = l := by
          by_contra hc
          exact hp (if_neg hc)
        rw [Finset.coe_product, Set.mem_prod]
        constructor
        · exact Finset.mem_range.mpr (by omega)
        · exact Finset.mem_range.mpr (by omega))
    rw [hσsome a, PowerSeries.coeff_subst' hsubσ bernoulliStirlingStationaryExpansion l,
      finsum_congr hterm,
      ← hG1 (fun p : ℕ × ℕ => if p.1 + p.2 = l then
        algebraMap ℚ R (PowerSeries.coeff p.1 bernoulliStirlingStationaryExpansion) *
          (-(z : R)) ^ p.1 *
        (algebraMap ℚ R (PowerSeries.coeff p.2
            (PowerSeries.binomialSeries ℚ (-(p.1 : ℚ)))) *
          (-(ε a)) ^ p.2) else 0) hsupp]
  have hStirNone : ∀ l,
      PowerSeries.coeff l (PowerSeries.subst (PowerSeries.C (z : R) * PowerSeries.X)
        bernoulliStirlingStationaryExpansion) =
        algebraMap ℚ R (PowerSeries.coeff l bernoulliStirlingStationaryExpansion) *
          (z : R) ^ l := by
    intro l
    rw [h1Q]
  have hBinRoot : ∀ a (l : ℕ),
      PowerSeries.coeff l (PowerSeries.subst (yyF (some a))
        (PowerSeries.binomialSeries R (-1 / 2 : ℚ))) =
        algebraMap ℚ R (PowerSeries.coeff l
          (PowerSeries.binomialSeries ℚ (-1 / 2 : ℚ))) * (-(ε a)) ^ l := by
    intro a l
    rw [hyy_some, h1R, hBinMap, mul_comm]
  have hExpRoot : ∀ a (e : ℕ),
      PowerSeries.coeff e (PowerSeries.subst (φF (some a)) (PowerSeries.exp R)) =
        ∑ᶠ u : ℕ →₀ ℕ, if Wdeg u = e then
          u.prod (fun k n => (bf a k) ^ n *
            algebraMap ℚ R ((n.factorial : ℚ)⁻¹)) else 0 := by
    intro a e
    exact h2 (φF (some a)) (bf a) (hφ0 a) (hφcoeff a) e
  have hFnone : FF none = PowerSeries.subst (PowerSeries.C (z : R) * PowerSeries.X)
      bernoulliStirlingStationaryExpansion := by
    have hr0 : rts none = 0 := rfl
    have hφnone : φF none = 0 := by
      show PowerSeries.C (-(rts none) * ↑(z⁻¹ : Rˣ)) *
          PowerSeries.subst (yyF none) Lf = 0
      rw [hr0]
      simp
    have hynone : yyF none = 0 := by
      show PowerSeries.C (rts none) * aInvF none = 0
      rw [hr0]
      simp
    have hainv : aInvF none = PowerSeries.X := by
      show PowerSeries.C (algebraMap ℚ R (↑((rwgt none)⁻¹) : ℚ)) * PowerSeries.X =
        PowerSeries.X
      have hw : rwgt none = 1 := rfl
      rw [hw]
      simp
    have hinv1 : PowerSeries.invOfUnit (1 : PowerSeries R) 1 = 1 := by
      have h1 : (1 : PowerSeries R) *
          PowerSeries.invOfUnit (1 : PowerSeries R) 1 = 1 :=
        PowerSeries.mul_invOfUnit 1 1 (by simp)
      simpa using h1
    have hσnone : σF none = PowerSeries.C (z : R) * PowerSeries.X := by
      show PowerSeries.C (z : R) * aInvF none *
          PowerSeries.invOfUnit (1 + yyF none) 1 = _
      rw [hainv, hynone, add_zero, hinv1, mul_one]
    show PowerSeries.subst (φF none) (PowerSeries.exp R) *
        PowerSeries.subst (yyF none) (PowerSeries.binomialSeries R (-1 / 2 : ℚ)) *
        PowerSeries.subst (σF none) bernoulliStirlingStationaryExpansion = _
    rw [hφnone, hynone, hσnone]
    simp [PowerSeries.subst_zero_eq_C_constantCoeff, PowerSeries.constantCoeff_exp,
      PowerSeries.binomialSeries_constantCoeff]
  have hNF : weightedStationaryNormalFactor rwgt rts z =
      PowerSeries.subst (PowerSeries.C (z : R) * PowerSeries.X)
        bernoulliStirlingStationaryExpansion * ∏ a, FF (some a) := by
    rw [weightedStationaryNormalFactor_eq, Fintype.prod_option]
    congr 1
  have hFa : ∀ a (l : ℕ), PowerSeries.coeff l (FF (some a)) =
      ∑ᶠ x : ((ℕ × ℕ) × (ℕ × ℕ) × (ℕ →₀ ℕ) × (ℕ × ℕ)),
        if (x.1.1 + x.1.2 = l ∧ x.2.1.1 + x.2.1.2 = x.1.1 ∧
            Wdeg x.2.2.1 = x.2.1.1 ∧ x.2.2.2.1 + x.2.2.2.2 = x.1.2) then
          RT a x else 0 := by
    intro a l
    set Eser : PowerSeries R :=
      PowerSeries.subst (φF (some a)) (PowerSeries.exp R) with hEser
    set Bser : PowerSeries R :=
      PowerSeries.subst (yyF (some a)) (PowerSeries.binomialSeries R (-1 / 2 : ℚ)) with hBser
    set Sser : PowerSeries R :=
      PowerSeries.subst (σF (some a)) bernoulliStirlingStationaryExpansion with hSser
    have hE : ∀ e, PowerSeries.coeff e Eser =
        ∑ᶠ u : ℕ →₀ ℕ, if Wdeg u = e then
          u.prod (fun k n => (bf a k) ^ n *
            algebraMap ℚ R ((n.factorial : ℚ)⁻¹)) else 0 := fun e => hExpRoot a e
    have hB : ∀ e, PowerSeries.coeff e Bser =
        algebraMap ℚ R (PowerSeries.coeff e
          (PowerSeries.binomialSeries ℚ (-1 / 2 : ℚ))) * (-(ε a)) ^ e :=
      fun e => hBinRoot a e
    have hS : ∀ e, PowerSeries.coeff e Sser =
        ∑ᶠ pr : ℕ × ℕ, if pr.1 + pr.2 = e then
          algebraMap ℚ R (PowerSeries.coeff pr.1 bernoulliStirlingStationaryExpansion) *
            (-(z : R)) ^ pr.1 *
          (algebraMap ℚ R (PowerSeries.coeff pr.2
              (PowerSeries.binomialSeries ℚ (-(pr.1 : ℚ)))) *
            (-(ε a)) ^ pr.2) else 0 := fun e => hStirRoot a e
    have hmulconst : ∀ {α : Type} (f : α → R) (c : R), (Function.support f).Finite →
        (∑ᶠ i, f i) * c = ∑ᶠ i, f i * c ∧ c * (∑ᶠ i, f i) = ∑ᶠ i, c * f i := by
      intro α f c hf
      constructor
      · rw [finsum_eq_sum_of_support_subset f
          (fun i hi => (Set.Finite.mem_toFinset hf).mpr hi), Finset.sum_mul,
          finsum_eq_sum_of_support_subset (fun i => f i * c)
            (fun i hi => (Set.Finite.mem_toFinset hf).mpr (left_ne_zero_of_mul hi))]
      · rw [finsum_eq_sum_of_support_subset f
          (fun i hi => (Set.Finite.mem_toFinset hf).mpr hi), Finset.mul_sum,
          finsum_eq_sum_of_support_subset (fun i => c * f i)
            (fun i hi => (Set.Finite.mem_toFinset hf).mpr (right_ne_zero_of_mul hi))]
    have hcollapse : ∀ (F : (ℕ × ℕ) → (ℕ × ℕ) → (ℕ →₀ ℕ) → (ℕ × ℕ) → R),
        (Function.support (fun x : ((ℕ × ℕ) × (ℕ × ℕ) × (ℕ →₀ ℕ) × (ℕ × ℕ)) =>
          F x.1 x.2.1 x.2.2.1 x.2.2.2)).Finite →
        (∑ᶠ x : ((ℕ × ℕ) × (ℕ × ℕ) × (ℕ →₀ ℕ) × (ℕ × ℕ)), F x.1 x.2.1 x.2.2.1 x.2.2.2) =
          ∑ᶠ p, ∑ᶠ q, ∑ᶠ u, ∑ᶠ pr, F p q u pr := by
      intro F hfin
      rw [hG1 _ hfin]
      apply finsum_congr
      intro p
      have hpre1 : Function.Injective (Prod.mk p :
          ((ℕ × ℕ) × ((ℕ →₀ ℕ) × (ℕ × ℕ))) →
            ((ℕ × ℕ) × (ℕ × ℕ) × (ℕ →₀ ℕ) × (ℕ × ℕ))) :=
        fun x y h => congrArg Prod.snd h
      have hsupp1 : (Function.support (fun x : ((ℕ × ℕ) × ((ℕ →₀ ℕ) × (ℕ × ℕ))) =>
          F p x.1 x.2.1 x.2.2)).Finite := by
        have heq : Function.support (fun x : ((ℕ × ℕ) × ((ℕ →₀ ℕ) × (ℕ × ℕ))) =>
            F p x.1 x.2.1 x.2.2) =
            (Prod.mk p) ⁻¹' (Function.support
              (fun x : ((ℕ × ℕ) × (ℕ × ℕ) × (ℕ →₀ ℕ) × (ℕ × ℕ)) =>
                F x.1 x.2.1 x.2.2.1 x.2.2.2)) := rfl
        rw [heq]
        exact hfin.preimage hpre1.injOn
      dsimp only
      rw [hG1 _ hsupp1]
      apply finsum_congr
      intro q
      have hpre2 : Function.Injective (Prod.mk q :
          ((ℕ →₀ ℕ) × (ℕ × ℕ)) → ((ℕ × ℕ) × ((ℕ →₀ ℕ) × (ℕ × ℕ)))) :=
        fun x y h => congrArg Prod.snd h
      have hsupp2 : (Function.support (fun x : ((ℕ →₀ ℕ) × (ℕ × ℕ)) =>
          F p q x.1 x.2)).Finite := by
        have heq : Function.support (fun x : ((ℕ →₀ ℕ) × (ℕ × ℕ)) =>
            F p q x.1 x.2) =
            (Prod.mk q) ⁻¹' (Function.support
              (fun x : ((ℕ × ℕ) × ((ℕ →₀ ℕ) × (ℕ × ℕ))) =>
                F p x.1 x.2.1 x.2.2)) := rfl
        rw [heq]
        exact hsupp1.preimage hpre2.injOn
      dsimp only
      rw [hG1 _ hsupp2]
    have hFFa : FF (some a) = Eser * Bser * Sser := rfl
    calc PowerSeries.coeff l (FF (some a))
        = PowerSeries.coeff l (Eser * Bser * Sser) := by rw [hFFa]
      _ = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal l,
            PowerSeries.coeff p.1 (Eser * Bser) * PowerSeries.coeff p.2 Sser :=
          PowerSeries.coeff_mul l _ _
      _ = ∑ᶠ p : ℕ × ℕ, (if p.1 + p.2 = l then
            PowerSeries.coeff p.1 (Eser * Bser) * PowerSeries.coeff p.2 Sser else 0) :=
          (hAntidiag _ l).symm
      _ = ∑ᶠ p : ℕ × ℕ, ∑ᶠ q : ℕ × ℕ, (if (p.1 + p.2 = l ∧ q.1 + q.2 = p.1) then
            (PowerSeries.coeff q.1 Eser * PowerSeries.coeff q.2 Bser) *
              PowerSeries.coeff p.2 Sser else 0) := by
          apply finsum_congr
          intro p
          by_cases hp : p.1 + p.2 = l
          · rw [if_pos hp]
            calc PowerSeries.coeff p.1 (Eser * Bser) * PowerSeries.coeff p.2 Sser
                = ∑ q ∈ Finset.HasAntidiagonal.antidiagonal p.1,
                    (PowerSeries.coeff q.1 Eser * PowerSeries.coeff q.2 Bser) *
                      PowerSeries.coeff p.2 Sser := by
                  rw [PowerSeries.coeff_mul, Finset.sum_mul]
              _ = ∑ᶠ q : ℕ × ℕ, (if q.1 + q.2 = p.1 then
                    (PowerSeries.coeff q.1 Eser * PowerSeries.coeff q.2 Bser) *
                      PowerSeries.coeff p.2 Sser else 0) := (hAntidiag _ _).symm
              _ = ∑ᶠ q : ℕ × ℕ, (if (p.1 + p.2 = l ∧ q.1 + q.2 = p.1) then
                    (PowerSeries.coeff q.1 Eser * PowerSeries.coeff q.2 Bser) *
                      PowerSeries.coeff p.2 Sser else 0) :=
                  finsum_congr (fun q => by
                    by_cases hq : q.1 + q.2 = p.1
                    · rw [if_pos hq, if_pos ⟨hp, hq⟩]
                    · rw [if_neg hq, if_neg (fun h => hq h.2)])
          · rw [if_neg hp]
            have hz : ∀ q : ℕ × ℕ, (if (p.1 + p.2 = l ∧ q.1 + q.2 = p.1) then
                (PowerSeries.coeff q.1 Eser * PowerSeries.coeff q.2 Bser) *
                  PowerSeries.coeff p.2 Sser else 0) = 0 :=
              fun q => if_neg (fun h => hp h.1)
            rw [finsum_congr hz]
            exact ((finsum_eq_sum_of_support_subset _ (s := ∅)
              (fun q hq => (hq rfl).elim)).trans Finset.sum_empty).symm
      _ = ∑ᶠ p : ℕ × ℕ, ∑ᶠ q : ℕ × ℕ, ∑ᶠ u : ℕ →₀ ℕ, ∑ᶠ pr : ℕ × ℕ,
            (if (p.1 + p.2 = l ∧ q.1 + q.2 = p.1 ∧ Wdeg u = q.1 ∧
                pr.1 + pr.2 = p.2) then
              (u.prod (fun k n => (bf a k) ^ n *
                  algebraMap ℚ R ((n.factorial : ℚ)⁻¹)) *
                (algebraMap ℚ R (PowerSeries.coeff q.2
                    (PowerSeries.binomialSeries ℚ (-1 / 2 : ℚ))) * (-(ε a)) ^ q.2) *
              ((algebraMap ℚ R (PowerSeries.coeff pr.1
                    bernoulliStirlingStationaryExpansion) * (-(z : R)) ^ pr.1) *
                (algebraMap ℚ R (PowerSeries.coeff pr.2
                    (PowerSeries.binomialSeries ℚ (-(pr.1 : ℚ)))) *
                  (-(ε a)) ^ pr.2))) else 0) := by
          apply finsum_congr
          intro p
          apply finsum_congr
          intro q
          by_cases hcond : p.1 + p.2 = l ∧ q.1 + q.2 = p.1
          · rw [if_pos hcond, hE q.1, hB q.2, hS p.2]
            have hFu : (Function.support (fun u : ℕ →₀ ℕ =>
                if Wdeg u = q.1 then
                  u.prod (fun k n => (bf a k) ^ n *
                    algebraMap ℚ R ((n.factorial : ℚ)⁻¹)) else 0)).Finite :=
              (hbasefin q.1).subset (fun u hu => by
                by_contra hc
                exact hu (if_neg (fun h => hc (le_of_eq h))))
            have hGpr : (Function.support (fun pr : ℕ × ℕ =>
                if pr.1 + pr.2 = p.2 then
                  (algebraMap ℚ R (PowerSeries.coeff pr.1
                      bernoulliStirlingStationaryExpansion) * (-(z : R)) ^ pr.1) *
                  (algebraMap ℚ R (PowerSeries.coeff pr.2
                      (PowerSeries.binomialSeries ℚ (-(pr.1 : ℚ)))) *
                    (-(ε a)) ^ pr.2) else 0)).Finite :=
              (Finset.range (p.2 + 1) ×ˢ Finset.range (p.2 + 1)).finite_toSet.subset
                (fun pr hpr => by
                  have hs : pr.1 + pr.2 = p.2 := by
                    by_contra hc
                    exact hpr (if_neg hc)
                  exact Finset.mem_coe.mpr (Finset.mem_product.mpr
                    ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩))
            have hprodFin : (Function.support (fun up : (ℕ →₀ ℕ) × (ℕ × ℕ) =>
                ((if Wdeg up.1 = q.1 then
                    up.1.prod (fun k n => (bf a k) ^ n *
                      algebraMap ℚ R ((n.factorial : ℚ)⁻¹)) else 0) *
                  (algebraMap ℚ R (PowerSeries.coeff q.2
                      (PowerSeries.binomialSeries ℚ (-1 / 2 : ℚ))) * (-(ε a)) ^ q.2)) *
                (if up.2.1 + up.2.2 = p.2 then
                  (algebraMap ℚ R (PowerSeries.coeff up.2.1
                      bernoulliStirlingStationaryExpansion) * (-(z : R)) ^ up.2.1) *
                  (algebraMap ℚ R (PowerSeries.coeff up.2.2
                      (PowerSeries.binomialSeries ℚ (-(up.2.1 : ℚ)))) *
                    (-(ε a)) ^ up.2.2) else 0))).Finite := by
              apply Set.Finite.subset
                ((hbasefin q.1).prod
                  (Finset.range (p.2 + 1) ×ˢ Finset.range (p.2 + 1)).finite_toSet)
              intro up hup
              have h1 : (if Wdeg up.1 = q.1 then
                  up.1.prod (fun k n => (bf a k) ^ n *
                    algebraMap ℚ R ((n.factorial : ℚ)⁻¹)) else 0) ≠ 0 :=
                left_ne_zero_of_mul (left_ne_zero_of_mul hup)
              have h2 : (if up.2.1 + up.2.2 = p.2 then
                  (algebraMap ℚ R (PowerSeries.coeff up.2.1
                      bernoulliStirlingStationaryExpansion) * (-(z : R)) ^ up.2.1) *
                  (algebraMap ℚ R (PowerSeries.coeff up.2.2
                      (PowerSeries.binomialSeries ℚ (-(up.2.1 : ℚ)))) *
                    (-(ε a)) ^ up.2.2) else 0) ≠ 0 := right_ne_zero_of_mul hup
              have hWu : Wdeg up.1 = q.1 := by
                by_contra hc
                exact h1 (if_neg hc)
              have hpr : up.2.1 + up.2.2 = p.2 := by
                by_contra hc
                exact h2 (if_neg hc)
              exact Set.mem_prod.mpr ⟨le_of_eq hWu, Finset.mem_coe.mpr
                (Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
                  Finset.mem_range.mpr (by omega)⟩)⟩
            have hFuBin : (Function.support (fun u : ℕ →₀ ℕ =>
                (if Wdeg u = q.1 then
                  u.prod (fun k n => (bf a k) ^ n *
                    algebraMap ℚ R ((n.factorial : ℚ)⁻¹)) else 0) *
                (algebraMap ℚ R (PowerSeries.coeff q.2
                    (PowerSeries.binomialSeries ℚ (-1 / 2 : ℚ))) *
                  (-(ε a)) ^ q.2))).Finite :=
              hFu.subset (fun u hu => left_ne_zero_of_mul hu)
            calc ((∑ᶠ u : ℕ →₀ ℕ, (if Wdeg u = q.1 then
                    u.prod (fun k n => (bf a k) ^ n *
                      algebraMap ℚ R ((n.factorial : ℚ)⁻¹)) else 0)) *
                  (algebraMap ℚ R (PowerSeries.coeff q.2
                      (PowerSeries.binomialSeries ℚ (-1 / 2 : ℚ))) *
                    (-(ε a)) ^ q.2)) *
                  (∑ᶠ pr : ℕ × ℕ, (if pr.1 + pr.2 = p.2 then
                    (algebraMap ℚ R (PowerSeries.coeff pr.1
                        bernoulliStirlingStationaryExpansion) * (-(z : R)) ^ pr.1) *
                    (algebraMap ℚ R (PowerSeries.coeff pr.2
                        (PowerSeries.binomialSeries ℚ (-(pr.1 : ℚ)))) *
                      (-(ε a)) ^ pr.2) else 0))
                = (∑ᶠ u : ℕ →₀ ℕ, ((if Wdeg u = q.1 then
                      u.prod (fun k n => (bf a k) ^ n *
                        algebraMap ℚ R ((n.factorial : ℚ)⁻¹)) else 0) *
                    (algebraMap ℚ R (PowerSeries.coeff q.2
                        (PowerSeries.binomialSeries ℚ (-1 / 2 : ℚ))) *
                      (-(ε a)) ^ q.2))) *
                  (∑ᶠ pr : ℕ × ℕ, (if pr.1 + pr.2 = p.2 then
                    (algebraMap ℚ R (PowerSeries.coeff pr.1
                        bernoulliStirlingStationaryExpansion) * (-(z : R)) ^ pr.1) *
                    (algebraMap ℚ R (PowerSeries.coeff pr.2
                        (PowerSeries.binomialSeries ℚ (-(pr.1 : ℚ)))) *
                      (-(ε a)) ^ pr.2) else 0)) := by
                  rw [(hmulconst _ _ hFu).1]
              _ = ∑ᶠ up : (ℕ →₀ ℕ) × (ℕ × ℕ),
                    (((if Wdeg up.1 = q.1 then
                        up.1.prod (fun k n => (bf a k) ^ n *
                          algebraMap ℚ R ((n.factorial : ℚ)⁻¹)) else 0) *
                      (algebraMap ℚ R (PowerSeries.coeff q.2
                          (PowerSeries.binomialSeries ℚ (-1 / 2 : ℚ))) *
                        (-(ε a)) ^ q.2)) *
                    (if up.2.1 + up.2.2 = p.2 then
                      (algebraMap ℚ R (PowerSeries.coeff up.2.1
                          bernoulliStirlingStationaryExpansion) *
                        (-(z : R)) ^ up.2.1) *
                      (algebraMap ℚ R (PowerSeries.coeff up.2.2
                          (PowerSeries.binomialSeries ℚ (-(up.2.1 : ℚ)))) *
                        (-(ε a)) ^ up.2.2) else 0)) :=
                  hGmul _ _ hFuBin hGpr
              _ = ∑ᶠ u : ℕ →₀ ℕ, ∑ᶠ pr : ℕ × ℕ,
                    (((if Wdeg u = q.1 then
                        u.prod (fun k n => (bf a k) ^ n *
                          algebraMap ℚ R ((n.factorial : ℚ)⁻¹)) else 0) *
                      (algebraMap ℚ R (PowerSeries.coeff q.2
                          (PowerSeries.binomialSeries ℚ (-1 / 2 : ℚ))) *
                        (-(ε a)) ^ q.2)) *
                    (if pr.1 + pr.2 = p.2 then
                      (algebraMap ℚ R (PowerSeries.coeff pr.1
                          bernoulliStirlingStationaryExpansion) *
                        (-(z : R)) ^ pr.1) *
                      (algebraMap ℚ R (PowerSeries.coeff pr.2
                          (PowerSeries.binomialSeries ℚ (-(pr.1 : ℚ)))) *
                        (-(ε a)) ^ pr.2) else 0)) :=
                  hG1 _ hprodFin
              _ = ∑ᶠ u : ℕ →₀ ℕ, ∑ᶠ pr : ℕ × ℕ,
                    (if (p.1 + p.2 = l ∧ q.1 + q.2 = p.1 ∧ Wdeg u = q.1 ∧
                        pr.1 + pr.2 = p.2) then
                      (u.prod (fun k n => (bf a k) ^ n *
                          algebraMap ℚ R ((n.factorial : ℚ)⁻¹)) *
                        (algebraMap ℚ R (PowerSeries.coeff q.2
                            (PowerSeries.binomialSeries ℚ (-1 / 2 : ℚ))) *
                          (-(ε a)) ^ q.2) *
                      ((algebraMap ℚ R (PowerSeries.coeff pr.1
                            bernoulliStirlingStationaryExpansion) *
                          (-(z : R)) ^ pr.1) *
                        (algebraMap ℚ R (PowerSeries.coeff pr.2
                            (PowerSeries.binomialSeries ℚ (-(pr.1 : ℚ)))) *
                          (-(ε a)) ^ pr.2))) else 0) := by
                  apply finsum_congr
                  intro u
                  apply finsum_congr
                  intro pr
                  by_cases hWu : Wdeg u = q.1 <;> by_cases hpr : pr.1 + pr.2 = p.2
                  · rw [if_pos hWu, if_pos hpr, if_pos ⟨hcond.1, hcond.2, hWu, hpr⟩]
                  · rw [if_pos hWu, if_neg hpr, if_neg (fun h : (p.1 + p.2 = l ∧ q.1 + q.2 = p.1 ∧ Wdeg u = q.1 ∧ pr.1 + pr.2 = p.2) => hpr h.2.2.2), mul_zero]
                  · rw [if_neg hWu, if_neg (fun h : (p.1 + p.2 = l ∧ q.1 + q.2 = p.1 ∧ Wdeg u = q.1 ∧ pr.1 + pr.2 = p.2) => hWu h.2.2.1), zero_mul, zero_mul]
                  · rw [if_neg hWu, if_neg (fun h : (p.1 + p.2 = l ∧ q.1 + q.2 = p.1 ∧ Wdeg u = q.1 ∧ pr.1 + pr.2 = p.2) => hWu h.2.2.1), zero_mul, zero_mul]
          · rw [if_neg hcond]
            have hz : ∀ (u : ℕ →₀ ℕ) (pr : ℕ × ℕ),
                (if (p.1 + p.2 = l ∧ q.1 + q.2 = p.1 ∧ Wdeg u = q.1 ∧
                    pr.1 + pr.2 = p.2) then
                  (u.prod (fun k n => (bf a k) ^ n *
                      algebraMap ℚ R ((n.factorial : ℚ)⁻¹)) *
                    (algebraMap ℚ R (PowerSeries.coeff q.2
                        (PowerSeries.binomialSeries ℚ (-1 / 2 : ℚ))) *
                      (-(ε a)) ^ q.2) *
                  ((algebraMap ℚ R (PowerSeries.coeff pr.1
                        bernoulliStirlingStationaryExpansion) * (-(z : R)) ^ pr.1) *
                    (algebraMap ℚ R (PowerSeries.coeff pr.2
                        (PowerSeries.binomialSeries ℚ (-(pr.1 : ℚ)))) *
                      (-(ε a)) ^ pr.2))) else 0) = 0 :=
              fun u pr => if_neg (fun h => hcond ⟨h.1, h.2.1⟩)
            rw [finsum_congr (fun u => finsum_congr (fun pr => hz u pr))]
            have hz2 : ∀ u : ℕ →₀ ℕ, (∑ᶠ pr : ℕ × ℕ, (0 : R)) = 0 := fun u =>
              (finsum_eq_sum_of_support_subset _ (s := ∅)
                (fun pr hpr => (hpr rfl).elim)).trans Finset.sum_empty
            rw [finsum_congr hz2]
            exact ((finsum_eq_sum_of_support_subset _ (s := ∅)
              (fun u hu => (hu rfl).elim)).trans Finset.sum_empty).symm
      _ = ∑ᶠ x : ((ℕ × ℕ) × (ℕ × ℕ) × (ℕ →₀ ℕ) × (ℕ × ℕ)),
            (if (x.1.1 + x.1.2 = l ∧ x.2.1.1 + x.2.1.2 = x.1.1 ∧
                Wdeg x.2.2.1 = x.2.1.1 ∧ x.2.2.2.1 + x.2.2.2.2 = x.1.2) then
              (x.2.2.1.prod (fun k n => (bf a k) ^ n *
                  algebraMap ℚ R ((n.factorial : ℚ)⁻¹)) *
                (algebraMap ℚ R (PowerSeries.coeff x.2.1.2
                    (PowerSeries.binomialSeries ℚ (-1 / 2 : ℚ))) *
                  (-(ε a)) ^ x.2.1.2) *
              ((algebraMap ℚ R (PowerSeries.coeff x.2.2.2.1
                    bernoulliStirlingStationaryExpansion) * (-(z : R)) ^ x.2.2.2.1) *
                (algebraMap ℚ R (PowerSeries.coeff x.2.2.2.2
                    (PowerSeries.binomialSeries ℚ (-(x.2.2.2.1 : ℚ)))) *
                  (-(ε a)) ^ x.2.2.2.2))) else 0) := by
          have hsuppF : (Function.support (fun x : ((ℕ × ℕ) × (ℕ × ℕ) × (ℕ →₀ ℕ) × (ℕ × ℕ)) =>
              (if (x.1.1 + x.1.2 = l ∧ x.2.1.1 + x.2.1.2 = x.1.1 ∧
                  Wdeg x.2.2.1 = x.2.1.1 ∧ x.2.2.2.1 + x.2.2.2.2 = x.1.2) then
                (x.2.2.1.prod (fun k n => (bf a k) ^ n *
                    algebraMap ℚ R ((n.factorial : ℚ)⁻¹)) *
                  (algebraMap ℚ R (PowerSeries.coeff x.2.1.2
                      (PowerSeries.binomialSeries ℚ (-1 / 2 : ℚ))) *
                    (-(ε a)) ^ x.2.1.2) *
                ((algebraMap ℚ R (PowerSeries.coeff x.2.2.2.1
                      bernoulliStirlingStationaryExpansion) * (-(z : R)) ^ x.2.2.2.1) *
                  (algebraMap ℚ R (PowerSeries.coeff x.2.2.2.2
                      (PowerSeries.binomialSeries ℚ (-(x.2.2.2.1 : ℚ)))) *
                    (-(ε a)) ^ x.2.2.2.2))) else 0))).Finite := by
            refine Set.Finite.subset (s := ↑(Finset.range (l + 1) ×ˢ Finset.range (l + 1)) ×ˢ
              (↑(Finset.range (l + 1) ×ˢ Finset.range (l + 1)) ×ˢ
                ({u : ℕ →₀ ℕ | Wdeg u ≤ l} ×ˢ
                  ↑(Finset.range (l + 1) ×ˢ Finset.range (l + 1))))) ?_ ?_
            · exact ((Finset.range (l + 1) ×ˢ Finset.range (l + 1)).finite_toSet).prod
                (((Finset.range (l + 1) ×ˢ Finset.range (l + 1)).finite_toSet).prod
                  ((hbasefin l).prod
                    (Finset.range (l + 1) ×ˢ Finset.range (l + 1)).finite_toSet))
            · intro x hx
              have hcond : x.1.1 + x.1.2 = l ∧ x.2.1.1 + x.2.1.2 = x.1.1 ∧
                  Wdeg x.2.2.1 = x.2.1.1 ∧ x.2.2.2.1 + x.2.2.2.2 = x.1.2 := by
                by_contra hc
                exact hx (if_neg hc)
              obtain ⟨h1, h2, h3, h4⟩ := hcond
              refine Set.mem_prod.mpr ⟨Finset.mem_coe.mpr (Finset.mem_product.mpr
                ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩),
                Set.mem_prod.mpr ⟨Finset.mem_coe.mpr (Finset.mem_product.mpr
                  ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩),
                  Set.mem_prod.mpr ⟨by show Wdeg x.2.2.1 ≤ l; omega, Finset.mem_coe.mpr (Finset.mem_product.mpr
                    ⟨Finset.mem_range.mpr (by omega),
                      Finset.mem_range.mpr (by omega)⟩)⟩⟩⟩
          exact (hcollapse _ hsuppF).symm
      _ = ∑ᶠ x : ((ℕ × ℕ) × (ℕ × ℕ) × (ℕ →₀ ℕ) × (ℕ × ℕ)),
            (if (x.1.1 + x.1.2 = l ∧ x.2.1.1 + x.2.1.2 = x.1.1 ∧
                Wdeg x.2.2.1 = x.2.1.1 ∧ x.2.2.2.1 + x.2.2.2.2 = x.1.2) then
              RT a x else 0) := by
          apply finsum_congr
          intro x
          by_cases hcond : (x.1.1 + x.1.2 = l ∧ x.2.1.1 + x.2.1.2 = x.1.1 ∧
              Wdeg x.2.2.1 = x.2.1.1 ∧ x.2.2.2.1 + x.2.2.2.2 = x.1.2)
          · rw [if_pos hcond, if_pos hcond, hRT]
            dsimp only []
            ring
          · rw [if_neg hcond, if_neg hcond]
  have hdegOfConds : ∀ y, Conds y → Deg (forget y) = N := by
    intro y hy
    have hN : y.1.1 + y.1.2 = N := hy.1
    have hsuml : (∑ a, y.2.1 a) = y.1.2 := hy.2.1
    have hper : ∀ a, ((y.2.2 a).1.1 + (y.2.2 a).1.2 = y.2.1 a ∧
        (y.2.2 a).2.1.1 + (y.2.2 a).2.1.2 = (y.2.2 a).1.1 ∧
        Wdeg (y.2.2 a).2.2.1 = (y.2.2 a).2.1.1 ∧
        (y.2.2 a).2.2.2.1 + (y.2.2 a).2.2.2.2 = (y.2.2 a).1.2) := hy.2.2
    have hDegEq : Deg (forget y) =
        (∑ a, Wdeg ((y.2.2 a).2.2.1)) +
          (∑ a, ((y.2.2 a).2.1.2 + (y.2.2 a).2.2.2.2)) +
          (y.1.1 + (∑ a, (y.2.2 a).2.2.2.1)) := by
      show (∑ a, Wdeg ((forget y).1 a)) +
          (∑ a, ((forget y).2.1 a + (forget y).2.2.2 a)) +
          (∑ a : Option (Fin r), (forget y).2.2.1 a) = _
      rw [Fintype.sum_option]
      rfl
    rw [hDegEq]
    have hper_a : ∀ a, Wdeg ((y.2.2 a).2.2.1) +
        ((y.2.2 a).2.1.2 + (y.2.2 a).2.2.2.2) + (y.2.2 a).2.2.2.1 = y.2.1 a := by
      intro a
      obtain ⟨c1, c2, c3, c4⟩ := hper a
      omega
    have hsum : (∑ a, Wdeg ((y.2.2 a).2.2.1)) +
        (∑ a, ((y.2.2 a).2.1.2 + (y.2.2 a).2.2.2.2)) +
        (∑ a, (y.2.2 a).2.2.2.1) = y.1.2 := by
      rw [← hsuml, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun a _ => hper_a a)
    omega
  set xOf : ((Fin r → ℕ →₀ ℕ) × (Fin r → ℕ) × (Option (Fin r) → ℕ) × (Fin r → ℕ)) →
      Fin r → ((ℕ × ℕ) × (ℕ × ℕ) × (ℕ →₀ ℕ) × (ℕ × ℕ)) :=
    fun t a => ((Wdeg (t.1 a) + t.2.1 a, t.2.2.1 (some a) + t.2.2.2 a),
      (Wdeg (t.1 a), t.2.1 a), t.1 a, (t.2.2.1 (some a), t.2.2.2 a)) with hxOf
  set yOf : ((Fin r → ℕ →₀ ℕ) × (Fin r → ℕ) × (Option (Fin r) → ℕ) × (Fin r → ℕ)) →
      ((ℕ × ℕ) × (Fin r →₀ ℕ) ×
        (Fin r → ((ℕ × ℕ) × (ℕ × ℕ) × (ℕ →₀ ℕ) × (ℕ × ℕ)))) :=
    fun t => ((t.2.2.1 none,
        ∑ a, (Wdeg (t.1 a) + t.2.1 a + t.2.2.1 (some a) + t.2.2.2 a)),
      Finsupp.ofSupportFinite
        (fun a => Wdeg (t.1 a) + t.2.1 a + t.2.2.1 (some a) + t.2.2.2 a)
        (Set.finite_univ.subset (Set.subset_univ _)), xOf t) with hyOf
  let hE : {t // Deg t = N} ≃ {y // Conds y} := by
    refine ⟨fun ty => ⟨yOf ty.1, ?_⟩, fun y => ⟨forget y.1, ?_⟩, ?_, ?_⟩
    · have ht : (∑ a, Wdeg (ty.1.1 a)) + (∑ a, (ty.1.2.1 a + ty.1.2.2.2 a)) +
          (∑ a : Option (Fin r), ty.1.2.2.1 a) = N := ty.2
      have e3 : ∀ a, (yOf ty.1).2.1 a =
          Wdeg (ty.1.1 a) + ty.1.2.1 a + ty.1.2.2.1 (some a) + ty.1.2.2.2 a :=
        fun a => rfl
      refine ⟨?_, ?_, ?_⟩
      · show ty.1.2.2.1 none +
            (∑ a, (Wdeg (ty.1.1 a) + ty.1.2.1 a + ty.1.2.2.1 (some a) +
              ty.1.2.2.2 a)) = N
        rw [Fintype.sum_option] at ht
        rw [Finset.sum_add_distrib] at ht
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
        omega
      · show (∑ a, (yOf ty.1).2.1 a) =
            ∑ a, (Wdeg (ty.1.1 a) + ty.1.2.1 a + ty.1.2.2.1 (some a) +
              ty.1.2.2.2 a)
        exact Finset.sum_congr rfl (fun a _ => e3 a)
      · intro a
        show ((Wdeg (ty.1.1 a) + ty.1.2.1 a) + (ty.1.2.2.1 (some a) + ty.1.2.2.2 a) =
            (yOf ty.1).2.1 a ∧
          (Wdeg (ty.1.1 a) + ty.1.2.1 a = Wdeg (ty.1.1 a) + ty.1.2.1 a) ∧
          (Wdeg (ty.1.1 a) = Wdeg (ty.1.1 a)) ∧
          (ty.1.2.2.1 (some a) + ty.1.2.2.2 a =
            ty.1.2.2.1 (some a) + ty.1.2.2.2 a))
        rw [e3 a]
        exact ⟨by ring, rfl, rfl, rfl⟩
    · exact hdegOfConds y.1 y.2
    · intro ty
      apply Subtype.ext
      show forget (yOf ty.1) = ty.1
      refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
      · funext a
        rfl
      · funext a
        rfl
      · funext i
        cases i <;> rfl
      · funext a
        rfl
    · intro y
      apply Subtype.ext
      show yOf (forget y.1) = y.1
      have hsuml : (∑ a, y.1.2.1 a) = y.1.1.2 := y.2.2.1
      have hper : ∀ a, ((y.1.2.2 a).1.1 + (y.1.2.2 a).1.2 = y.1.2.1 a ∧
          (y.1.2.2 a).2.1.1 + (y.1.2.2 a).2.1.2 = (y.1.2.2 a).1.1 ∧
          Wdeg (y.1.2.2 a).2.2.1 = (y.1.2.2 a).2.1.1 ∧
          (y.1.2.2 a).2.2.2.1 + (y.1.2.2 a).2.2.2.2 = (y.1.2.2 a).1.2) := y.2.2.2
      refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
      · rfl
      · show (∑ a, (Wdeg ((y.1.2.2 a).2.2.1) + (y.1.2.2 a).2.1.2 +
            (y.1.2.2 a).2.2.2.1 + (y.1.2.2 a).2.2.2.2)) = y.1.1.2
        rw [← hsuml]
        exact Finset.sum_congr rfl (fun a _ => by
          obtain ⟨c1, c2, c3, c4⟩ := hper a
          omega)
      · ext a
        show Wdeg ((y.1.2.2 a).2.2.1) + (y.1.2.2 a).2.1.2 + (y.1.2.2 a).2.2.2.1 +
            (y.1.2.2 a).2.2.2.2 = y.1.2.1 a
        obtain ⟨c1, c2, c3, c4⟩ := hper a
        omega
      · funext a
        obtain ⟨c1, c2, c3, c4⟩ := hper a
        refine Prod.ext (Prod.ext ?_ ?_)
          (Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ (Prod.ext ?_ ?_)))
        · show Wdeg ((y.1.2.2 a).2.2.1) + (y.1.2.2 a).2.1.2 = (y.1.2.2 a).1.1
          omega
        · show (y.1.2.2 a).2.2.2.1 + (y.1.2.2 a).2.2.2.2 = (y.1.2.2 a).1.2
          omega
        · show Wdeg ((y.1.2.2 a).2.2.1) = (y.1.2.2 a).2.1.1
          omega
        · rfl
        · rfl
        · rfl
        · rfl
  have hcollapse3 : ∀ (F : (ℕ × ℕ) → (Fin r →₀ ℕ) →
        (Fin r → ((ℕ × ℕ) × (ℕ × ℕ) × (ℕ →₀ ℕ) × (ℕ × ℕ))) → R),
      (Function.support (fun y : ((ℕ × ℕ) × (Fin r →₀ ℕ) ×
          (Fin r → ((ℕ × ℕ) × (ℕ × ℕ) × (ℕ →₀ ℕ) × (ℕ × ℕ)))) =>
        F y.1 y.2.1 y.2.2)).Finite →
      (∑ᶠ y : ((ℕ × ℕ) × (Fin r →₀ ℕ) ×
          (Fin r → ((ℕ × ℕ) × (ℕ × ℕ) × (ℕ →₀ ℕ) × (ℕ × ℕ)))), F y.1 y.2.1 y.2.2) =
        ∑ᶠ pq, ∑ᶠ l, ∑ᶠ xf, F pq l xf := by
    intro F hfin
    rw [hG1 _ hfin]
    apply finsum_congr
    intro pq
    have hpre1 : Function.Injective (Prod.mk pq :
        ((Fin r →₀ ℕ) × (Fin r → ((ℕ × ℕ) × (ℕ × ℕ) × (ℕ →₀ ℕ) × (ℕ × ℕ)))) →
          ((ℕ × ℕ) × (Fin r →₀ ℕ) ×
            (Fin r → ((ℕ × ℕ) × (ℕ × ℕ) × (ℕ →₀ ℕ) × (ℕ × ℕ))))) :=
      fun x y h => congrArg Prod.snd h
    have hsupp1 : (Function.support (fun x : ((Fin r →₀ ℕ) ×
        (Fin r → ((ℕ × ℕ) × (ℕ × ℕ) × (ℕ →₀ ℕ) × (ℕ × ℕ)))) =>
        F pq x.1 x.2)).Finite := by
      have heq : Function.support (fun x : ((Fin r →₀ ℕ) ×
          (Fin r → ((ℕ × ℕ) × (ℕ × ℕ) × (ℕ →₀ ℕ) × (ℕ × ℕ)))) =>
          F pq x.1 x.2) =
          (Prod.mk pq) ⁻¹' (Function.support (fun y : ((ℕ × ℕ) × (Fin r →₀ ℕ) ×
            (Fin r → ((ℕ × ℕ) × (ℕ × ℕ) × (ℕ →₀ ℕ) × (ℕ × ℕ)))) =>
            F y.1 y.2.1 y.2.2)) := rfl
      rw [heq]
      exact hfin.preimage hpre1.injOn
    dsimp only
    rw [hG1 _ hsupp1]
  have hBigFin : {y | Conds y}.Finite := by
    refine Set.Finite.of_finite_image (f := forget) ?_ ?_
    · exact hdegfin.subset (fun t ht => by
        obtain ⟨y, hy, rfl⟩ := ht
        show Deg (forget y) ≤ N
        exact le_of_eq (hdegOfConds y hy))
    · intro y1 hy1 y2 hy2 hfg
      have h1 : y1.1.1 = y2.1.1 := congrFun (congrArg (fun t => t.2.2.1) hfg) none
      have hl : y1.2.1 = y2.2.1 := by
        ext a
        obtain ⟨c1, c2, c3, c4⟩ := hy1.2.2 a
        obtain ⟨d1, d2, d3, d4⟩ := hy2.2.2 a
        have heu : (y1.2.2 a).2.2.1 = (y2.2.2 a).2.2.1 :=
          congrFun (congrArg (fun t => t.1) hfg) a
        have hef : (y1.2.2 a).2.1.2 = (y2.2.2 a).2.1.2 :=
          congrFun (congrArg (fun t => t.2.1) hfg) a
        have hes : (y1.2.2 a).2.2.2.1 = (y2.2.2 a).2.2.2.1 :=
          congrFun (congrArg (fun t => t.2.2.1) hfg) (some a)
        have hem : (y1.2.2 a).2.2.2.2 = (y2.2.2 a).2.2.2.2 :=
          congrFun (congrArg (fun t => t.2.2.2) hfg) a
        have hW : Wdeg (y1.2.2 a).2.2.1 = Wdeg (y2.2.2 a).2.2.1 := by rw [heu]
        omega
      have h2 : y1.1.2 = y2.1.2 := by
        have hs1 := hy1.2.1
        have hs2 := hy2.2.1
        rw [hl] at hs1
        omega
      refine Prod.ext (Prod.ext h1 h2) (Prod.ext hl ?_)
      funext a
      obtain ⟨c1, c2, c3, c4⟩ := hy1.2.2 a
      obtain ⟨d1, d2, d3, d4⟩ := hy2.2.2 a
      have heu : (y1.2.2 a).2.2.1 = (y2.2.2 a).2.2.1 :=
        congrFun (congrArg (fun t => t.1) hfg) a
      have hef : (y1.2.2 a).2.1.2 = (y2.2.2 a).2.1.2 :=
        congrFun (congrArg (fun t => t.2.1) hfg) a
      have hes : (y1.2.2 a).2.2.2.1 = (y2.2.2 a).2.2.2.1 :=
        congrFun (congrArg (fun t => t.2.2.1) hfg) (some a)
      have hem : (y1.2.2 a).2.2.2.2 = (y2.2.2 a).2.2.2.2 :=
        congrFun (congrArg (fun t => t.2.2.2) hfg) a
      have hW : Wdeg (y1.2.2 a).2.2.1 = Wdeg (y2.2.2 a).2.2.1 := by rw [heu]
      refine Prod.ext (Prod.ext ?_ ?_)
        (Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ (Prod.ext ?_ ?_)))
      · omega
      · omega
      · omega
      · exact hef
      · exact heu
      · exact hes
      · exact hem
  have hsuppBig : (Function.support (fun y : ((ℕ × ℕ) × (Fin r →₀ ℕ) ×
        (Fin r → ((ℕ × ℕ) × (ℕ × ℕ) × (ℕ →₀ ℕ) × (ℕ × ℕ)))) =>
      (if (y.1.1 + y.1.2 = N ∧ (∑ a, y.2.1 a) = y.1.2 ∧ ∀ a,
          ((y.2.2 a).1.1 + (y.2.2 a).1.2 = y.2.1 a ∧
            (y.2.2 a).2.1.1 + (y.2.2 a).2.1.2 = (y.2.2 a).1.1 ∧
            Wdeg (y.2.2 a).2.2.1 = (y.2.2 a).2.1.1 ∧
            (y.2.2 a).2.2.2.1 + (y.2.2 a).2.2.2.2 = (y.2.2 a).1.2)) then
        (algebraMap ℚ R (PowerSeries.coeff y.1.1 bernoulliStirlingStationaryExpansion) *
          (z : R) ^ y.1.1) * ∏ a, RT a (y.2.2 a) else 0))).Finite :=
    hBigFin.subset (fun y hy => by
      by_contra hc
      exact hy (if_neg hc))
  have hmulconst2 : ∀ {α : Type} (f : α → R) (c : R), (Function.support f).Finite →
      (∑ᶠ i, f i) * c = ∑ᶠ i, f i * c ∧ c * (∑ᶠ i, f i) = ∑ᶠ i, c * f i := by
    intro α f c hf
    constructor
    · rw [finsum_eq_sum_of_support_subset f
        (fun i hi => (Set.Finite.mem_toFinset hf).mpr hi), Finset.sum_mul,
        finsum_eq_sum_of_support_subset (fun i => f i * c)
          (fun i hi => (Set.Finite.mem_toFinset hf).mpr (left_ne_zero_of_mul hi))]
    · rw [finsum_eq_sum_of_support_subset f
        (fun i hi => (Set.Finite.mem_toFinset hf).mpr hi), Finset.mul_sum,
        finsum_eq_sum_of_support_subset (fun i => c * f i)
          (fun i hi => (Set.Finite.mem_toFinset hf).mpr (right_ne_zero_of_mul hi))]
  show PowerSeries.coeff N (weightedStationaryNormalFactor rwgt rts z) =
    ∑ᶠ t, if Deg t = N then TermG t else 0
  rw [hNF]
  calc PowerSeries.coeff N
        (PowerSeries.subst (PowerSeries.C (z : R) * PowerSeries.X)
          bernoulliStirlingStationaryExpansion * ∏ a, FF (some a))
      = ∑ pq ∈ Finset.HasAntidiagonal.antidiagonal N,
          PowerSeries.coeff pq.1
              (PowerSeries.subst (PowerSeries.C (z : R) * PowerSeries.X)
                bernoulliStirlingStationaryExpansion) *
            PowerSeries.coeff pq.2 (∏ a, FF (some a)) :=
        PowerSeries.coeff_mul N _ _
    _ = ∑ pq ∈ Finset.HasAntidiagonal.antidiagonal N,
          (algebraMap ℚ R (PowerSeries.coeff pq.1 bernoulliStirlingStationaryExpansion) *
              (z : R) ^ pq.1) *
            (∑ l ∈ Finset.finsuppAntidiag Finset.univ pq.2,
              ∏ a, PowerSeries.coeff (l a) (FF (some a))) := by
        apply Finset.sum_congr rfl
        intro pq _
        rw [hStirNone pq.1, PowerSeries.coeff_prod]
    _ = ∑ᶠ pq : ℕ × ℕ, (if pq.1 + pq.2 = N then
          (algebraMap ℚ R (PowerSeries.coeff pq.1 bernoulliStirlingStationaryExpansion) *
              (z : R) ^ pq.1) *
            (∑ l ∈ Finset.finsuppAntidiag Finset.univ pq.2,
              ∏ a, PowerSeries.coeff (l a) (FF (some a))) else 0) :=
        (hAntidiag _ N).symm
    _ = ∑ᶠ pq : ℕ × ℕ, ∑ᶠ l : Fin r →₀ ℕ,
          (if (pq.1 + pq.2 = N ∧ (∑ a, l a) = pq.2) then
            (algebraMap ℚ R (PowerSeries.coeff pq.1 bernoulliStirlingStationaryExpansion) *
                (z : R) ^ pq.1) *
              (∏ a, PowerSeries.coeff (l a) (FF (some a))) else 0) := by
        apply finsum_congr
        intro pq
        by_cases hpq : pq.1 + pq.2 = N
        · rw [if_pos hpq]
          calc (algebraMap ℚ R (PowerSeries.coeff pq.1
                  bernoulliStirlingStationaryExpansion) * (z : R) ^ pq.1) *
                (∑ l ∈ Finset.finsuppAntidiag Finset.univ pq.2,
                  ∏ a, PowerSeries.coeff (l a) (FF (some a)))
              = ∑ l ∈ Finset.finsuppAntidiag Finset.univ pq.2,
                  (algebraMap ℚ R (PowerSeries.coeff pq.1
                      bernoulliStirlingStationaryExpansion) * (z : R) ^ pq.1) *
                    (∏ a, PowerSeries.coeff (l a) (FF (some a))) := Finset.mul_sum ..
            _ = ∑ᶠ l : Fin r →₀ ℕ, (if (∑ a, l a) = pq.2 then
                  (algebraMap ℚ R (PowerSeries.coeff pq.1
                      bernoulliStirlingStationaryExpansion) * (z : R) ^ pq.1) *
                    (∏ a, PowerSeries.coeff (l a) (FF (some a))) else 0) :=
                (hFsuppAntidiag _ _).symm
            _ = ∑ᶠ l : Fin r →₀ ℕ, (if (pq.1 + pq.2 = N ∧ (∑ a, l a) = pq.2) then
                  (algebraMap ℚ R (PowerSeries.coeff pq.1
                      bernoulliStirlingStationaryExpansion) * (z : R) ^ pq.1) *
                    (∏ a, PowerSeries.coeff (l a) (FF (some a))) else 0) :=
                finsum_congr (fun l => by
                  by_cases hl : (∑ a, l a) = pq.2
                  · rw [if_pos hl, if_pos ⟨hpq, hl⟩]
                  · rw [if_neg hl, if_neg (fun h => hl h.2)])
        · rw [if_neg hpq]
          have hz : ∀ l : Fin r →₀ ℕ, (if (pq.1 + pq.2 = N ∧ (∑ a, l a) = pq.2) then
              (algebraMap ℚ R (PowerSeries.coeff pq.1 bernoulliStirlingStationaryExpansion) *
                  (z : R) ^ pq.1) *
                (∏ a, PowerSeries.coeff (l a) (FF (some a))) else 0) = 0 :=
            fun l => if_neg (fun h => hpq h.1)
          rw [finsum_congr hz]
          exact ((finsum_eq_sum_of_support_subset _ (s := ∅)
            (fun l hl => (hl rfl).elim)).trans Finset.sum_empty).symm
    _ = ∑ᶠ pq : ℕ × ℕ, ∑ᶠ l : Fin r →₀ ℕ,
          ∑ᶠ xf : Fin r → ((ℕ × ℕ) × (ℕ × ℕ) × (ℕ →₀ ℕ) × (ℕ × ℕ)),
            (if (pq.1 + pq.2 = N ∧ (∑ a, l a) = pq.2 ∧ ∀ a,
                ((xf a).1.1 + (xf a).1.2 = l a ∧
                  (xf a).2.1.1 + (xf a).2.1.2 = (xf a).1.1 ∧
                  Wdeg (xf a).2.2.1 = (xf a).2.1.1 ∧
                  (xf a).2.2.2.1 + (xf a).2.2.2.2 = (xf a).1.2)) then
              (algebraMap ℚ R (PowerSeries.coeff pq.1 bernoulliStirlingStationaryExpansion) *
                  (z : R) ^ pq.1) * ∏ a, RT a (xf a) else 0) := by
        apply finsum_congr
        intro pq
        apply finsum_congr
        intro l
        by_cases hcond : pq.1 + pq.2 = N ∧ (∑ a, l a) = pq.2
        · have hpqN : pq.1 + pq.2 = N := hcond.1
          have hsuml : (∑ a, l a) = pq.2 := hcond.2
          rw [if_pos hcond]
          have hSfin : {x : ((ℕ × ℕ) × (ℕ × ℕ) × (ℕ →₀ ℕ) × (ℕ × ℕ)) |
              x.1.1 ≤ N ∧ x.1.2 ≤ N ∧ x.2.1.1 ≤ N ∧ x.2.1.2 ≤ N ∧
                Wdeg x.2.2.1 ≤ N ∧ x.2.2.2.1 ≤ N ∧ x.2.2.2.2 ≤ N}.Finite := by
            refine Set.Finite.subset (s :=
              ↑(Finset.range (N + 1) ×ˢ Finset.range (N + 1)) ×ˢ
                (↑(Finset.range (N + 1) ×ˢ Finset.range (N + 1)) ×ˢ
                  ({u : ℕ →₀ ℕ | Wdeg u ≤ N} ×ˢ
                    ↑(Finset.range (N + 1) ×ˢ Finset.range (N + 1))))) ?_ ?_
            · exact ((Finset.range (N + 1) ×ˢ Finset.range (N + 1)).finite_toSet).prod
                (((Finset.range (N + 1) ×ˢ Finset.range (N + 1)).finite_toSet).prod
                  ((hbasefin N).prod
                    (Finset.range (N + 1) ×ˢ Finset.range (N + 1)).finite_toSet))
            · intro x hx
              obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := hx
              exact Set.mem_prod.mpr ⟨Finset.mem_coe.mpr (Finset.mem_product.mpr
                ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩),
                Set.mem_prod.mpr ⟨Finset.mem_coe.mpr (Finset.mem_product.mpr
                  ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩),
                  Set.mem_prod.mpr ⟨c5, Finset.mem_coe.mpr (Finset.mem_product.mpr
                    ⟨Finset.mem_range.mpr (by omega),
                      Finset.mem_range.mpr (by omega)⟩)⟩⟩⟩
          have hsuppRoot : ∀ a, (Function.support
              (fun x : ((ℕ × ℕ) × (ℕ × ℕ) × (ℕ →₀ ℕ) × (ℕ × ℕ)) =>
                if (x.1.1 + x.1.2 = l a ∧ x.2.1.1 + x.2.1.2 = x.1.1 ∧
                    Wdeg x.2.2.1 = x.2.1.1 ∧ x.2.2.2.1 + x.2.2.2.2 = x.1.2) then
                  RT a x else 0)).Finite := by
            intro a
            refine Set.Finite.subset (s :=
              ↑(Finset.range (l a + 1) ×ˢ Finset.range (l a + 1)) ×ˢ
                (↑(Finset.range (l a + 1) ×ˢ Finset.range (l a + 1)) ×ˢ
                  ({u : ℕ →₀ ℕ | Wdeg u ≤ l a} ×ˢ
                    ↑(Finset.range (l a + 1) ×ˢ Finset.range (l a + 1))))) ?_ ?_
            · exact ((Finset.range (l a + 1) ×ˢ Finset.range (l a + 1)).finite_toSet).prod
                (((Finset.range (l a + 1) ×ˢ Finset.range (l a + 1)).finite_toSet).prod
                  ((hbasefin (l a)).prod
                    (Finset.range (l a + 1) ×ˢ Finset.range (l a + 1)).finite_toSet))
            · intro x hx
              have hc : x.1.1 + x.1.2 = l a ∧ x.2.1.1 + x.2.1.2 = x.1.1 ∧
                  Wdeg x.2.2.1 = x.2.1.1 ∧ x.2.2.2.1 + x.2.2.2.2 = x.1.2 := by
                by_contra hcc
                exact hx (if_neg hcc)
              obtain ⟨c1, c2, c3, c4⟩ := hc
              exact Set.mem_prod.mpr ⟨Finset.mem_coe.mpr (Finset.mem_product.mpr
                ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩),
                Set.mem_prod.mpr ⟨Finset.mem_coe.mpr (Finset.mem_product.mpr
                  ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩),
                  Set.mem_prod.mpr ⟨by show Wdeg x.2.2.1 ≤ l a; omega,
                    Finset.mem_coe.mpr (Finset.mem_product.mpr
                      ⟨Finset.mem_range.mpr (by omega),
                        Finset.mem_range.mpr (by omega)⟩)⟩⟩⟩
          have hlale : ∀ a, l a ≤ N := fun a =>
            le_trans (Finset.single_le_sum (fun a _ => Nat.zero_le _)
              (Finset.mem_univ a)) (by omega)
          have hprodFin2 : (Function.support (fun xf :
              Fin r → ((ℕ × ℕ) × (ℕ × ℕ) × (ℕ →₀ ℕ) × (ℕ × ℕ)) =>
              ∏ a, (if ((xf a).1.1 + (xf a).1.2 = l a ∧
                  (xf a).2.1.1 + (xf a).2.1.2 = (xf a).1.1 ∧
                  Wdeg (xf a).2.2.1 = (xf a).2.1.1 ∧
                  (xf a).2.2.2.1 + (xf a).2.2.2.2 = (xf a).1.2) then
                RT a (xf a) else 0))).Finite := by
            apply Set.Finite.subset (Set.Finite.pi (fun _ => hSfin))
            intro xf hxf
            apply Set.mem_univ_pi.mpr
            intro a
            have hfa : (if ((xf a).1.1 + (xf a).1.2 = l a ∧
                (xf a).2.1.1 + (xf a).2.1.2 = (xf a).1.1 ∧
                Wdeg (xf a).2.2.1 = (xf a).2.1.1 ∧
                (xf a).2.2.2.1 + (xf a).2.2.2.2 = (xf a).1.2) then
              RT a (xf a) else 0) ≠ 0 :=
              fun h0 => hxf (Finset.prod_eq_zero (Finset.mem_univ a) h0)
            have hc : (xf a).1.1 + (xf a).1.2 = l a ∧
                (xf a).2.1.1 + (xf a).2.1.2 = (xf a).1.1 ∧
                Wdeg (xf a).2.2.1 = (xf a).2.1.1 ∧
                (xf a).2.2.2.1 + (xf a).2.2.2.2 = (xf a).1.2 := by
              by_contra hcc
              exact hfa (if_neg hcc)
            obtain ⟨c1, c2, c3, c4⟩ := hc
            have hla := hlale a
            exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
          calc (algebraMap ℚ R (PowerSeries.coeff pq.1
                  bernoulliStirlingStationaryExpansion) * (z : R) ^ pq.1) *
                (∏ a, PowerSeries.coeff (l a) (FF (some a)))
              = (algebraMap ℚ R (PowerSeries.coeff pq.1
                    bernoulliStirlingStationaryExpansion) * (z : R) ^ pq.1) *
                  (∏ a, ∑ᶠ x : ((ℕ × ℕ) × (ℕ × ℕ) × (ℕ →₀ ℕ) × (ℕ × ℕ)),
                    (if (x.1.1 + x.1.2 = l a ∧ x.2.1.1 + x.2.1.2 = x.1.1 ∧
                        Wdeg x.2.2.1 = x.2.1.1 ∧ x.2.2.2.1 + x.2.2.2.2 = x.1.2) then
                      RT a x else 0)) := by
                congr 1
                exact Finset.prod_congr rfl (fun a _ => hFa a (l a))
            _ = (algebraMap ℚ R (PowerSeries.coeff pq.1
                    bernoulliStirlingStationaryExpansion) * (z : R) ^ pq.1) *
                  (∑ᶠ xf : Fin r → ((ℕ × ℕ) × (ℕ × ℕ) × (ℕ →₀ ℕ) × (ℕ × ℕ)),
                    ∏ a, (if ((xf a).1.1 + (xf a).1.2 = l a ∧
                        (xf a).2.1.1 + (xf a).2.1.2 = (xf a).1.1 ∧
                        Wdeg (xf a).2.2.1 = (xf a).2.1.1 ∧
                        (xf a).2.2.2.1 + (xf a).2.2.2.2 = (xf a).1.2) then
                      RT a (xf a) else 0)) := by
                congr 1
                exact hGprod _ hsuppRoot
            _ = ∑ᶠ xf : Fin r → ((ℕ × ℕ) × (ℕ × ℕ) × (ℕ →₀ ℕ) × (ℕ × ℕ)),
                  (if (∀ a, ((xf a).1.1 + (xf a).1.2 = l a ∧
                      (xf a).2.1.1 + (xf a).2.1.2 = (xf a).1.1 ∧
                      Wdeg (xf a).2.2.1 = (xf a).2.1.1 ∧
                      (xf a).2.2.2.1 + (xf a).2.2.2.2 = (xf a).1.2)) then
                    (algebraMap ℚ R (PowerSeries.coeff pq.1
                        bernoulliStirlingStationaryExpansion) * (z : R) ^ pq.1) *
                      ∏ a, RT a (xf a) else 0) := by
                have hc : (algebraMap ℚ R (PowerSeries.coeff pq.1
                        bernoulliStirlingStationaryExpansion) * (z : R) ^ pq.1) *
                      (∑ᶠ xf : Fin r → ((ℕ × ℕ) × (ℕ × ℕ) × (ℕ →₀ ℕ) × (ℕ × ℕ)),
                        ∏ a, (if ((xf a).1.1 + (xf a).1.2 = l a ∧
                            (xf a).2.1.1 + (xf a).2.1.2 = (xf a).1.1 ∧
                            Wdeg (xf a).2.2.1 = (xf a).2.1.1 ∧
                            (xf a).2.2.2.1 + (xf a).2.2.2.2 = (xf a).1.2) then
                          RT a (xf a) else 0)) =
                    ∑ᶠ xf : Fin r → ((ℕ × ℕ) × (ℕ × ℕ) × (ℕ →₀ ℕ) × (ℕ × ℕ)),
                      (algebraMap ℚ R (PowerSeries.coeff pq.1
                          bernoulliStirlingStationaryExpansion) * (z : R) ^ pq.1) *
                        ∏ a, (if ((xf a).1.1 + (xf a).1.2 = l a ∧
                            (xf a).2.1.1 + (xf a).2.1.2 = (xf a).1.1 ∧
                            Wdeg (xf a).2.2.1 = (xf a).2.1.1 ∧
                            (xf a).2.2.2.1 + (xf a).2.2.2.2 = (xf a).1.2) then
                          RT a (xf a) else 0) := (hmulconst2 _ _ hprodFin2).2
                rw [hc]
                apply finsum_congr
                intro xf
                by_cases hall : ∀ a, ((xf a).1.1 + (xf a).1.2 = l a ∧
                    (xf a).2.1.1 + (xf a).2.1.2 = (xf a).1.1 ∧
                    Wdeg (xf a).2.2.1 = (xf a).2.1.1 ∧
                    (xf a).2.2.2.1 + (xf a).2.2.2.2 = (xf a).1.2)
                · rw [if_pos hall]
                  congr 1
                  exact Finset.prod_congr rfl (fun a _ => if_pos (hall a))
                · rw [if_neg hall]
                  push_neg at hall
                  obtain ⟨a, ha⟩ := hall
                  rw [Finset.prod_eq_zero (Finset.mem_univ a) (if_neg (fun h => ha h.1 h.2.1 h.2.2.1 h.2.2.2)), mul_zero]
            _ = ∑ᶠ xf : Fin r → ((ℕ × ℕ) × (ℕ × ℕ) × (ℕ →₀ ℕ) × (ℕ × ℕ)),
                  (if (pq.1 + pq.2 = N ∧ (∑ a, l a) = pq.2 ∧ ∀ a,
                      ((xf a).1.1 + (xf a).1.2 = l a ∧
                        (xf a).2.1.1 + (xf a).2.1.2 = (xf a).1.1 ∧
                        Wdeg (xf a).2.2.1 = (xf a).2.1.1 ∧
                        (xf a).2.2.2.1 + (xf a).2.2.2.2 = (xf a).1.2)) then
                    (algebraMap ℚ R (PowerSeries.coeff pq.1
                        bernoulliStirlingStationaryExpansion) * (z : R) ^ pq.1) *
                      ∏ a, RT a (xf a) else 0) :=
                finsum_congr (fun xf => by
                  by_cases hall : ∀ a, ((xf a).1.1 + (xf a).1.2 = l a ∧
                      (xf a).2.1.1 + (xf a).2.1.2 = (xf a).1.1 ∧
                      Wdeg (xf a).2.2.1 = (xf a).2.1.1 ∧
                      (xf a).2.2.2.1 + (xf a).2.2.2.2 = (xf a).1.2)
                  · rw [if_pos hall, if_pos ⟨hcond.1, hcond.2, hall⟩]
                  · rw [if_neg hall, if_neg (fun h => hall h.2.2)])
        · rw [if_neg hcond]
          have hz : ∀ xf : Fin r → ((ℕ × ℕ) × (ℕ × ℕ) × (ℕ →₀ ℕ) × (ℕ × ℕ)),
              (if (pq.1 + pq.2 = N ∧ (∑ a, l a) = pq.2 ∧ ∀ a,
                  ((xf a).1.1 + (xf a).1.2 = l a ∧
                    (xf a).2.1.1 + (xf a).2.1.2 = (xf a).1.1 ∧
                    Wdeg (xf a).2.2.1 = (xf a).2.1.1 ∧
                    (xf a).2.2.2.1 + (xf a).2.2.2.2 = (xf a).1.2)) then
                (algebraMap ℚ R (PowerSeries.coeff pq.1 bernoulliStirlingStationaryExpansion) *
                    (z : R) ^ pq.1) * ∏ a, RT a (xf a) else 0) = 0 :=
            fun xf => if_neg (fun h => hcond ⟨h.1, h.2.1⟩)
          rw [finsum_congr hz]
          exact ((finsum_eq_sum_of_support_subset _ (s := ∅)
            (fun xf hxf => (hxf rfl).elim)).trans Finset.sum_empty).symm
    _ = ∑ᶠ y : ((ℕ × ℕ) × (Fin r →₀ ℕ) ×
          (Fin r → ((ℕ × ℕ) × (ℕ × ℕ) × (ℕ →₀ ℕ) × (ℕ × ℕ)))),
          (if Conds y then BigTerm y else 0) :=
        (hcollapse3 _ hsuppBig).symm
    _ = ∑ᶠ y : {y // Conds y}, BigTerm y.1 := by
        rw [← hsubtype Conds BigTerm]
        apply finsum_congr
        intro y
        by_cases hy : Conds y
        · rw [if_pos hy, if_pos hy]
        · rw [if_neg hy, if_neg hy]
    _ = ∑ᶠ t : {t // Deg t = N}, BigTerm (hE t).1 := (finsum_comp_equiv hE).symm
    _ = ∑ᶠ t : {t // Deg t = N}, TermG t.1 := by
        apply finsum_congr
        intro t
        show BigTerm (yOf t.1) = TermG t.1
        simp only [hBigTerm, hyOf, hxOf, hTermG, hRT]
        rw [Fintype.prod_option]
        simp only [Option.elim_none, Option.elim_some]
        simp only [Finset.prod_mul_distrib]
        ring
    _ = ∑ᶠ t, (if Deg t = N then TermG t else 0) := by
        rw [← hsubtype (fun t => Deg t = N) TermG]
        apply finsum_congr
        intro t
        by_cases ht : Deg t = N
        · rw [if_pos ht, if_pos ht]
        · rw [if_neg ht, if_neg ht]

end HodgeAtoms
