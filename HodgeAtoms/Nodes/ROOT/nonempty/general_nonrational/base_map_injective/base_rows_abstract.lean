module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import TauCeti.RingTheory.NovikovSeries.Multiplication

import Mathlib.LinearAlgebra.LinearIndependent.Basic

public section

open scoped BigOperators

namespace HodgeAtoms

/-- Abstract extraction of Novikov-image series `τS`, complex divisor constant terms `a_div`,
and linear independence of base Jacobian rows over `ℂ((T))` from abstract linear maps
`cb` and `zr` satisfying `cb 0 (0, ∅) = zr`, completely separated from `ConeBulkCompletionData`. -/
@[blueprint "ROOT.nonempty.general_nonrational.base_map_injective.base_rows_abstract"]
theorem novikovImageBaseRows_abstract
    {R : Type} [CommRing R]
    {S₀ : Type} [CommRing S₀] [Algebra R S₀] {GS : ℤ → Submodule R S₀}
    {G : Type} [FunLike G S₀ ℂ]
    (lc : ℤ → G) (m₀ : ℕ) (degA : ℤ) (hdegA : degA ≠ 0)
    (hzero : ∀ (w k : ℤ) (y : S₀), y ∈ GS w → w ≠ k * degA → lc k y = 0)
    (φ : S₀ →+* LaurentSeries ℂ)
    (hφ : ∀ (y : S₀) (n : ℤ), (φ y).coeff n = if (m₀ : ℤ) ∣ n then lc (n / m₀) y else 0)
    {QW : Type} [AddCommMonoid QW] {wt : QW →+ ℝ}
    {MY : Type} [AddCommMonoid MY] (energy : MY →+ ℝ)
    {EvenIdx OddIdx X F : Type} [FunLike F X S₀]
    (cb : QW → ((EvenIdx →₀ ℕ) × Finset OddIdx) → F)
    (zr : F)
    (hcb_eq : cb 0 (0, ∅) = zr)
    {J JX JZ : Type} {m_center : ℕ}
    (SYt : Finset J) (SY : Finset JX) (SZ : Finset JZ)
    (m s : ℕ) (hms : m ≤ s) (idxY : Fin (s + 1) ≃ SY)
    (V : Type) [instV : Fintype V] (idxYt : V ≃ SYt)
    (idx_e : SYt → EvenIdx) (idx_e_n : V → EvenIdx)
    (hidx_e : ∀ H : V, idx_e_n H = idx_e (idxYt H))
    (x_out : (SY ⊕ (Fin m_center × SZ)) → X)
    (fHRD : (SY ⊕ (Fin m_center × SZ)) →
      MvPowerSeries SYt (TauCeti.NovikovSeries S₀ QW wt))
    (hf_coeff : ∀ i I q,
      (MvPowerSeries.coeff I (fHRD i)).coeff q =
        cb q (I.mapDomain idx_e, ∅) (x_out i))
    (hJac_bij : Function.Bijective
      (fun v : SYt → S₀ => fun i : SY ⊕ (Fin m_center × SZ) =>
        ∑ α : SYt, (MvPowerSeries.coeff (Finsupp.single α 1) (fHRD i)).coeff 0 * v α))
    (hdiv_deg0 : ∀ j : Fin m,
      zr (x_out (Sum.inl (idxY ⟨j.1 + 1, by omega⟩))) ∈ GS 0)
    (image : Fin (s + 1) →
      MvPowerSeries V (TauCeti.NovikovSeries (LaurentSeries ℂ) MY energy) → Prop)
    (hEx : ∀ i, ∃ t, image i t)
    (hcoeff : ∀ i t, image i t →
      ∀ (I : V →₀ ℕ) (n : ℤ),
        ((MvPowerSeries.coeff I t).coeff 0).coeff n =
          if (m₀ : ℤ) ∣ n then
            lc (n / m₀) (cb 0 (I.mapDomain idx_e_n, ∅) (x_out (Sum.inl (idxY i))))
          else 0) :
    ∃ (τS : Fin (s + 1) →
        MvPowerSeries V (TauCeti.NovikovSeries (LaurentSeries ℂ) MY energy))
      (a_div : Fin m → ℂ), (∀ i, image i (τS i)) ∧
      (∀ j : Fin m,
        (MvPowerSeries.coeff (0 : V →₀ ℕ) (τS ⟨j.1 + 1, by omega⟩)).coeff 0 =
          algebraMap ℂ (LaurentSeries ℂ) (a_div j)) ∧
      LinearIndependent (LaurentSeries ℂ) (fun i : Fin (s + 1) => fun α : V =>
        (MvPowerSeries.coeff (Finsupp.single α 1) (τS i)).coeff 0) := by
  obtain ⟨τS, hτS⟩ := Classical.axiomOfChoice hEx
  have hmap0 : Finsupp.mapDomain idx_e_n (0 : V →₀ ℕ) = 0 :=
    Finsupp.mapDomain_zero
  have hmap1 : ∀ α : V,
      Finsupp.mapDomain idx_e_n (Finsupp.single α 1) =
        Finsupp.mapDomain idx_e (Finsupp.single (idxYt α) 1) := by
    intro α
    rw [Finsupp.mapDomain_single, Finsupp.mapDomain_single, hidx_e α]
  have hτS_div : ∀ (j : Fin m) (n : ℤ),
      ((MvPowerSeries.coeff (0 : V →₀ ℕ) (τS ⟨j.1 + 1, by omega⟩)).coeff 0).coeff n =
        if (m₀ : ℤ) ∣ n then
          lc (n / m₀) (zr (x_out (Sum.inl (idxY ⟨j.1 + 1, by omega⟩))))
        else 0 := by
    intro j n
    refine (hcoeff _ _ (hτS ⟨j.1 + 1, by omega⟩) 0 n).trans ?_
    refine if_congr Iff.rfl (congrArg (lc (n / m₀)) ?_) rfl
    exact (congrArg (fun I =>
      cb 0 (I, ∅) (x_out (Sum.inl (idxY ⟨j.1 + 1, by omega⟩)))) hmap0).trans
      (congrArg (fun f => f (x_out (Sum.inl (idxY ⟨j.1 + 1, by omega⟩)))) hcb_eq)
  have hτS_lin : ∀ (i : Fin (s + 1)) (α : V) (n : ℤ),
      ((MvPowerSeries.coeff (Finsupp.single α 1) (τS i)).coeff 0).coeff n =
        if (m₀ : ℤ) ∣ n then
          lc (n / m₀) ((MvPowerSeries.coeff (Finsupp.single (idxYt α) 1)
            (fHRD (Sum.inl (idxY i)))).coeff 0)
        else 0 := by
    intro i α n
    refine (hcoeff _ _ (hτS i) (Finsupp.single α 1) n).trans ?_
    refine if_congr Iff.rfl (congrArg (lc (n / m₀)) ?_) rfl
    exact (congrArg (fun I =>
      cb 0 (I, ∅) (x_out (Sum.inl (idxY i)))) (hmap1 α)).trans
      (hf_coeff (Sum.inl (idxY i)) (Finsupp.single (idxYt α) 1) 0).symm
  have hC : ∀ (z : ℂ) (n : ℤ),
      (algebraMap ℂ (LaurentSeries ℂ) z).coeff n = if n = 0 then z else 0 := by
    intro z n
    change (HahnSeries.ofPowerSeries ℤ ℂ (PowerSeries.C z)).coeff n = _
    rw [HahnSeries.ofPowerSeries_C, HahnSeries.C_apply, HahnSeries.coeff_single]
    simp
  refine ⟨τS, fun j => lc 0 (zr (x_out (Sum.inl (idxY ⟨j.1 + 1, by omega⟩)))), hτS, ?_, ?_⟩
  · intro j
    ext n
    rw [hτS_div j n, hC]
    by_cases h1 : (m₀ : ℤ) ∣ n
    · simp only [h1, ↓reduceIte]
      by_cases hn : n = 0
      · simp only [hn, ↓reduceIte, Int.zero_ediv]
      · simp only [hn, ↓reduceIte]
        apply hzero 0 (n / (m₀ : ℤ)) _ (hdiv_deg0 j)
        intro h0eq
        have hdiv_zero : n / (m₀ : ℤ) = 0 :=
          (mul_eq_zero.mp h0eq.symm).resolve_right hdegA
        have hn0 : n = 0 := by
          have := Int.mul_ediv_cancel' h1
          rw [hdiv_zero, mul_zero] at this
          exact this.symm
        exact hn hn0
    · simp only [h1, ↓reduceIte]
      by_cases hn : n = 0
      · exfalso
        subst hn
        exact h1 (dvd_zero _)
      · simp only [hn, ↓reduceIte]
  · classical
    let J_full : (SY ⊕ (Fin m_center × SZ)) → SYt → S₀ :=
      fun i β => (MvPowerSeries.coeff (Finsupp.single β 1) (fHRD i)).coeff 0
    let rows : Fin (s + 1) → V → LaurentSeries ℂ := fun i α =>
      (MvPowerSeries.coeff (Finsupp.single α 1) (τS i)).coeff 0
    have hrows_eq : ∀ (i : Fin (s + 1)) (α : V),
        rows i α = φ (J_full (Sum.inl (idxY i)) (idxYt α)) := by
      intro i α
      ext n
      rw [hτS_lin i α n, hφ]
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    obtain ⟨v_i, hv_i⟩ := hJac_bij.2 (fun u => if u = Sum.inl (idxY i) then (1 : S₀) else 0)
    have hdot : ∀ j : Fin (s + 1),
        ∑ α : V, rows j α * φ (v_i (idxYt α)) = if j = i then (1 : LaurentSeries ℂ) else 0 := by
      intro j
      have hv_j : ∑ β : SYt, J_full (Sum.inl (idxY j)) β * v_i β =
            if j = i then (1 : S₀) else 0 := by
        have h := congrFun hv_i (Sum.inl (idxY j))
        have hinj : (Sum.inl (idxY j) : SY ⊕ (Fin m_center × SZ)) = Sum.inl (idxY i) ↔ j = i := by
          simp
        simpa [hinj] using h
      have hφ_j := congrArg φ hv_j
      rw [map_sum] at hφ_j
      have hsum_eq :
          ∑ α : V, rows j α * φ (v_i (idxYt α)) =
            ∑ β : SYt, φ (J_full (Sum.inl (idxY j)) β * v_i β) := by
        rw [← Equiv.sum_comp idxYt]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [map_mul, hrows_eq]
      rw [hsum_eq, hφ_j]
      split_ifs <;> simp
    have h0 : ∑ α : V, (∑ j : Fin (s + 1), c j • rows j) α * φ (v_i (idxYt α)) = 0 := by
      rw [hc]
      simp
    have h1 : ∑ α : V, (∑ j : Fin (s + 1), c j • rows j) α * φ (v_i (idxYt α)) = c i := by
      calc ∑ α : V, (∑ j : Fin (s + 1), c j • rows j) α * φ (v_i (idxYt α))
          = ∑ α : V, ∑ j : Fin (s + 1), c j * (rows j α * φ (v_i (idxYt α))) := by
            refine Finset.sum_congr rfl fun α _ => ?_
            rw [Finset.sum_apply, Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ => ?_
            simp [Pi.smul_apply, smul_eq_mul, mul_assoc]
        _ = ∑ j : Fin (s + 1), ∑ α : V, c j * (rows j α * φ (v_i (idxYt α))) :=
            Finset.sum_comm
        _ = ∑ j : Fin (s + 1), c j * ∑ α : V, rows j α * φ (v_i (idxYt α)) := by
            refine Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
        _ = ∑ j : Fin (s + 1), c j * (if j = i then (1 : LaurentSeries ℂ) else 0) := by
            refine Finset.sum_congr rfl fun j _ => by rw [hdot j]
        _ = c i := by simp
    exact h1.symm.trans h0

end HodgeAtoms
