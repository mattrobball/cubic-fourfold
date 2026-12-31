module

public import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.family_value
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.triangular_solution
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.rank_ge
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Polynomial.Coeff

public noncomputable section

open scoped Classical
open Polynomial

namespace HodgeAtoms

section

variable {G : Type*} [AddCommMonoid G] {T : TwistData G}
    {D I H : Type*} [LinearOrder I] [Ring H] [Module ℂ H]
    [AddCommMonoid D] [Fintype I] {Hc : ℤ → Submodule ℂ H} {wt rk : G →+ ℤ}
    {E : D → TwistSeries T} {S : I → D × (I →₀ ℕ) → ℕ → H} {b : Module.Basis I ℂ H}
    {deg : I → ℤ} {wD : D → ℤ}

/-- `M(τ)v` at the exponent `0`. -/
theorem familyValue_zero (h : SolutionData T Hc wt rk E S b deg wD) {τ : G → H} {v : G → H[X]}
    (hτ0 : τ 0 = 0) (z : ℤ) :
    familyValue T E S b τ v 0 z = if 0 ≤ z then (v 0).coeff z.toNat else 0 := by
  rw [familyValue_def]
  have hfin := h.twistFinite τ v hτ0
  let x : I → TwistSeries T := fun i => TwistSeries.ofFun T fun g => b.repr (τ g) i
  let w : ℕ → I → TwistSeries T := fun k t => TwistSeries.ofFun T fun g => b.repr ((v g).coeff k) t
  let K : ℕ := (v 0).natDegree + 1
  let F : Finset ((D × (I →₀ ℕ)) × (ℕ × I)) := {(0, 0)} ×ˢ (Finset.range K ×ˢ Finset.univ)
  have hw : ∀ k t, (w k t).coeff 0 = b.repr ((v 0).coeff k) t := by
    intro k t
    show (TwistSeries.ofFun T _).coeff 0 = _
    rw [TwistSeries.ofFun_coeff, ite_eq_left ⟨T.K.zero_mem, T.good_zero⟩]
  have hall : ∀ f : TwistSeries T, f.RankGE rk 0 := TwistSeries.RankGE.of_nonneg h.rk_nonneg
  have hF : ∀ q ∉ F, (E q.1.1 * w q.2.1 q.2.2 * superMonomial x q.1.2).coeff 0 = 0 := by
    rintro ⟨⟨d, P⟩, ⟨k, t⟩⟩ hq
    dsimp only
    by_cases hd : d = 0
    swap
    · have h1 : (E d).RankGE rk 1 := TwistSeries.RankGE.of_forall fun g hg => h.E_pos d hd g hg
      refine ((h1.mul (hall (w k t))).mul (hall _)).coeff_eq_zero ?_
      rw [map_zero]
      omega
    by_cases hP : P = 0
    swap
    · have h1 : (superMonomial x P).RankGE rk P.degree :=
        TwistSeries.RankGE.of_forall (degree_le_rank_of_superMonomial hfin.pos_x P)
      have h2 : P.degree ≠ 0 := fun h2 => hP ((Finsupp.degree_eq_zero_iff P).mp h2)
      refine (((hall (E d)).mul (hall (w k t))).mul h1).coeff_eq_zero ?_
      rw [map_zero]
      omega
    have hk : (v 0).natDegree < k := by
      by_contra hk
      refine hq (Finset.mem_product.mpr ⟨Finset.mem_singleton.mpr (Prod.ext hd hP),
        Finset.mem_product.mpr ⟨Finset.mem_range.mpr ?_, Finset.mem_univ _⟩⟩)
      dsimp only [K]
      omega
    rw [hd, hP, h.E_zero, superMonomial_zero, one_mul, mul_one, hw,
      coeff_eq_zero_of_natDegree_lt hk, map_zero, Finsupp.zero_apply]
  show twistValue E S x w z 0 = _
  rw [twistValue_eq_sum E S x w z 0 F hF, Finset.sum_product, Finset.sum_singleton, Finset.sum_product]
  have hterm : ∀ (k : ℕ) (t : I), (if z ≤ (k : ℤ) then
      (E 0 * w k t * superMonomial x 0).coeff 0 • S t (0, 0) ((k : ℤ) - z).toNat else 0) =
      if (k : ℤ) = z then b.repr ((v 0).coeff k) t • b t else 0 := by
    intro k t
    rw [h.E_zero, superMonomial_zero, one_mul, mul_one, hw, h.S_zero]
    by_cases hk : (k : ℤ) = z
    · rw [ite_eq_left hk, ite_eq_left hk.ge, ite_eq_left (by omega)]
    · rw [ite_eq_right hk]
      by_cases hz : z ≤ (k : ℤ)
      · rw [ite_eq_left hz, ite_eq_right (by omega), smul_zero]
      · exact ite_eq_right hz
  rw [Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun t _ => hterm k t]
  by_cases hz : 0 ≤ z
  · rw [ite_eq_left hz, Finset.sum_eq_single z.toNat]
    · rw [Finset.sum_congr rfl fun t _ => ite_eq_left (show ((z.toNat : ℕ) : ℤ) = z by omega)]
      exact b.sum_repr _
    · intro k _ hk
      exact Finset.sum_eq_zero fun t _ => ite_eq_right (by omega)
    · intro hk
      rw [Finset.mem_range, not_lt] at hk
      refine Finset.sum_eq_zero fun t _ => ?_
      rw [coeff_eq_zero_of_natDegree_lt (by omega), map_zero, Finsupp.zero_apply, zero_smul,
        ite_self]
  · rw [ite_eq_right hz]
    exact Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun t _ => ite_eq_right (by omega)

/-- The factorization criterion. A target `W₀` of weight `0`, with constant term `c`, is of the form
`M(τ)v` as soon as, for every pair `(τ, v)` which gives the right value at all exponents of rank
less than that of `s`, the value at `s` is right at all powers `z ^ j` with `j ≤ -2`. -/
theorem exists_factorPair (h : SolutionData T Hc wt rk E S b deg wD) (c : ℂ) (hc : c ≠ 0)
    (hone : (1 : H) ∈ Hc 0) (W₀ : G → ℤ → H)
    (hW0 : ∀ z, W₀ 0 z = if z = 0 then c • (1 : H) else 0)
    (hWsupp : ∀ s, ¬ (s ∈ T.K ∧ T.good s) → ∀ z, W₀ s z = 0)
    (hWmem : ∀ s z, W₀ s z ∈ Hc (- wt s - 2 * z))
    (hWbdd : ∀ s, ∃ M : ℕ, ∀ z : ℤ, (M : ℤ) ≤ z → W₀ s z = 0)
    (hstep : ∀ τ v, FactorPair T Hc wt c τ v → ∀ s, s ∈ T.K → T.good s → s ≠ 0 →
      (∀ s', rk s' < rk s → ∀ z, familyValue T E S b τ v s' z = W₀ s' z) →
        ∀ z : ℤ, z ≤ -2 → W₀ s z = familyValue T E S b τ v s z) :
    ∃ τ v, FactorPair T Hc wt c τ v ∧ ∀ s z, familyValue T E S b τ v s z = W₀ s z := by
  -- the submodules of allowed values
  let PT : G → Submodule ℂ H := fun g => if g ∈ T.K ∧ T.good g then Hc (2 - wt g) else ⊥
  let PV : G → ℕ → Submodule ℂ H := fun g k =>
    if g ∈ T.K ∧ T.good g then Hc (- wt g - 2 * k) else ⊥
  have h00 : (0 : G) ∈ T.K ∧ T.good 0 := ⟨T.K.zero_mem, T.good_zero⟩
  have hPT : ∀ τ : G → H, (∀ g, τ g ∈ PT g) → (∀ g, τ g ∈ Hc (2 - wt g)) ∧
      ∀ g, ¬ (g ∈ T.K ∧ T.good g) → τ g = 0 := by
    intro τ hτ
    refine ⟨fun g => ?_, fun g hg => ?_⟩
    · have h1 := hτ g
      by_cases hg : g ∈ T.K ∧ T.good g
      · rwa [show PT g = Hc (2 - wt g) from ite_eq_left hg] at h1
      · rw [show PT g = ⊥ from ite_eq_right hg, Submodule.mem_bot] at h1
        rw [h1]
        exact zero_mem _
    · have h1 := hτ g
      rwa [show PT g = ⊥ from ite_eq_right hg, Submodule.mem_bot] at h1
  have hPV : ∀ v : G → H[X], (∀ g k, (v g).coeff k ∈ PV g k) →
      (∀ g (k : ℕ), (v g).coeff k ∈ Hc (- wt g - 2 * k)) ∧
        ∀ g, ¬ (g ∈ T.K ∧ T.good g) → v g = 0 := by
    intro v hv
    refine ⟨fun g k => ?_, fun g hg => Polynomial.coeff_injective (Finsupp.ext fun k => ?_)⟩
    · have h1 := hv g k
      by_cases hg : g ∈ T.K ∧ T.good g
      · rwa [show PV g k = Hc (- wt g - 2 * k) from ite_eq_left hg] at h1
      · rw [show PV g k = ⊥ from ite_eq_right hg, Submodule.mem_bot] at h1
        rw [h1]
        exact zero_mem _
    · have h1 := hv g k
      rwa [show PV g k = ⊥ from ite_eq_right hg, Submodule.mem_bot] at h1
  have hpair : ∀ (τ : G → H) (v : G → H[X]), (∀ g, τ g ∈ PT g) → (∀ g k, (v g).coeff k ∈ PV g k) →
      τ 0 = 0 → v 0 = C (c • (1 : H)) → FactorPair T Hc wt c τ v := fun τ v hτ hv h1 h2 =>
    ⟨(hPT τ hτ).1, (hPV v hv).1, (hPT τ hτ).2, (hPV v hv).2, h1, h2⟩
  -- membership of values
  have hmem : ∀ (U : G → ℤ → H), (∀ s, ¬ (s ∈ T.K ∧ T.good s) → ∀ z, U s z = 0) →
      (∀ s z, U s z ∈ Hc (- wt s - 2 * z)) →
      (∀ s, ∃ M : ℕ, ∀ z : ℤ, (M : ℤ) ≤ z → U s z = 0) →
      ∀ s, U s (-1) ∈ PT s ∧ (∀ k : ℕ, U s k ∈ PV s k) ∧ ∃ M : ℕ, ∀ k : ℕ, M ≤ k → U s k = 0 := by
    intro U h1 h2 h3 s
    obtain ⟨M, hM⟩ := h3 s
    refine ⟨?_, fun k => ?_, M, fun k hk => hM k (by exact_mod_cast hk)⟩
    · by_cases hs : s ∈ T.K ∧ T.good s
      · rw [show PT s = Hc (2 - wt s) from ite_eq_left hs]
        have h4 := h2 s (-1)
        rwa [show - wt s - 2 * (-1 : ℤ) = 2 - wt s by omega] at h4
      · rw [h1 s hs]
        exact zero_mem _
    · by_cases hs : s ∈ T.K ∧ T.good s
      · rw [show PV s k = Hc (- wt s - 2 * k) from ite_eq_left hs]
        exact h2 s k
      · rw [h1 s hs]
        exact zero_mem _
  have hrk : ∀ s, s ∈ T.K → ((rk s).toNat : ℤ) = rk s := fun s hs =>
    Int.toNat_of_nonneg (h.rk_nonneg s hs)
  refine Exists.elim (exists_solution_of_triangular (fun s => (rk s).toNat) 0 c hc
    PT PV ?_ (familyValue T E S b) W₀ ?_ ?_ ?_ (hmem W₀ hWsupp hWmem hWbdd) ?_) ?_
  · intro k
    rw [show PV 0 k = Hc (- wt 0 - 2 * k) from ite_eq_left h00, coeff_C]
    split_ifs with hk
    · rw [hk, map_zero]
      exact Submodule.smul_mem _ _ hone
    · exact zero_mem _
  · intro τ v hτ hv hτ0 hv0 z
    rw [familyValue_zero h hτ0, hv0, hW0, coeff_C]
    by_cases hz : z = 0
    · rw [ite_eq_left hz, ite_eq_left (by omega), ite_eq_left (by omega)]
    · rw [ite_eq_right hz]
      by_cases hz' : 0 ≤ z
      · rw [ite_eq_left hz', ite_eq_right (by omega)]
      · exact ite_eq_right hz'
  · intro τ τ' v v' hτ hv hτ' hv' hτ0 hτ'0 hv0 hv'0 s hs hlt z
    by_cases hsK : s ∈ T.K ∧ T.good s
    · refine familyValue_triangular h c hτ0 hτ'0 hv0 hs hsK (fun g hg hr => hlt g ?_) z
      have h6 := hrk g hg
      have h7 := hrk s hsK.1
      omega
    · rw [familyValue_eq_zero E S b τ' v' s hsK, familyValue_eq_zero E S b τ v s hsK,
        (hPT τ hτ).2 s hsK, (hPT τ' hτ').2 s hsK, (hPV v hv).2 s hsK, (hPV v' hv').2 s hsK]
      simp
  · intro τ v hτ hv hτ0 hv0
    refine hmem _ (fun s hs z => familyValue_eq_zero E S b τ v s hs z) (fun s z => ?_)
      (fun s => familyValue_eventually h τ v hτ0 s)
    have h6 := familyValue_mem h (hPT τ hτ).1 0 (v := v) (fun g k => by
      rw [zero_sub]
      exact (hPV v hv).1 g k) s z
    rwa [zero_sub] at h6
  · intro τ v hτ hv hτ0 hv0 s hs hlt z hz
    by_cases hsK : s ∈ T.K ∧ T.good s
    · refine hstep τ v (hpair τ v hτ hv hτ0 hv0) s hsK.1 hsK.2 hs (fun s' hs' z => ?_) z hz
      by_cases hsK' : s' ∈ T.K
      · refine hlt s' ?_ z
        have h6 := hrk s' hsK'
        have h7 := hrk s hsK.1
        omega
      · rw [hWsupp s' (fun h8 => hsK' h8.1), familyValue_eq_zero E S b τ v s' fun h8 => hsK' h8.1]
    · rw [hWsupp s hsK, familyValue_eq_zero E S b τ v s hsK]
  · rintro τ ⟨v, h1, h2, h3, h4, h5⟩
    exact ⟨τ, v, hpair τ v h1 h2 h3 h4, h5⟩

end

end HodgeAtoms
