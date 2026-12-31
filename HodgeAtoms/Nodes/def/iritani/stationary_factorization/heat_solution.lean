module

public import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.solution_exists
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

/-- If the polynomial family `r` vanishes at all exponents of rank less than that of `s`, then
`M(τ)r` at `s` is `r s`. -/
theorem familyValue_lead (h : SolutionData T Hc wt rk E S b deg wD) {τ : G → H} {r : G → H[X]}
    (hτ0 : τ 0 = 0) (hr : ∀ g, ¬ (g ∈ T.K ∧ T.good g) → r g = 0) (s : G)
    (hlt : ∀ g ∈ T.K, rk g < rk s → r g = 0) (z : ℤ) :
    familyValue T E S b τ r s z = if 0 ≤ z then (r s).coeff z.toNat else 0 := by
  by_cases hs : s = 0
  · rw [hs, familyValue_zero h hτ0]
  by_cases hsK : s ∈ T.K ∧ T.good s
  swap
  · rw [familyValue_eq_zero E S b τ r s hsK, hr s hsK, coeff_zero, ite_self]
  have hzero : familyValue T E S b τ (fun _ => 0) s z = 0 := by
    rw [familyValue_def, twistValue_def]
    refine finsum_eq_zero_of_forall_eq_zero fun q => ?_
    have h0 : (TwistSeries.ofFun T fun _ : G => b.repr ((0 : H[X]).coeff q.2.1) q.2.2) = 0 := by
      refine TwistSeries.ext_of_mem fun g _ _ => ?_
      rw [TwistSeries.ofFun_coeff, coeff_zero, map_zero, Finsupp.zero_apply, ite_self,
        TwistSeries.coeff_zero]
    rw [h0, mul_zero, zero_mul, TwistSeries.coeff_zero, zero_smul, ite_self]
  have h1 := familyValue_triangular h (0 : ℂ) (τ := τ) (τ' := τ) (v := fun _ => 0) (v' := r)
    hτ0 hτ0 (by rw [zero_smul, map_zero]) hs hsK (fun g hg hr => ⟨rfl, hlt g hg hr⟩) z
  rw [h1, hzero, zero_add, coeff_zero, sub_zero, zero_smul, ite_self]

/-- At one exponent the value `M(τ)v` determines `τ` and `v`, if these are known at all smaller
ranks. -/
theorem familyValue_unique_step (h : SolutionData T Hc wt rk E S b deg wD) {c : ℂ} (hc : c ≠ 0)
    {τ τ' : G → H} {v v' : G → H[X]} (hp : FactorPair T Hc wt c τ v)
    (hp' : FactorPair T Hc wt c τ' v') (s : G) (hsK : s ∈ T.K ∧ T.good s)
    (hlt : ∀ g, g ∈ T.K → rk g < rk s → τ' g = τ g ∧ v' g = v g)
    (heq : ∀ z, familyValue T E S b τ' v' s z = familyValue T E S b τ v s z) :
    τ' s = τ s ∧ v' s = v s := by
  by_cases hs : s = 0
  · rw [hs, hp.tau_zero, hp'.tau_zero, hp.v_zero, hp'.v_zero]
    exact ⟨rfl, rfl⟩
  have key := fun z => (familyValue_triangular h c hp.tau_zero hp'.tau_zero hp.v_zero hs hsK hlt
    z).symm.trans (heq z)
  constructor
  · have h1 := key (-1)
    rw [ite_eq_right (by omega), ite_eq_left rfl, add_eq_left] at h1
    exact sub_eq_zero.mp ((smul_eq_zero.mp h1).resolve_left hc)
  · refine Polynomial.coeff_injective (Finsupp.ext fun k => ?_)
    have h1 := key k
    rw [ite_eq_left (by omega), add_eq_left, Int.toNat_natCast] at h1
    exact sub_eq_zero.mp h1

/-- The projection to a face: a set of exponents which contains the summands of its elements. -/
def faceKernel (T : TwistData G) (P : G → Prop) (h0 : P 0) (hP : ∀ a b, P (a + b) → P a ∧ P b)
    (hadd : ∀ a b, P a → P b → P (a + b)) : TwistKernel T T where
  ker p q := if p = q ∧ P q then 1 else 0
  src q := {q}
  mem_src p q _ _ _ _ h := by
    by_contra h1
    exact h (ite_eq_right fun h2 => h1 (Finset.mem_singleton.mpr h2.1))
  ker_zero q _ _ := by
    by_cases hq : q = 0
    · rw [ite_eq_left ⟨hq.symm, hq ▸ h0⟩, ite_eq_left hq]
    · rw [ite_eq_right fun h => hq h.1.symm, ite_eq_right hq]
  ker_add p₁ p₂ q h1 h2 g1 g2 hq hgq := by
    by_cases h : p₁ + p₂ = q ∧ P q
    · obtain ⟨rfl, hPq⟩ := h
      obtain ⟨hP1, hP2⟩ := hP _ _ hPq
      rw [ite_eq_left hgq, ite_eq_left ⟨rfl, hPq⟩, mul_one, Finset.sum_eq_single (p₁, p₂)]
      · rw [ite_eq_left ⟨rfl, hP1⟩, ite_eq_left ⟨rfl, hP2⟩, mul_one, mul_one]
      · intro r _ hr
        by_cases hr1 : p₁ = r.1
        · have hr2 : ¬ p₂ = r.2 := fun hr2 => hr (Prod.ext hr1.symm hr2.symm)
          rw [ite_eq_right (c := p₂ = r.2 ∧ P r.2) fun h => hr2 h.1, mul_zero]
        · rw [ite_eq_right (c := p₁ = r.1 ∧ P r.1) fun h => hr1 h.1, mul_zero, zero_mul]
      · intro hn
        exact absurd ((T.mem_anti _ _).mpr ⟨h1, h2, rfl⟩) hn
    · rw [ite_eq_right h, mul_zero, ite_self]
      refine Finset.sum_eq_zero fun r hr => ?_
      obtain ⟨-, -, h3⟩ := (T.mem_anti _ _).mp hr
      by_cases hr1 : p₁ = r.1 ∧ P r.1
      · have hr2 : ¬ (p₂ = r.2 ∧ P r.2) := by
          intro hr2
          refine h ⟨by rw [hr1.1, hr2.1, h3], ?_⟩
          rw [← h3]
          exact hadd _ _ hr1.2 hr2.2
        rw [ite_eq_right hr2, mul_zero]
      · rw [ite_eq_right hr1, mul_zero, zero_mul]

/-- On a face which contains the exponents of the Novikov monomials, `M(τ)v` only depends on the
values of `τ` and `v` there. -/
theorem familyValue_congr_face (h : SolutionData T Hc wt rk E S b deg wD) (P : G → Prop)
    (h0 : P 0) (hP : ∀ a b, P (a + b) → P a ∧ P b) (hadd : ∀ a b, P a → P b → P (a + b))
    (hE : ∀ d g, (E d).coeff g ≠ 0 → P g)
    {τ τ' : G → H} {v v' : G → H[X]} (hτ : τ 0 = 0) (hτ' : τ' 0 = 0)
    (heq : ∀ g, P g → τ g = τ' g ∧ v g = v' g) (s : G) (hs : P s) (z : ℤ) :
    familyValue T E S b τ v s z = familyValue T E S b τ' v' s z := by
  by_cases hsK : s ∈ T.K ∧ T.good s
  swap
  · rw [familyValue_eq_zero E S b τ v s hsK, familyValue_eq_zero E S b τ' v' s hsK]
  let Φ := faceKernel T P h0 hP hadd
  have hco : ∀ (f : TwistSeries T) (q : G), q ∈ T.K ∧ T.good q →
      (Φ.hom f).coeff q = if P q then f.coeff q else 0 := by
    intro f q hq
    rw [Φ.hom_coeff f hq]
    show ∑ p ∈ {q}, (if p = q ∧ P q then (1 : ℂ) else 0) * f.coeff p = _
    rw [Finset.sum_singleton]
    by_cases hPq : P q
    · rw [ite_eq_left ⟨rfl, hPq⟩, ite_eq_left hPq, one_mul]
    · rw [ite_eq_right fun h => hPq h.2, ite_eq_right hPq, zero_mul]
  have key : ∀ (τ : G → H) (v : G → H[X]), τ 0 = 0 → familyValue T E S b τ v s z =
      twistValue (fun d => Φ.hom (E d)) S
        (fun i => Φ.hom (TwistSeries.ofFun T fun g => b.repr (τ g) i))
        (fun k t => Φ.hom (TwistSeries.ofFun T fun g => b.repr ((v g).coeff k) t)) z s := by
    intro τ v hτ
    rw [twistValue_push Φ (h.twistFinite τ v hτ) S z hsK, familyValue_def]
    show _ = ∑ p ∈ {s}, (if p = s ∧ P s then (1 : ℂ) else 0) • _
    rw [Finset.sum_singleton, ite_eq_left ⟨rfl, hs⟩, one_smul]
  have hcongr : ∀ F F' : G → ℂ, (∀ g, P g → F g = F' g) →
      Φ.hom (TwistSeries.ofFun T F) = Φ.hom (TwistSeries.ofFun T F') := by
    intro F F' hF
    refine TwistSeries.ext_of_mem fun q h1 h2 => ?_
    rw [hco _ q ⟨h1, h2⟩, hco _ q ⟨h1, h2⟩, TwistSeries.ofFun_coeff, TwistSeries.ofFun_coeff]
    by_cases hPq : P q
    · rw [hF q hPq]
    · rw [ite_eq_right hPq, ite_eq_right hPq]
  rw [key τ v hτ, key τ' v' hτ']
  congr 1
  · exact funext fun i => hcongr _ _ fun g hg => by rw [(heq g hg).1]
  · exact funext fun k => funext fun t => hcongr _ _ fun g hg => by rw [(heq g hg).2]

/-- Solving the heat equation inside the set of values `M(τ)v`. The exponents `gs` and `gε` are
those of an even variable and of a heat parameter, of rank more than twice that of `gs`. Suppose
that the target `W₀` satisfies `z ∂_ε W₀ = z² κ ∂_s² W₀`, that it is of the form `M(τ)v` at the
exponents without `ε`, and that for every pair the family `z ∂_ε M(τ)v - z² κ ∂_s² M(τ)v` is of the
form `M(τ)r` with `r` polynomial in `z`, up to the shift of exponents by `e₀`. Then `W₀ = M(τ)v` for
some pair. -/
theorem exists_factorPair_heat (h : SolutionData T Hc wt rk E S b deg wD) (c : ℂ) (hc : c ≠ 0)
    (hone : (1 : H) ∈ Hc 0) (gs gε e₀ : G) (hrk : 2 * rk gs < rk gε)
    (hsurj : ∀ g : G, ∃ g', g = g' + e₀)
    (hεadd : ∀ a b g, a + b = g + gε → (∃ g', a = g' + gε) ∨ ∃ g', b = g' + gε)
    (hE : ∀ d g, (E d).coeff g ≠ 0 → ¬ ∃ g', g = g' + gε) (hε0 : ¬ ∃ g', (0 : G) = g' + gε)
    (νε κ : G → ℂ) (hν : ∀ g, νε g ≠ 0) (W₀ : G → ℤ → H)
    (hW0 : ∀ z, W₀ 0 z = if z = 0 then c • (1 : H) else 0)
    (hWsupp : ∀ s, ¬ (s ∈ T.K ∧ T.good s) → ∀ z, W₀ s z = 0)
    (hWmem : ∀ s z, W₀ s z ∈ Hc (- wt s - 2 * z))
    (hWbdd : ∀ s, ∃ M : ℕ, ∀ z : ℤ, (M : ℤ) ≤ z → W₀ s z = 0)
    (hheat : ∀ g z, νε g • W₀ (g + gε) (z - 1) = κ g • W₀ (g + gs + gs) (z - 2))
    (hbase : ∃ τ v, FactorPair T Hc wt c τ v ∧
      ∀ s, (¬ ∃ g, s = g + gε) → ∀ z, familyValue T E S b τ v s z = W₀ s z)
    (hder : ∀ τ v, FactorPair T Hc wt c τ v → ∃ r : G → H[X],
      (∀ g, ¬ (g ∈ T.K ∧ T.good g) → r g = 0) ∧
      ∀ g z, familyValue T E S b τ r (g + e₀) z =
        νε g • familyValue T E S b τ v (g + gε) (z - 1) -
          κ g • familyValue T E S b τ v (g + gs + gs) (z - 2)) :
    ∃ τ v, FactorPair T Hc wt c τ v ∧ ∀ s z, familyValue T E S b τ v s z = W₀ s z := by
  refine exists_factorPair h c hc hone W₀ hW0 hWsupp hWmem hWbdd
    fun τ v hp s hsK hsg hs hlt z hz => ?_
  by_cases hfree : ∃ g, s = g + gε
  · -- a positive power of the heat parameter
    obtain ⟨g, rfl⟩ := hfree
    obtain ⟨r, hr, hder'⟩ := hder τ v hp
    have hlow : ∀ g₁, rk g₁ < rk g → ∀ z, familyValue T E S b τ r (g₁ + e₀) z = 0 := by
      intro g₁ hg₁ z
      rw [hder' g₁ z, hlt (g₁ + gε) (by rw [map_add, map_add]; omega),
        hlt (g₁ + gs + gs) (by simp only [map_add]; omega), hheat, sub_self]
    have hr0 : ∀ n : ℕ, ∀ g' ∈ T.K, rk g' < rk (g + e₀) → (rk g').toNat < n → r g' = 0 := by
      intro n
      induction n with
      | zero => exact fun g' _ _ h0 => absurd h0 (Nat.not_lt_zero _)
      | succ n ih =>
        intro g' hg' hrk' hn
        have hnn := h.rk_nonneg g' hg'
        obtain ⟨g₁, rfl⟩ := hsurj g'
        have h1 := familyValue_lead h hp.tau_zero hr (g₁ + e₀) (fun g₂ hg₂ hr₂ => by
          have hnn₂ := h.rk_nonneg g₂ hg₂
          exact ih g₂ hg₂ (hr₂.trans hrk') (by omega))
        refine Polynomial.coeff_injective (Finsupp.ext fun k => ?_)
        have h2 := h1 k
        rw [ite_eq_left (by omega), Int.toNat_natCast,
          hlow g₁ (by rw [map_add, map_add] at hrk'; omega)] at h2
        rw [← h2, coeff_zero]
    have h1 := familyValue_lead h hp.tau_zero hr (g + e₀)
      (fun g' hg' hr' => hr0 _ g' hg' hr' (Nat.lt_succ_self _)) (z + 1)
    rw [ite_eq_right (by omega), hder' g (z + 1),
      hlt (g + gs + gs) (by simp only [map_add]; omega), ← hheat g (z + 1), sub_eq_zero,
      add_sub_cancel_right] at h1
    exact ((smul_right_injective H (hν g)) h1).symm
  · -- no heat parameter: compare with the given factorization
    obtain ⟨τf, vf, hpf, hbase'⟩ := hbase
    let P : G → Prop := fun g => ¬ ∃ g', g = g' + gε
    have hP : ∀ a b, P (a + b) → P a ∧ P b := by
      refine fun a b hab => ⟨?_, ?_⟩
      · rintro ⟨g', rfl⟩
        exact hab ⟨g' + b, by rw [add_right_comm]⟩
      · rintro ⟨g', rfl⟩
        exact hab ⟨a + g', by rw [add_assoc]⟩
    have hadd : ∀ a b, P a → P b → P (a + b) := by
      rintro a b ha hb ⟨g', hg'⟩
      rcases hεadd a b g' hg' with h1 | h1
      · exact ha h1
      · exact hb h1
    let τ' : G → H := fun g => if P g then τf g else τ g
    let v' : G → H[X] := fun g => if P g then vf g else v g
    have hp' : FactorPair T Hc wt c τ' v' := by
      refine ⟨fun g => ?_, fun g k => ?_, fun g hg => ?_, fun g hg => ?_, ?_, ?_⟩
      · show (if P g then τf g else τ g) ∈ _
        split_ifs
        · exact hpf.tau_mem g
        · exact hp.tau_mem g
      · show (if P g then vf g else v g).coeff k ∈ _
        split_ifs
        · exact hpf.v_mem g k
        · exact hp.v_mem g k
      · show (if P g then τf g else τ g) = 0
        rw [hpf.tau_supp g hg, hp.tau_supp g hg, ite_self]
      · show (if P g then vf g else v g) = 0
        rw [hpf.v_supp g hg, hp.v_supp g hg, ite_self]
      · exact (ite_eq_left hε0).trans hpf.tau_zero
      · exact (ite_eq_left hε0).trans hpf.v_zero
    have hval : ∀ g, P g → ∀ z, familyValue T E S b τ' v' g z = W₀ g z := by
      intro g hg z
      rw [← hbase' g hg z]
      exact familyValue_congr_face h P hε0 hP hadd hE hp'.tau_zero hpf.tau_zero
        (fun g hg => ⟨ite_eq_left hg, ite_eq_left hg⟩) g hg z
    have hag : ∀ n : ℕ, ∀ g ∈ T.K, rk g < rk s → (rk g).toNat < n →
        τ' g = τ g ∧ v' g = v g := by
      intro n
      induction n with
      | zero => exact fun g _ _ h0 => absurd h0 (Nat.not_lt_zero _)
      | succ n ih =>
        intro g hg hrg hn
        by_cases hPg : P g
        swap
        · exact ⟨ite_eq_right hPg, ite_eq_right hPg⟩
        by_cases hgg : T.good g
        swap
        · rw [hp.tau_supp g fun h1 => hgg h1.2, hp'.tau_supp g fun h1 => hgg h1.2,
            hp.v_supp g fun h1 => hgg h1.2, hp'.v_supp g fun h1 => hgg h1.2]
          exact ⟨rfl, rfl⟩
        have hnn := h.rk_nonneg g hg
        refine familyValue_unique_step h hc hp hp' g ⟨hg, hgg⟩ (fun g₂ hg₂ hr₂ => ?_)
          fun z => by rw [hval g hPg, hlt g hrg]
        have hnn₂ := h.rk_nonneg g₂ hg₂
        exact ih g₂ hg₂ (hr₂.trans hrg) (by omega)
    have h1 := familyValue_triangular h c hp.tau_zero hp'.tau_zero hp.v_zero hs ⟨hsK, hsg⟩
      (fun g hg hr => hag _ g hg hr (Nat.lt_succ_self _)) z
    rw [hval s hfree, ite_eq_right (by omega), ite_eq_right (by omega), add_zero] at h1
    exact h1

end

end HodgeAtoms
