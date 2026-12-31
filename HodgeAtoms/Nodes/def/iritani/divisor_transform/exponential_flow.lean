module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.heat_solution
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

/-- A solution on the parameter-zero face extends along an evolution
whose right side uses only strictly lower ranks, provided its derivative
defect has a polynomial input through each prescribed rank. -/
theorem exists_factorPair_expFlow (h : SolutionData T Hc wt rk E S b deg wD) (c : ℂ) (hc : c ≠ 0)
    (hone : (1 : H) ∈ Hc 0) (gε e₀ : G)
    (hsurj : ∀ g : G, ∃ g', g = g' + e₀)
    (hεadd : ∀ a b g, a + b = g + gε → (∃ g', a = g' + gε) ∨ ∃ g', b = g' + gε)
    (hE : ∀ d g, (E d).coeff g ≠ 0 → ¬ ∃ g', g = g' + gε) (hε0 : ¬ ∃ g', (0 : G) = g' + gε)
    (νε : G → ℂ) (hν : ∀ g, νε g ≠ 0) (W₀ : G → ℤ → H)
    (hW0 : ∀ z, W₀ 0 z = if z = 0 then c • (1 : H) else 0)
    (hWsupp : ∀ s, ¬ (s ∈ T.K ∧ T.good s) → ∀ z, W₀ s z = 0)
    (hWmem : ∀ s z, W₀ s z ∈ Hc (- wt s - 2 * z))
    (hWbdd : ∀ s, ∃ M : ℕ, ∀ z : ℤ, (M : ℤ) ≤ z → W₀ s z = 0)
    (F : (G → ℤ → H) → G → ℤ → H)
    (hF : ∀ W W' g z, (∀ u, rk u < rk (g+gε) → ∀ p, W u p = W' u p) → F W g z = F W' g z)
    (hheat : ∀ g z, νε g • W₀ (g + gε) (z - 1) = F W₀ g z)
    (hbase : ∃ τ v, FactorPair T Hc wt c τ v ∧
      ∀ s, (¬ ∃ g, s = g + gε) → ∀ z, familyValue T E S b τ v s z = W₀ s z)
    (hder : ∀ τ v, FactorPair T Hc wt c τ v → ∀ bound : ℤ, ∃ r : G → H[X],
      (∀ g, ¬ (g ∈ T.K ∧ T.good g) → r g = 0) ∧
      ∀ g, rk g ≤ bound → ∀ z, familyValue T E S b τ r (g + e₀) z =
        νε g • familyValue T E S b τ v (g + gε) (z - 1) -
          F (familyValue T E S b τ v) g z) :
    ∃ τ v, FactorPair T Hc wt c τ v ∧ ∀ s z, familyValue T E S b τ v s z = W₀ s z := by
  refine exists_factorPair h c hc hone W₀ hW0 hWsupp hWmem hWbdd
    fun τ v hp s hsK hsg hs hlt z hz => ?_
  by_cases hfree : ∃ g, s = g + gε
  · -- a positive power of the heat parameter
    obtain ⟨g, rfl⟩ := hfree
    obtain ⟨r, hr, hder'⟩ := hder τ v hp (rk g)
    have hlow : ∀ g₁, rk g₁ < rk g → ∀ z, familyValue T E S b τ r (g₁ + e₀) z = 0 := by
      intro g₁ hg₁ z
      rw [hder' g₁ hg₁.le z, hlt (g₁ + gε) (by rw [map_add, map_add]; omega),
        hF _ W₀ g₁ z (fun u hu => hlt u (by rw [map_add] at hu; rw [map_add]; omega)), hheat, sub_self]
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
    rw [ite_eq_right (by omega), hder' g le_rfl (z + 1),
      hF _ W₀ g (z+1) hlt, ← hheat g (z + 1), sub_eq_zero,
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
