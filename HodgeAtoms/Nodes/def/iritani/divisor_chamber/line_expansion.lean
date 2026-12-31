module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.center_descendant_input_coefficient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.degreewise_completion_continuity.stationary_substitution_finiteness.center_inverse_lambda_expansion_degree
import HodgeAtoms.Nodes.«def».iritani.center_inverse_lambda_expansion
import HodgeAtoms.Nodes.«def».iritani.center_inverse_lambda_expansion.monomial
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.center_map_jacobian.child2_expansion_unique
import HodgeAtoms.Nodes.«def».iritani.center_inverse_lambda_expansion.zero
public import HodgeAtoms.Nodes.«def».iritani.localized_borel_loop_degree
import Mathlib.Tactic
public noncomputable section

open AlgebraicGeometry AlgebraicTopology CategoryTheory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open MonoidalCategory CartesianMonoidalCategory
open scoped MonObj AlgebraicGeometry DirectSum BigOperators

namespace HodgeAtoms

/-- A normalized homogeneous restriction gives a graded descendant input and
respects the repeated odd variable relation in every Laurent mode. -/
theorem lineExpansion_data (F : Type) [TopologicalSpace F]
    {DW BW I : Type} [Zero DW] [Fintype I] (deg : DW → ℤ) (hev : ∀ d, Even (deg d))
    (θW : BW → ℤ) (degree : I → ℕ)
    (φ : Module.Basis I ℂ (OrdinaryCohomologyRing F ℂ))
    (hφ : ∀ i, ∃ c : ↥((TopCat.of F).singularCohomology
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (degree i)),
        φ i = DirectSum.of
          (fun n : ℕ => ↥((TopCat.of F).singularCohomology
            (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n)) (degree i) c) :
    letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
    letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
    ∀ (f : DW → (BW →₀ ℕ) → LocalizedBorelLoopCohomology F ℂ)
      (series : DW → (BW →₀ ℕ) → LaurentSeries (LaurentPolynomial (OrdinaryCohomologyRing F ℂ))),
    f 0 0 = 1 →
    (∀ d m, (∃ j, Odd (θW j) ∧ 1 < m j) → f d m = 0) →
    (∀ d m, f d m ∈ localizedBorelLoopDegree F ℂ
      (-deg d - m.sum (fun j n => (n : ℤ) * θW j))) →
    (∀ d m, CenterInverseLambdaExpansion F (f d m) (series d m)) →
    (∀ d m c k i, φ.repr (((series d m).coeff c).coeff k) i ≠ 0 →
      (degree i : ℤ) + 2 * k - 2 * c = -deg d - m.sum (fun j n => (n : ℤ) * θW j)) ∧
    (∀ i, φ.repr 1 i ≠ 0 → Even (degree i)) ∧
    (∀ i n k, centerDescendantInputCoefficient φ series i n k 0 0 = 0) ∧
    (∀ (b : I ×ₗ (ℕ ×ₗ ℤ)) d m, centerDescendantInputCoefficient φ series
      (ofLex b).1 (ofLex (ofLex b).2).1 (ofLex (ofLex b).2).2 d m ≠ 0 →
        (2 - (degree (ofLex b).1 : ℤ) - 2 * ((ofLex (ofLex b).2).1 : ℤ)) -
            2 * (ofLex (ofLex b).2).2 =
          deg d + m.sum (fun j n => (n : ℤ) * θW j) ∧
        (Odd (degree (ofLex b).1 : ℤ) ↔ Odd (m.sum fun j n => (n : ℤ) * θW j)))
    ∧ (∀ d m, (∃ j, Odd (θW j) ∧ 1 < m j) → series d m = 0) := by
  classical
  letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
  letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
  intro f series hf0 hodd hmem he
  have hcomp (u : OrdinaryCohomologyRing F ℂ) (i : I)
      (h : φ.repr u i ≠ 0) : u (degree i) ≠ 0 := by
    have hpure : ∀ j q, q ≠ degree j → (φ j) q = 0 := by
      intro j q hq
      obtain ⟨a, ha⟩ := hφ j
      rw [ha]
      exact DirectSum.of_eq_of_ne _ _ _ hq
    intro hzero
    let S : Finset I := Finset.univ.filter (fun j => degree j = degree i)
    let v : OrdinaryCohomologyRing F ℂ := ∑ j ∈ S, φ.repr u j • φ j
    have hv_q : ∀ q, q ≠ degree i → v q = 0 := by
      intro q hq
      change (∑ j ∈ S, φ.repr u j • φ j) q = 0
      rw [DFinsupp.finsetSum_apply]
      apply Finset.sum_eq_zero
      intro j hj
      have hdeg : degree j = degree i := (Finset.mem_filter.mp hj).2
      rw [DirectSum.smul_apply]
      have hqj : q ≠ degree j := by omega
      rw [hpure j q hqj, smul_zero]
    have hv_deg : v (degree i) = 0 := by
      have hsum_eval : u (degree i) = ∑ j : I, φ.repr u j • (φ j (degree i)) := by
        conv_lhs => rw [← φ.sum_repr u]
        change (∑ j : I, φ.repr u j • φ j) (degree i) = _
        rw [DFinsupp.finsetSum_apply]
        apply Finset.sum_congr rfl
        intro j _
        rw [DirectSum.smul_apply]
      have hfilter : ∑ j : I, φ.repr u j • (φ j (degree i)) =
          ∑ j ∈ S, φ.repr u j • (φ j (degree i)) := by
        symm
        rw [show S = Finset.univ.filter (fun j => degree j = degree i) from rfl, Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro j _
        by_cases hdeg : degree j = degree i
        · simp [hdeg]
        · have hqj : degree i ≠ degree j := Ne.symm hdeg
          rw [if_neg hdeg, hpure j (degree i) hqj, smul_zero]
      have hv_eval : v (degree i) = ∑ j ∈ S, φ.repr u j • (φ j (degree i)) := by
        change (∑ j ∈ S, φ.repr u j • φ j) (degree i) = _
        rw [DFinsupp.finsetSum_apply]
        apply Finset.sum_congr rfl
        intro j _
        rw [DirectSum.smul_apply]
      rw [hv_eval, ← hfilter, ← hsum_eval, hzero]
    have hv_zero : v = 0 := by
      apply DFinsupp.ext
      intro q
      by_cases hq : q = degree i
      · subst hq
        exact hv_deg
      · exact hv_q q hq
    have hrepr_zero : φ.repr v = 0 := by rw [hv_zero, map_zero]
    have hrepr_v : φ.repr v i = φ.repr u i := by
      have hmapv : φ.repr v = ∑ j ∈ S, φ.repr u j • φ.repr (φ j) := by
        simp [v, map_sum, map_smul]
      rw [hmapv]
      rw [Finsupp.finsetSum_apply]
      have hi_mem : i ∈ S := by simp [S]
      rw [Finset.sum_eq_single i]
      · rw [Module.Basis.repr_self]
        simp
      · intro j hj hji
        rw [Module.Basis.repr_self]
        simp [Finsupp.single_apply, hji]
      · intro hnot
        exact absurd hi_mem hnot
    have : φ.repr u i = 0 := by
      have := congrArg (fun f : I →₀ ℂ => f i) hrepr_zero
      simpa [hrepr_v] using this
    exact h this
  have hrepr : ∀ d m c k i, φ.repr (((series d m).coeff c).coeff k) i ≠ 0 →
      (degree i : ℤ) + 2 * k - 2 * c = -deg d - m.sum (fun j n => (n : ℤ) * θW j) :=
    fun d m c k i h => centerInverseLambdaExpansion_coeff_degree_eq F _ _ _ (hmem d m)
      (he d m) c k (degree i) (hcomp _ i h)
  have ha00 : ∀ i n k, centerDescendantInputCoefficient φ series i n k 0 0 = 0 := by
    intro i n k
    have hexp00 := he 0 0
    rw [hf0] at hexp00
    have hmono : CenterInverseLambdaExpansion F (1 : LocalizedBorelLoopCohomology F ℂ)
        (HahnSeries.single (0 : ℤ) (1 : LaurentPolynomial (OrdinaryCohomologyRing F ℂ))) := by
      have h := centerInverseLambdaExpansion_monomial F (1 : OrdinaryCohomologyRing F ℂ) 0
      simpa using h
    have huniq : series 0 0 =
        HahnSeries.single (0 : ℤ) (1 : LaurentPolynomial (OrdinaryCohomologyRing F ℂ)) :=
      centerInverseLambdaExpansion_unique F _ _ _ hexp00 hmono
    have hcoef : ∀ (j m : ℤ),
        ((HahnSeries.single (0 : ℤ) (1 : LaurentPolynomial (OrdinaryCohomologyRing F ℂ))).coeff j).coeff m =
          if j = 0 ∧ m = 0 then (1 : OrdinaryCohomologyRing F ℂ) else 0 := by
      intro j m
      by_cases hj : j = 0
      · subst hj
        by_cases hm : m = 0
        · subst hm
          simp
        · simp [hm]
      · simp [hj]
    have hval : (((HahnSeries.single (0 : ℤ)
          (1 : LaurentPolynomial (OrdinaryCohomologyRing F ℂ))).coeff (-k)).coeff ((n : ℤ) - 1)) =
        if n = 1 ∧ k = 0 then (1 : OrdinaryCohomologyRing F ℂ) else 0 := by
      rw [hcoef (-k) ((n : ℤ) - 1)]
      have hcond : (-k = 0 ∧ (n : ℤ) - 1 = 0) ↔ (n = 1 ∧ k = 0) := by
        omega
      by_cases h : n = 1 ∧ k = 0
      · rw [if_pos (hcond.mpr h), if_pos h]
      · rw [if_neg (fun h' => h (hcond.mp h')), if_neg h]
    rw [centerDescendantInputCoefficient_apply, huniq, hval]
    by_cases h : n = 1 ∧ k = 0
    · simp [h]
    · simp [h]
  refine ⟨hrepr, ?_, ha00, ?_, ?_⟩
  · intro i h
    have h1 := hcomp 1 i h
    by_contra h2
    refine h1 ?_
    rw [DirectSum.one_def]
    exact DirectSum.of_eq_of_ne _ _ _ fun h0 => h2 (by rw [h0]; exact Even.zero)
  · intro b d m ha
    have hdm : ¬(d = 0 ∧ m = 0) := by
      rintro ⟨rfl, rfl⟩
      exact ha (ha00 _ _ _)
    rw [centerDescendantInputCoefficient_apply] at ha
    split_ifs at ha with hc
    · exact absurd ⟨hc.1, hc.2.1⟩ hdm
    · rw [sub_zero] at ha
      have h := hrepr d m _ _ _ ha
      obtain ⟨t, ht⟩ := hev d
      simp only [Int.odd_iff]
      omega
  · intro d m hm
    have h := he d m
    rw [hodd d m hm] at h
    exact centerInverseLambdaExpansion_unique F _ _ _ h (centerInverseLambdaExpansion_zero F)

end HodgeAtoms
