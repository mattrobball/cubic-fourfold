module

public meta import HodgeAtoms.Blueprint.Attr
import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.countable_super_polynomial_algebra_public.monomialBidegree

@[expose] public section

namespace HodgeAtoms.BlowupCoefficientRings

@[blueprint "blowup_xtilde_cone_substitution_cutoff"]
theorem cxTildeConeSubstitutionCutoff
    {A : Type} [AddCommGroup A]
    (QW : AddSubmonoid (A × (Fin 3 → ℤ)))
    (hQW_coord2 : ∀ q ∈ QW, q.2 2 = 0)
    (he2 : (0, ![0, 1, 0]) ∈ QW)
    (eQW : QW →+ ℝ)
    (heQW_nonneg : ∀ q : QW, 0 ≤ eQW q)
    (he2_pos : 0 < eQW ⟨(0, ![0, 1, 0]), he2⟩)
    (hfin_QW : ∀ B : ℝ, ({q : QW | eQW q < B}).Finite)
    (degL : (A × (Fin 3 → ℤ)) →+ ℤ)
    (r : ℕ) (hr : 2 ≤ r)
    (hdeg_g1 : degL (0, ![0, 1, -1]) = 2 * ((r : ℤ) - 1))
    (hdeg_g2 : degL (0, ![0, 0, 1]) = 2)
    (φXtilde : (A × (Fin 3 → ℤ)) →+ ℝ)
    (d : {a : ℕ // 0 < a} → ℕ)
    (w : ℤ) (N : ℕ) :
    let E : Type := {a : {n : ℕ // 0 < n} // Even (d a)}
    let O : Type := {a : {n : ℕ // 0 < n} // Odd (d a)}
    ∃ K : ℕ, ∀ (j : ℕ) (c : A × (Fin 3 → ℤ)) (mb : (E →₀ ℕ) × Finset O),
      c ∈ QW ⊔ AddSubmonoid.closure {(0, ![0, 1, -1])} ⊔ AddSubmonoid.closure {(0, ![0, 0, 1])} →
      ∀ (hcπ : (c.1, ![c.2 0, c.2 1 + c.2 2, 0]) ∈ QW),
      (j : ℤ) * 2 + degL c + (CountableSuperPolynomialAlgebra.monomialBidegree d mb).1 = w →
      ((∀ a : E, (a.1.1 ≤ N + 1 → mb.1 a < N + 1) ∧ (N + 1 < a.1.1 → mb.1 a = 0)) ∧
       (∀ a ∈ mb.2, a.1.1 ≤ N + 1 ∧ 0 < N)) →
      eQW ⟨_, hcπ⟩ < ((N + 1 : ℕ) : ℝ) →
      φXtilde c < ((K + 1 : ℕ) : ℝ) := by
  have hcone : ∀ {x : A × (Fin 3 → ℤ)},
      x ∈ QW ⊔ AddSubmonoid.closure {(0, ![0, 1, -1])} ⊔
        AddSubmonoid.closure {(0, ![0, 0, 1])} →
      ∃ (q : QW) (α β : ℕ), x = q.1 + α • (0, ![0, 1, -1]) + β • (0, ![0, 0, 1]) := by
    intro x hx
    rw [AddSubmonoid.mem_sup] at hx
    rcases hx with ⟨y, hy, z₂, hz₂, rfl⟩
    rw [AddSubmonoid.mem_sup] at hy
    rcases hy with ⟨q, hq, z₁, hz₁, rfl⟩
    rw [AddSubmonoid.mem_closure_singleton] at hz₁ hz₂
    rcases hz₁ with ⟨α, rfl⟩
    rcases hz₂ with ⟨β, rfl⟩
    exact ⟨⟨q, hq⟩, α, β, rfl⟩
  have hproj : ∀ (c : A × (Fin 3 → ℤ)) (q : QW) (α β : ℕ),
      c = q.1 + α • (0, ![0, 1, -1]) + β • (0, ![0, 0, 1]) →
      (c.1, ![c.2 0, c.2 1 + c.2 2, 0]) = q.1 + β • (0, ![0, 1, 0]) := by
    intro c q α β rfl
    have hq2 : q.1.2 2 = 0 := hQW_coord2 q.1 q.2
    refine Prod.ext ?_ ?_
    · simp
    · funext i
      fin_cases i <;> simp [Matrix.vecHead, Matrix.vecTail, hq2]
  have hbulk : Set.Finite {mb : (({a : {n : ℕ // 0 < n} // Even (d a)} →₀ ℕ) × Finset {a : {n : ℕ // 0 < n} // Odd (d a)}) |
      (∀ a : {a : {n : ℕ // 0 < n} // Even (d a)},
        (a.1.1 ≤ N + 1 → mb.1 a < N + 1) ∧ (N + 1 < a.1.1 → mb.1 a = 0)) ∧
      (∀ a ∈ mb.2, a.1.1 ≤ N + 1 ∧ 0 < N)} := by
    classical
    let enc : ((({a : {n : ℕ // 0 < n} // Even (d a)} →₀ ℕ) ×
        Finset {a : {n : ℕ // 0 < n} // Odd (d a)}) →
          (Fin (N + 2) → Fin (N + 1)) × Finset (Fin (N + 2))) :=
        fun mb =>
          (fun i => if h : ∃ h0 : 0 < i.1, Even (d ⟨i.1, h0⟩) then
              if hlt : mb.1 ⟨⟨i.1, h.1⟩, h.2⟩ < N + 1 then ⟨mb.1 ⟨⟨i.1, h.1⟩, h.2⟩, hlt⟩ else 0
            else 0,
           Finset.univ.filter fun i : Fin (N + 2) =>
             ∃ (h0 : 0 < i.1) (ho : Odd (d ⟨i.1, h0⟩)),
               (⟨⟨i.1, h0⟩, ho⟩ : {a : {n : ℕ // 0 < n} // Odd (d a)}) ∈ mb.2)
    have hinj : Set.InjOn enc {mb : (({a : {n : ℕ // 0 < n} // Even (d a)} →₀ ℕ) ×
        Finset {a : {n : ℕ // 0 < n} // Odd (d a)}) |
        (∀ a : {a : {n : ℕ // 0 < n} // Even (d a)},
          (a.1.1 ≤ N + 1 → mb.1 a < N + 1) ∧ (N + 1 < a.1.1 → mb.1 a = 0)) ∧
        (∀ a ∈ mb.2, a.1.1 ≤ N + 1 ∧ 0 < N)} := by
      intro x hx y hy hxy
      have h1 := congrArg Prod.fst hxy
      have h2 := congrArg Prod.snd hxy
      apply Prod.ext
      · ext a
        by_cases hle : a.1.1 ≤ N + 1
        · let i : Fin (N + 2) := ⟨a.1.1, Nat.lt_succ_of_le hle⟩
          have hi := congrFun h1 i
          have hex : ∃ h0 : 0 < i.1, Even (d ⟨i.1, h0⟩) := ⟨a.1.2, a.2⟩
          have hxlt : x.1 a < N + 1 := (hx.1 a).1 hle
          have hylt : y.1 a < N + 1 := (hy.1 a).1 hle
          simp only [enc, i, hex, ↓reduceDIte] at hi
          change (if h : x.1 a < N + 1 then ⟨x.1 a, h⟩ else (0 : Fin (N + 1))) =
            (if h : y.1 a < N + 1 then ⟨y.1 a, h⟩ else (0 : Fin (N + 1))) at hi
          simp only [hxlt, hylt, ↓reduceDIte] at hi
          exact congrArg Fin.val hi
        · have hgt : N + 1 < a.1.1 := Nat.lt_of_not_ge hle
          rw [(hx.1 a).2 hgt, (hy.1 a).2 hgt]
      · ext a
        constructor <;> intro ha
        · have hle : a.1.1 ≤ N + 1 := (hx.2 a ha).1
          let i : Fin (N + 2) := ⟨a.1.1, Nat.lt_succ_of_le hle⟩
          have hi : i ∈ (enc x).2 := by
            simp only [enc, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨a.1.2, a.2, ha⟩
          rw [h2] at hi
          simp only [enc, Finset.mem_filter, Finset.mem_univ, true_and] at hi
          rcases hi with ⟨_, _, hy'⟩
          exact hy'
        · have hle : a.1.1 ≤ N + 1 := (hy.2 a ha).1
          let i : Fin (N + 2) := ⟨a.1.1, Nat.lt_succ_of_le hle⟩
          have hi : i ∈ (enc y).2 := by
            simp only [enc, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨a.1.2, a.2, ha⟩
          rw [← h2] at hi
          simp only [enc, Finset.mem_filter, Finset.mem_univ, true_and] at hi
          rcases hi with ⟨_, _, hx'⟩
          exact hx'
    exact Set.Finite.of_finite_image (Set.toFinite _) hinj
  classical
  intro E O
  obtain ⟨Bβ, hBβ⟩ := exists_nat_gt (((N + 1 : ℕ) : ℝ) / eQW ⟨(0, ![0, 1, 0]), he2⟩)
  have hSπ : ({q : QW | eQW q < ((N + 1 : ℕ) : ℝ)}).Finite := hfin_QW _
  obtain ⟨Dπ, hDπ⟩ := (hSπ.image fun q : QW => degL q.1).bddBelow
  obtain ⟨Mπ, hMπ⟩ := (hSπ.image fun q : QW => φXtilde q.1).bddAbove
  obtain ⟨Dmb, hDmb⟩ :=
    (hbulk.image fun mb => (CountableSuperPolynomialAlgebra.monomialBidegree d mb).1).bddBelow
  have hdeg_lower : ∀ (p : QW), eQW p < ((N + 1 : ℕ) : ℝ) → Dπ ≤ degL p.1 :=
    fun p hp => hDπ (Set.mem_image_of_mem _ hp)
  have hφ_upper : ∀ (p : QW), eQW p < ((N + 1 : ℕ) : ℝ) → φXtilde p.1 ≤ Mπ :=
    fun p hp => hMπ (Set.mem_image_of_mem _ hp)
  have hdeg_mb : ∀ mb, mb ∈ {mb : (({a : {n : ℕ // 0 < n} // Even (d a)} →₀ ℕ) ×
      Finset {a : {n : ℕ // 0 < n} // Odd (d a)}) |
      (∀ a : {a : {n : ℕ // 0 < n} // Even (d a)},
        (a.1.1 ≤ N + 1 → mb.1 a < N + 1) ∧ (N + 1 < a.1.1 → mb.1 a = 0)) ∧
      (∀ a ∈ mb.2, a.1.1 ≤ N + 1 ∧ 0 < N)} →
      Dmb ≤ (CountableSuperPolynomialAlgebra.monomialBidegree d mb).1 :=
    fun mb hm => hDmb (Set.mem_image_of_mem _ hm)
  have he2_eq : ((0, ![0, 1, 0]) : A × (Fin 3 → ℤ)) =
      ((0, ![0, 1, -1]) : A × (Fin 3 → ℤ)) + ((0, ![0, 0, 1]) : A × (Fin 3 → ℤ)) := by
    refine Prod.ext ?_ ?_
    · simp
    · funext i
      fin_cases i <;> rfl
  have hdeg_e2 : degL ((0, ![0, 1, 0]) : A × (Fin 3 → ℤ)) = 2 * (r : ℤ) := by
    rw [he2_eq, map_add, hdeg_g1, hdeg_g2]
    ring
  set Dq : ℤ := Dπ - (Bβ : ℤ) * (2 * (r : ℤ)) with hDq
  set Bα : ℕ := (w - Dq - Dmb).toNat with hBα
  set Cφ : ℝ := Mπ + (Bβ : ℝ) * |φXtilde ((0, ![0, 1, 0]) : A × (Fin 3 → ℤ))| +
    (Bα : ℝ) * |φXtilde ((0, ![0, 1, -1]) : A × (Fin 3 → ℤ))| +
    (Bβ : ℝ) * |φXtilde ((0, ![0, 0, 1]) : A × (Fin 3 → ℤ))| with hCφ
  obtain ⟨K0, hK0⟩ := exists_nat_gt Cφ
  refine ⟨K0, ?_⟩
  intro j c mb hc hcπ hdeg hmb hweight
  obtain ⟨q, α, β, hdecomp⟩ := hcone hc
  have hproj_eq := hproj c q α β hdecomp
  have hsub : (⟨(c.1, ![c.2 0, c.2 1 + c.2 2, 0]), hcπ⟩ : QW) =
      q + β • (⟨(0, ![0, 1, 0]), he2⟩ : QW) :=
    Subtype.ext hproj_eq
  have hEQ : eQW (⟨(c.1, ![c.2 0, c.2 1 + c.2 2, 0]), hcπ⟩ : QW) =
      eQW q + (β : ℝ) * eQW ⟨(0, ![0, 1, 0]), he2⟩ := by
    rw [hsub, map_add, map_nsmul, nsmul_eq_mul]
  have hβ_real : (β : ℝ) * eQW ⟨(0, ![0, 1, 0]), he2⟩ < (((N + 1 : ℕ)) : ℝ) := by
    have h2 := heQW_nonneg q
    rw [hEQ] at hweight
    linarith
  have hβ_lt : (β : ℝ) < ((N + 1 : ℕ) : ℝ) / eQW ⟨(0, ![0, 1, 0]), he2⟩ := by
    rw [lt_div_iff₀ he2_pos]
    exact hβ_real
  have hβ_le : β ≤ Bβ := by
    have hlt : (β : ℝ) < (Bβ : ℝ) := lt_trans hβ_lt hBβ
    exact_mod_cast hlt.le
  have hdeg_c : degL c = degL q.1 + (α : ℤ) * (2 * ((r : ℤ) - 1)) + (β : ℤ) * 2 := by
    rw [hdecomp, map_add, map_add, map_nsmul, map_nsmul, hdeg_g1, hdeg_g2]
    simp only [nsmul_eq_mul]
  have hdeg_π : degL (c.1, ![c.2 0, c.2 1 + c.2 2, 0]) =
      degL q.1 + (β : ℤ) * (2 * (r : ℤ)) := by
    conv_lhs => rw [hproj_eq]
    rw [map_add, map_nsmul, hdeg_e2]
    simp only [nsmul_eq_mul]
  have hπ_deg_ge : Dπ ≤ degL (c.1, ![c.2 0, c.2 1 + c.2 2, 0]) := hdeg_lower _ hweight
  have hDq_le : Dq ≤ degL q.1 := by
    have hβZ : (β : ℤ) ≤ (Bβ : ℤ) := by exact_mod_cast hβ_le
    have hrnn : (0 : ℤ) ≤ 2 * (r : ℤ) := by
      have : (0 : ℤ) ≤ (r : ℤ) := by exact_mod_cast Nat.zero_le r
      omega
    have hmul_le : (β : ℤ) * (2 * (r : ℤ)) ≤ (Bβ : ℤ) * (2 * (r : ℤ)) :=
      mul_le_mul_of_nonneg_right hβZ hrnn
    rw [hDq]
    linarith [hdeg_π, hπ_deg_ge, hmul_le]
  have hdeg_mb_ge : Dmb ≤ (CountableSuperPolynomialAlgebra.monomialBidegree d mb).1 :=
    hdeg_mb _ hmb
  have hC : (α : ℤ) * (2 * ((r : ℤ) - 1)) ≤ w - Dq - Dmb := by
    have hjnn : (0 : ℤ) ≤ (j : ℤ) * 2 := by
      have : (0 : ℤ) ≤ (j : ℤ) := by exact_mod_cast Nat.zero_le j
      omega
    have hβnn : (0 : ℤ) ≤ (β : ℤ) * 2 := by
      have : (0 : ℤ) ≤ (β : ℤ) := by exact_mod_cast Nat.zero_le β
      omega
    linarith [hdeg, hdeg_c, hDq_le, hdeg_mb_ge, hjnn, hβnn]
  have hα_le : α ≤ Bα := by
    have hrZ : (2 : ℤ) ≤ (r : ℤ) := by exact_mod_cast hr
    have h2le : (2 : ℤ) ≤ 2 * ((r : ℤ) - 1) := by omega
    have hαnn : (0 : ℤ) ≤ (α : ℤ) := by exact_mod_cast Nat.zero_le α
    have h2α : (2 : ℤ) * (α : ℤ) ≤ (α : ℤ) * (2 * ((r : ℤ) - 1)) := by
      calc (2 : ℤ) * (α : ℤ) = (α : ℤ) * 2 := by ring
        _ ≤ (α : ℤ) * (2 * ((r : ℤ) - 1)) := mul_le_mul_of_nonneg_left h2le hαnn
    have hαC : (α : ℤ) ≤ w - Dq - Dmb := by omega
    rw [hBα]
    omega
  have hφ_c : φXtilde c =
      φXtilde q.1 + (α : ℝ) * φXtilde ((0, ![0, 1, -1]) : A × (Fin 3 → ℤ)) +
        (β : ℝ) * φXtilde ((0, ![0, 0, 1]) : A × (Fin 3 → ℤ)) := by
    rw [hdecomp, map_add, map_add, map_nsmul, map_nsmul]
    simp only [nsmul_eq_mul]
  have hφ_π : φXtilde (c.1, ![c.2 0, c.2 1 + c.2 2, 0]) =
      φXtilde q.1 + (β : ℝ) * φXtilde ((0, ![0, 1, 0]) : A × (Fin 3 → ℤ)) := by
    conv_lhs => rw [hproj_eq]
    rw [map_add, map_nsmul]
    simp only [nsmul_eq_mul]
  have hφπ_le : φXtilde (c.1, ![c.2 0, c.2 1 + c.2 2, 0]) ≤ Mπ := hφ_upper _ hweight
  have hαR : (α : ℝ) ≤ (Bα : ℝ) := by exact_mod_cast hα_le
  have hβR : (β : ℝ) ≤ (Bβ : ℝ) := by exact_mod_cast hβ_le
  have htα : (α : ℝ) * φXtilde ((0, ![0, 1, -1]) : A × (Fin 3 → ℤ)) ≤
      (Bα : ℝ) * |φXtilde ((0, ![0, 1, -1]) : A × (Fin 3 → ℤ))| := by
    calc (α : ℝ) * φXtilde ((0, ![0, 1, -1]) : A × (Fin 3 → ℤ))
        ≤ (α : ℝ) * |φXtilde ((0, ![0, 1, -1]) : A × (Fin 3 → ℤ))| :=
          mul_le_mul_of_nonneg_left (le_abs_self _) (Nat.cast_nonneg _)
      _ ≤ (Bα : ℝ) * |φXtilde ((0, ![0, 1, -1]) : A × (Fin 3 → ℤ))| :=
          mul_le_mul_of_nonneg_right hαR (abs_nonneg _)
  have htβ : (β : ℝ) * φXtilde ((0, ![0, 0, 1]) : A × (Fin 3 → ℤ)) ≤
      (Bβ : ℝ) * |φXtilde ((0, ![0, 0, 1]) : A × (Fin 3 → ℤ))| := by
    calc (β : ℝ) * φXtilde ((0, ![0, 0, 1]) : A × (Fin 3 → ℤ))
        ≤ (β : ℝ) * |φXtilde ((0, ![0, 0, 1]) : A × (Fin 3 → ℤ))| :=
          mul_le_mul_of_nonneg_left (le_abs_self _) (Nat.cast_nonneg _)
      _ ≤ (Bβ : ℝ) * |φXtilde ((0, ![0, 0, 1]) : A × (Fin 3 → ℤ))| :=
          mul_le_mul_of_nonneg_right hβR (abs_nonneg _)
  have htβneg : -(β : ℝ) * φXtilde ((0, ![0, 1, 0]) : A × (Fin 3 → ℤ)) ≤
      (Bβ : ℝ) * |φXtilde ((0, ![0, 1, 0]) : A × (Fin 3 → ℤ))| := by
    calc -(β : ℝ) * φXtilde ((0, ![0, 1, 0]) : A × (Fin 3 → ℤ))
        = (β : ℝ) * (-φXtilde ((0, ![0, 1, 0]) : A × (Fin 3 → ℤ))) := by ring
      _ ≤ (β : ℝ) * |φXtilde ((0, ![0, 1, 0]) : A × (Fin 3 → ℤ))| :=
          mul_le_mul_of_nonneg_left (neg_le_abs _) (Nat.cast_nonneg _)
      _ ≤ (Bβ : ℝ) * |φXtilde ((0, ![0, 1, 0]) : A × (Fin 3 → ℤ))| :=
          mul_le_mul_of_nonneg_right hβR (abs_nonneg _)
  have hCφle : φXtilde c ≤ Cφ := by
    rw [hCφ]
    linarith [hφ_c, hφ_π, hφπ_le, htα, htβ, htβneg]
  have hK : Cφ < ((K0 + 1 : ℕ) : ℝ) := by
    have hlt : (K0 : ℝ) < ((K0 + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.lt_succ_self K0
    linarith [hK0]
  linarith [hCφle, hK]

end HodgeAtoms.BlowupCoefficientRings
