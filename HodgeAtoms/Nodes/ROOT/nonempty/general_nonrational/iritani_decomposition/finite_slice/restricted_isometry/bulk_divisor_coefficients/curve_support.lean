module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Data.Finsupp.Multiset
public import Mathlib.Analysis.Complex.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.product_coefficients.curve_weight_helpers

public section

open scoped Classical BigOperators

namespace HodgeAtoms.BlowupCoefficientRings

/-- Finite curve support of an evaluated product, allowing a weight bound that only gives
finiteness after fixing the insertion profile when the parameter has zero constant term. -/
theorem evaluatedProduct_curve_support
    {M : Type} [AddCommMonoid M] (wt : M →+ ℝ)
    (hpos : ∀ b : M, b ≠ 0 → 0 < wt b)
    (hfin : ∀ B : ℝ, {b : M | wt b < B}.Finite)
    {Λ J : Type} [AddCommGroup Λ] [LinearOrder J]
    (val : M → Λ) (hinj : Function.Injective val) (hadd : ∀ a b, val (a + b) = val a + val b)
    {ι : Type} [Fintype ι] [LinearOrder ι] (unit : ι)
    {D : Type} (exponent : D → Λ × ℤ) (hrange : ∀ d, (exponent d).1 ∈ Set.range val)
    (ok : D → (ι →₀ ℕ) → Prop)
    (X : (Λ × ℤ) × (J →₀ ℕ) → ℂ)
    (hX : ∀ l k m, l ∉ Set.range val → X ((l,k),m) = 0)
    (Y : ℕ → (Λ × ℤ) × (J →₀ ℕ) → ℂ)
    (hY : ∀ n l k m, l ∉ Set.range val → Y n ((l,k),m) = 0)
    (U : ι → (Λ × ℤ) × (J →₀ ℕ) → ℂ)
    (hU : ∀ i l k m, l ∉ Set.range val → U i ((l,k),m) = 0)
    (hf : ∀ b : M,
      let bounded := fun d => ∃ a : M, val a = (exponent d).1 ∧ wt a ≤ wt b
      {d | bounded d}.Finite ∨
        ((∀ i k, i ≠ unit → U i ((val 0,k),0) = 0) ∧
          ∀ p, {d | bounded d ∧ ok d p}.Finite))
    (l : Λ × ℤ) (m : J →₀ ℕ) :
    ∃ S : Finset D, ∀ d n (ψ φ : (Λ × ℤ) × (J →₀ ℕ)) (p : ι →₀ ℕ)
        (L : List ((Λ × ℤ) × (J →₀ ℕ))),
      p unit = 0 → (p.toMultiset.sort (· ≤ ·)).length = L.length →
      (exponent d, (0 : J →₀ ℕ)) + ψ + φ + L.sum = (l,m) →
      ok d p → Y n ψ ≠ 0 → X φ ≠ 0 →
      ((L.zip (p.toMultiset.sort (· ≤ ·))).map fun r => U r.2 r.1).prod ≠ 0 → d ∈ S := by
  have hzero : val 0 = 0 := by
    have h := hadd 0 0
    rw [zero_add] at h
    exact add_left_cancel (a := val 0) (by simpa using h.symm)
  have hnn : ∀ a, 0 ≤ wt a := by
    intro a
    by_cases ha : a = 0
    · simp [ha]
    exact (hpos a ha).le
  have hsum : ∀ (L : List ((Λ × ℤ) × (J →₀ ℕ))) (w : List ι), w.length = L.length →
      ((L.zip w).map fun r => U r.2 r.1).prod ≠ 0 → L.sum.1.1 ∈ Set.range val := by
    intro L
    induction L with
    | nil => exact fun _ _ _ => ⟨0,hzero⟩
    | cons a L ih =>
      intro w hlen hn
      cases w with
      | nil => simp at hlen
      | cons i w =>
        rw [List.length_cons, List.length_cons, Nat.succ.injEq] at hlen
        simp only [List.zip_cons_cons, List.map_cons, List.prod_cons, mul_ne_zero_iff] at hn
        obtain ⟨b,hb⟩ : a.1.1 ∈ Set.range val :=
          Classical.byContradiction fun h => hn.1 (hU i a.1.1 a.1.2 a.2 h)
        obtain ⟨c,hc⟩ := ih w hlen hn.2
        exact ⟨b+c, by rw [hadd, hb, hc, List.sum_cons]; rfl⟩
  have hbound : ∀ d n (ψ φ : (Λ × ℤ) × (J →₀ ℕ)) (p : ι →₀ ℕ)
      (L : List ((Λ × ℤ) × (J →₀ ℕ))),
      (p.toMultiset.sort (· ≤ ·)).length = L.length →
      (exponent d, (0 : J →₀ ℕ)) + ψ + φ + L.sum = (l,m) →
      Y n ψ ≠ 0 → X φ ≠ 0 →
      ((L.zip (p.toMultiset.sort (· ≤ ·))).map fun r => U r.2 r.1).prod ≠ 0 →
      ∃ a b, val a = (exponent d).1 ∧ val b = l.1 ∧ wt a ≤ wt b := by
    intro d n ψ φ p L hlen he hy hx hu
    obtain ⟨a,ha⟩ := hrange d
    obtain ⟨b,hb⟩ : ψ.1.1 ∈ Set.range val :=
      Classical.byContradiction fun h => hy (hY n ψ.1.1 ψ.1.2 ψ.2 h)
    obtain ⟨c,hc⟩ : φ.1.1 ∈ Set.range val :=
      Classical.byContradiction fun h => hx (hX φ.1.1 φ.1.2 φ.2 h)
    obtain ⟨e,he'⟩ := hsum L _ hlen hu
    refine ⟨a,a+b+c+e,ha,?_,?_⟩
    · rw [hadd,hadd,hadd,ha,hb,hc,he']
      exact congrArg (fun t : (Λ × ℤ) × (J →₀ ℕ) => t.1.1) he
    · rw [map_add,map_add,map_add]
      exact le_trans (le_trans (le_add_of_nonneg_right (hnn b))
        (le_add_of_nonneg_right (hnn c))) (le_add_of_nonneg_right (hnn e))
  by_cases hl : l.1 ∈ Set.range val
  · obtain ⟨b,hb⟩ := hl
    rcases hf b with h | ⟨hu0,h⟩
    · refine ⟨h.toFinset,?_⟩
      intro d n ψ φ p L _ hlen he _ hy hx hu
      obtain ⟨a,b',ha,hb',hw⟩ := hbound d n ψ φ p L hlen he hy hx hu
      rw [hinj (hb'.trans hb.symm)] at hw
      exact h.mem_toFinset.mpr ⟨a,ha,hw⟩
    obtain ⟨R,hR⟩ := curve_block_total_len_bound_of_zero_const wt hpos hfin val hinj
      hadd unit X hX Y hY U hU hu0 b l.2 m
    let prof (f : ι → Fin (R+1)) : ι →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i => (f i).val
    let candidates := fun f : ι → Fin (R+1) => (h (prof f)).toFinset
    refine ⟨Finset.univ.biUnion candidates,?_⟩
    intro d n ψ φ p L hp hlen he hok hy hx hu
    obtain ⟨a,ha⟩ := hrange d
    have he' : ((val a,(exponent d).2), (0 : J →₀ ℕ)) + ψ + φ + L.sum =
        ((val b,l.2),m) := by rw [ha,hb]; exact he
    obtain ⟨hw,hr⟩ := hR a (exponent d).2 n ψ φ p L hp hlen he' hy hx hu
    have hle : ∀ i, p i ≤ R := by
      intro i
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at hr
      exact (Finset.single_le_sum (f := fun j => p j) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i)).trans hr
    let f : ι → Fin (R+1) := fun i => ⟨p i,Nat.lt_succ_of_le (hle i)⟩
    have hprof : prof f = p := Finsupp.equivFunOnFinite.symm_apply_apply p
    refine Finset.mem_biUnion.mpr ⟨f,Finset.mem_univ _,?_⟩
    exact (h (prof f)).mem_toFinset.mpr ⟨⟨a,ha,hw⟩,hprof.symm ▸ hok⟩
  · refine ⟨∅,?_⟩
    intro d n ψ φ p L _ hlen he _ hy hx hu
    obtain ⟨_,b,_,hb,_⟩ := hbound d n ψ φ p L hlen he hy hx hu
    exact (hl ⟨b,hb⟩).elim

end HodgeAtoms.BlowupCoefficientRings
