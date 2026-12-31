module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.api
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.raw_term.api
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.raw_term
import HodgeAtoms.Nodes.«def».iritani.divisor_shifted_fourier_solution_value.uniqueness

public section

open AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

namespace HodgeAtoms

section RawTerm

variable {A H D I L J : Type*} [CommRing A] [Algebra ℚ A] [Ring H] [Module A H]
  [Zero D] [LinearOrder I] [LinearOrder J]

/-- The raw summand of a pointwise finite sum of positive inputs is the finite sum of the raw
summands. -/
private theorem rawTerm_finsum [AddCommMonoid L] (bulkDegree : J → ℤ) (exponent : D → L)
    (character : D → A) (b : Module.Basis I A H) (deg : I → ℕ) (B : H ≃ₗ[A] Module.Dual A H)
    (cor : D → ℕ → List H → Module.Dual A H) (τ : L → (J →₀ ℕ) → H) {T : Type}
    (v : T → L → (J →₀ ℕ) → Polynomial H)
    (hv : ∀ l m, {t : T | v t l m ≠ 0}.Finite) (l : L) (m : J →₀ ℕ) (z : ℤ)
    (s : D × ℕ × I × (L × (J →₀ ℕ)) × List (I × (L × (J →₀ ℕ)))) :
    ordinaryFourierSolutionRawTerm bulkDegree exponent character b deg B cor τ
        (fun l m => ∑ᶠ t, v t l m) l m z s =
      ∑ᶠ t, ordinaryFourierSolutionRawTerm bulkDegree exponent character b deg B cor τ
        (v t) l m z s := by
  obtain ⟨d, k, a, ⟨x, n⟩, factors⟩ := s
  have hzero : ∀ w : L → (J →₀ ℕ) → Polynomial H, w x n = 0 →
      ordinaryFourierSolutionRawTerm bulkDegree exponent character b deg B cor τ w l m z
        (d, k, a, (x, n), factors) = 0 := by
    intro w hw
    simp only [ordinaryFourierSolutionRawTerm_def]
    split_ifs
    · rfl
    · simp [hw]
  have hsuppT : Function.support (fun t => ordinaryFourierSolutionRawTerm bulkDegree exponent
        character b deg B cor τ (v t) l m z (d, k, a, (x, n), factors)) ⊆
      ↑((hv x n).toFinset) := by
    intro t ht
    rw [Function.mem_support] at ht
    have hvne : v t x n ≠ 0 := fun h0 => ht (hzero (v t) h0)
    exact Finset.mem_coe.mpr (by simpa using hvne)
  have hRHS : (∑ᶠ t, ordinaryFourierSolutionRawTerm bulkDegree exponent character b deg B cor τ
        (v t) l m z (d, k, a, (x, n), factors)) =
      ∑ t ∈ (hv x n).toFinset, ordinaryFourierSolutionRawTerm bulkDegree exponent character
        b deg B cor τ (v t) l m z (d, k, a, (x, n), factors) :=
    finsum_eq_sum_of_support_subset _ hsuppT
  have hpoly : (∑ᶠ t, v t x n) = ∑ t ∈ (hv x n).toFinset, v t x n :=
    finsum_eq_sum_of_support_subset _ (by simp [Set.Finite.coe_toFinset])
  have happ : ((∑ t ∈ (hv x n).toFinset, b.repr ((v t x n).coeff k)) a) =
      ∑ t ∈ (hv x n).toFinset, (b.repr ((v t x n).coeff k)) a := by
    classical
    induction (hv x n).toFinset using Finset.induction_on with
    | empty => simp
    | insert t s ht ih => simp [Finset.sum_insert ht, Finsupp.add_apply, ih]
  have hguard : ∀ w : L → (J →₀ ℕ) → Polynomial H,
      (exponent d + (((x, n) :: factors.map Prod.snd).map Prod.fst).sum ≠ l ∨
        (((x, n) :: factors.map Prod.snd).map Prod.snd).sum ≠ m ∨ (k : ℤ) < z ∨
        ¬ (factors.map Prod.fst).Pairwise (· ≤ ·) ∨
        (∃ j, Odd (bulkDegree j) ∧ 1 < m j)) →
      ordinaryFourierSolutionRawTerm bulkDegree exponent character b deg B cor τ w l m z
        (d, k, a, (x, n), factors) = 0 := by
    intro w hg
    simp only [ordinaryFourierSolutionRawTerm_def]
    exact ite_eq_left hg
  by_cases hg : exponent d + (((x, n) :: factors.map Prod.snd).map Prod.fst).sum ≠ l ∨
      (((x, n) :: factors.map Prod.snd).map Prod.snd).sum ≠ m ∨ (k : ℤ) < z ∨
      ¬ (factors.map Prod.fst).Pairwise (· ≤ ·) ∨
      (∃ j, Odd (bulkDegree j) ∧ 1 < m j)
  · rw [hRHS, hguard _ hg]
    exact (Finset.sum_eq_zero fun t _ => hguard (v t) hg).symm
  · rw [hRHS]
    simp only [ordinaryFourierSolutionRawTerm_def]
    split_ifs with hg2
    · exact absurd hg2 hg
    · rw [hpoly, Polynomial.finsetSum_coeff, map_sum, happ, ← Finset.sum_smul]
      congr 1
      rw [Finset.sum_mul, Finset.mul_sum]

/-- A nonzero raw summand exhibits exponent and monomial positions adding up to the output,
with the input and the parameter nonzero at those positions. -/
private theorem rawTerm_ne_zero_data [AddCommMonoid L] (bulkDegree : J → ℤ) (exponent : D → L)
    (character : D → A) (b : Module.Basis I A H) (deg : I → ℕ) (B : H ≃ₗ[A] Module.Dual A H)
    (cor : D → ℕ → List H → Module.Dual A H) (τ : L → (J →₀ ℕ) → H)
    (v : L → (J →₀ ℕ) → Polynomial H) (l : L) (m : J →₀ ℕ) (z : ℤ)
    (d : D) (k : ℕ) (a : I) (x : L) (n : J →₀ ℕ) (factors : List (I × (L × (J →₀ ℕ)))) :
    ordinaryFourierSolutionRawTerm bulkDegree exponent character b deg B cor τ v l m z
        (d, k, a, (x, n), factors) ≠ 0 →
    ∃ (d' : D) (x' : L) (n' : J →₀ ℕ) (positions : List (L × (J →₀ ℕ))),
      v x' n' ≠ 0 ∧ (∀ p ∈ positions, τ p.1 p.2 ≠ 0) ∧
        exponent d' + (x' + (positions.map Prod.fst).sum) = l ∧
        n' + (positions.map Prod.snd).sum = m := by
  intro ht
  have hguard : ¬ (exponent d + (((x, n) :: factors.map Prod.snd).map Prod.fst).sum ≠ l ∨
      (((x, n) :: factors.map Prod.snd).map Prod.snd).sum ≠ m ∨ (k : ℤ) < z ∨
      ¬ (factors.map Prod.fst).Pairwise (· ≤ ·) ∨
      (∃ j, Odd (bulkDegree j) ∧ 1 < m j)) := by
    intro hg
    apply ht
    rw [ordinaryFourierSolutionRawTerm_def]
    dsimp only
    exact ite_eq_left hg
  have hcon := hguard
  push Not at hcon
  obtain ⟨hexp, hsnd, -, -, -⟩ := hcon
  have hcoeff : ((b.repr ((v x n).coeff k)) a) *
      (factors.map fun y => b.repr (τ y.2.1 y.2.2) y.1).prod ≠ 0 := by
    intro h0
    apply ht
    rw [ordinaryFourierSolutionRawTerm_def]
    dsimp only
    split_ifs with hg2
    · exact absurd hg2 hguard
    · simp [h0]
  have hvne : v x n ≠ 0 := by
    intro hv0
    apply hcoeff
    simp [hv0]
  have hτ : ∀ y ∈ factors, τ y.2.1 y.2.2 ≠ 0 := by
    intro y hy hτ0
    apply ht
    have hprod0 : (factors.map fun y => b.repr (τ y.2.1 y.2.2) y.1).prod = 0 :=
      List.prod_eq_zero (List.mem_map.mpr ⟨y, hy, by simp [hτ0]⟩)
    rw [ordinaryFourierSolutionRawTerm_def]
    dsimp only
    split_ifs
    · rfl
    · simp [hprod0]
  refine ⟨d, x, n, factors.map Prod.snd, hvne, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hp
    exact hτ y hy
  · simpa using hexp
  · simpa using hsnd

end RawTerm

variable (Y : SmoothProjectiveComplexVariety) {L J : Type} [LinearOrder J] (bulkDegree : J → ℤ)

/-- Solution values are compatible with sums of positive inputs in which, for every output
coefficient, only finitely many summands have a nonzero raw term. The finiteness condition is
stated for the raw exponents of the terms: an input exponent `x`, a curve class `d` and exponents
of factors of the primary parameter `τ` which add up to the output exponent. -/
@[blueprint "ordinary_fourier_solution_value_finsum"]
theorem ordinaryFourierSolutionValue_finsum [AddCommMonoid L] {T : Type} [Nonempty T]
    (exponent : effectiveNumericalCurveClasses Y.structureMap → L)
    (character : effectiveNumericalCurveClasses Y.structureMap → ℂ)
    (τ : L → (J →₀ ℕ) → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (v : T → L → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (out : T → L → (J →₀ ℕ) → ℤ → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (h : ∀ t, OrdinaryFourierSolutionValue Y bulkDegree exponent character τ (v t) (out t))
    (hv : ∀ l m, {t : T | v t l m ≠ 0}.Finite)
    (hfin : ∀ l m, {t : T | ∃ (d : effectiveNumericalCurveClasses Y.structureMap) (x : L)
      (n : J →₀ ℕ) (positions : List (L × (J →₀ ℕ))),
        v t x n ≠ 0 ∧ (∀ p ∈ positions, τ p.1 p.2 ≠ 0) ∧
          exponent d + (x + (positions.map Prod.fst).sum) = l ∧
          n + (positions.map Prod.snd).sum = m}.Finite) :
    OrdinaryFourierSolutionValue Y bulkDegree exponent character τ
      (fun l m => ∑ᶠ t, v t l m) (fun l m z => ∑ᶠ t, out t l m z) := by
  classical
  obtain ⟨t0⟩ : Nonempty T := inferInstance
  obtain ⟨B, cor, hin, -⟩ :=
    (ordinaryFourierSolutionValue_def_rawTerm Y bulkDegree exponent character τ (v t0)
      (out t0)).mp (h t0)
  have hkey : ∀ (t : T) (N : ℕ)
      (b : Module.Basis (Fin N) ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
      (deg : Fin N → ℕ), (∀ a, ∃ c, b a = DirectSum.of _ (deg a) c) →
      ∀ (l : L) (m : J →₀ ℕ) (z : ℤ),
      (Function.support (ordinaryFourierSolutionRawTerm bulkDegree exponent character b deg B
        cor τ (v t) l m z)).Finite ∧
        out t l m z = ∑ᶠ s, ordinaryFourierSolutionRawTerm bulkDegree exponent character b deg
          B cor τ (v t) l m z s := by
    intro t N b deg hb l m z
    obtain ⟨Bt, cort, hint, hvt⟩ :=
      (ordinaryFourierSolutionValue_def_rawTerm Y bulkDegree exponent character τ (v t)
        (out t)).mp (h t)
    obtain ⟨rfl, rfl⟩ :=
      ordinaryFundamentalSolutionInputs_unique Y B Bt cor cort hin hint
    exact hvt N b deg hb l m z
  refine (ordinaryFourierSolutionValue_def_rawTerm Y bulkDegree exponent character τ _ _).mpr
    ⟨B, cor, hin, fun N b deg hb l m z => ?_⟩
  have hmem : ∀ (t : T) (d : effectiveNumericalCurveClasses Y.structureMap) (k : ℕ)
      (a : Fin N) (x : L) (n : J →₀ ℕ) (f : List (Fin N × (L × (J →₀ ℕ)))),
      ordinaryFourierSolutionRawTerm bulkDegree exponent character b deg B cor τ (v t) l m z
        (d, k, a, (x, n), f) ≠ 0 → t ∈ (hfin l m).toFinset := by
    intro t d k a x n f ht
    obtain ⟨d₁, x₁, n₁, pos, h1, h2, h3, h4⟩ :=
      rawTerm_ne_zero_data bulkDegree exponent character b deg B cor τ (v t) l m z d k a x n f ht
    rw [Set.Finite.mem_toFinset]
    exact ⟨d₁, x₁, n₁, pos, h1, h2, h3, h4⟩
  have hsuppV : Function.support (ordinaryFourierSolutionRawTerm bulkDegree exponent character
        b deg B cor τ (fun l m => ∑ᶠ t, v t l m) l m z) ⊆
      ↑((hfin l m).toFinset.biUnion fun t => ((hkey t N b deg hb l m z).1).toFinset) := by
    intro s hs
    obtain ⟨d, k, a, ⟨x, n⟩, f⟩ := s
    rw [Function.mem_support] at hs
    have hex : ∃ t, ordinaryFourierSolutionRawTerm bulkDegree exponent character b deg B cor τ
        (v t) l m z (d, k, a, (x, n), f) ≠ 0 := by
      by_contra hcon
      push Not at hcon
      apply hs
      rw [rawTerm_finsum bulkDegree exponent character b deg B cor τ v hv l m z
        (d, k, a, (x, n), f)]
      simp [hcon]
    obtain ⟨t, ht⟩ := hex
    exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨t, hmem t d k a x n f ht, by
      rw [Set.Finite.mem_toFinset]; exact ht⟩)
  have hsuppOut : Function.support (fun t => out t l m z) ⊆ ↑((hfin l m).toFinset) := by
    intro t ht
    rw [Function.mem_support] at ht
    by_contra hnot
    apply ht
    rw [(hkey t N b deg hb l m z).2]
    have hz : ∀ s, ordinaryFourierSolutionRawTerm bulkDegree exponent character b deg B cor τ
        (v t) l m z s = 0 := by
      intro s
      obtain ⟨d, k, a, ⟨x, n⟩, f⟩ := s
      by_contra hsne
      exact hnot (Finset.mem_coe.mpr (hmem t d k a x n f hsne))
    simp [hz]
  dsimp only at ⊢
  refine ⟨((hfin l m).toFinset.biUnion fun t =>
    ((hkey t N b deg hb l m z).1).toFinset).finite_toSet.subset hsuppV, ?_⟩
  calc (∑ᶠ t, out t l m z) = ∑ t ∈ (hfin l m).toFinset, out t l m z :=
        finsum_eq_sum_of_support_subset _ hsuppOut
    _ = ∑ t ∈ (hfin l m).toFinset, ∑ᶠ s, ordinaryFourierSolutionRawTerm bulkDegree exponent
          character b deg B cor τ (v t) l m z s :=
        Finset.sum_congr rfl fun t _ => (hkey t N b deg hb l m z).2
    _ = ∑ t ∈ (hfin l m).toFinset, ∑ s ∈ ((hfin l m).toFinset.biUnion fun t =>
          ((hkey t N b deg hb l m z).1).toFinset), ordinaryFourierSolutionRawTerm bulkDegree
          exponent character b deg B cor τ (v t) l m z s :=
        Finset.sum_congr rfl fun t ht => finsum_eq_sum_of_support_subset _ (by
          intro s hs
          exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨t, ht, by
            rwa [Set.Finite.mem_toFinset]⟩))
    _ = ∑ s ∈ ((hfin l m).toFinset.biUnion fun t =>
          ((hkey t N b deg hb l m z).1).toFinset), ∑ t ∈ (hfin l m).toFinset,
          ordinaryFourierSolutionRawTerm bulkDegree exponent character b deg B cor τ (v t) l m z
            s :=
        Finset.sum_comm
    _ = ∑ s ∈ ((hfin l m).toFinset.biUnion fun t =>
          ((hkey t N b deg hb l m z).1).toFinset), ∑ᶠ t, ordinaryFourierSolutionRawTerm
          bulkDegree exponent character b deg B cor τ (v t) l m z s :=
        Finset.sum_congr rfl fun s _ => (finsum_eq_sum_of_support_subset _ (by
          intro t ht
          rw [Function.mem_support] at ht
          obtain ⟨d, k, a, ⟨x, n⟩, f⟩ := s
          exact Finset.mem_coe.mpr (hmem t d k a x n f ht))).symm
    _ = ∑ s ∈ ((hfin l m).toFinset.biUnion fun t =>
          ((hkey t N b deg hb l m z).1).toFinset), ordinaryFourierSolutionRawTerm bulkDegree
          exponent character b deg B cor τ (fun l m => ∑ᶠ t, v t l m) l m z s :=
        Finset.sum_congr rfl fun s _ =>
          (rawTerm_finsum bulkDegree exponent character b deg B cor τ v hv l m z s).symm
    _ = ∑ᶠ s, ordinaryFourierSolutionRawTerm bulkDegree exponent character b deg B cor τ
          (fun l m => ∑ᶠ t, v t l m) l m z s :=
        (finsum_eq_sum_of_support_subset _ hsuppV).symm

end HodgeAtoms
