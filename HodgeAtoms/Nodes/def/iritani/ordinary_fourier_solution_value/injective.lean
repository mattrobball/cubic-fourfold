module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.api
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.raw_term.api
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Data.Multiset.Sort

public section

open AlgebraicGeometry
open scoped BigOperators Classical
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

namespace HodgeAtoms

/-- The bulk Koszul sign of a sorted bulk word is `1`. -/
private theorem bulkKoszulSign_sort_get_eq_one {J : Type} [LinearOrder J]
    (bulkDegree : J → ℤ) (m : J →₀ ℕ) :
    bulkKoszulSign bulkDegree (m.toMultiset.sort (· ≤ ·)).get = 1 := by
  unfold bulkKoszulSign
  have hp : (m.toMultiset.sort (· ≤ ·)).Pairwise (· ≤ ·) := Multiset.pairwise_sort _ _
  have hzero : (∑ a : Fin (m.toMultiset.sort (· ≤ ·)).length,
      ∑ b' : Fin (m.toMultiset.sort (· ≤ ·)).length,
        if a < b' ∧ Odd (bulkDegree ((m.toMultiset.sort (· ≤ ·)).get a)) ∧
          Odd (bulkDegree ((m.toMultiset.sort (· ≤ ·)).get b')) ∧
          (m.toMultiset.sort (· ≤ ·)).get b' < (m.toMultiset.sort (· ≤ ·)).get a
        then 1 else 0) = 0 := by
    apply Finset.sum_eq_zero; intro a _
    apply Finset.sum_eq_zero; intro b' _
    split_ifs with hcond
    · exfalso
      exact not_lt_of_ge (hp.rel_get_of_lt hcond.1) hcond.2.2.2
    · rfl
  rw [hzero, pow_zero]

/-- The lead raw term at `(0, p, a, (l, m), [])` is the `a`-coordinate of the
`p`-th coefficient of `v l m`, scalar multiplied by `b a`. -/
private theorem ordinaryRawTerm_lead (Y : SmoothProjectiveComplexVariety)
    {L J : Type} [AddCommMonoid L] [LinearOrder J] (bulkDegree : J → ℤ)
    (exponent : effectiveNumericalCurveClasses Y.structureMap → L)
    (h0 : exponent 0 = 0)
    (character : effectiveNumericalCurveClasses Y.structureMap → ℂ)
    (hc : character 0 = 1)
    (B : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ ≃ₗ[ℂ]
      Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (cor : effectiveNumericalCurveClasses Y.structureMap → ℕ →
      List (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) →
      Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (τ : L → (J →₀ ℕ) → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (v : L → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (N : ℕ) (b : Module.Basis (Fin N) ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (deg : Fin N → ℕ) (l : L) (m : J →₀ ℕ) (p : ℕ) (a : Fin N)
    (hodd_m : ¬ ∃ j, Odd (bulkDegree j) ∧ 1 < m j) :
    ordinaryFourierSolutionRawTerm bulkDegree exponent character b deg B cor τ v l m (p : ℤ)
        ((0 : effectiveNumericalCurveClasses Y.structureMap), p, a, (l, m), []) =
      (b.repr ((v l m).coeff p) a) • b a := by
  have hguard_false : ¬ (exponent (0 : effectiveNumericalCurveClasses Y.structureMap) +
        (((l, m) :: ([] : List (Fin N × (L × (J →₀ ℕ)))).map Prod.snd).map Prod.fst).sum ≠ l ∨
      (((l, m) :: ([] : List (Fin N × (L × (J →₀ ℕ)))).map Prod.snd).map Prod.snd).sum ≠ m ∨
      (p : ℤ) < (p : ℤ) ∨
      ¬ (([] : List (Fin N × (L × (J →₀ ℕ)))).map Prod.fst).Pairwise (· ≤ ·) ∨
      (∃ j, Odd (bulkDegree j) ∧ 1 < m j)) := by
    simp [h0, hodd_m]
  rw [ordinaryFourierSolutionRawTerm_def]
  dsimp only
  rw [ite_eq_right hguard_false]
  have hword_v : (((l, m) :: ([] : List (Fin N × (L × (J →₀ ℕ)))).map Prod.snd).flatMap
      fun (x : L × (J →₀ ℕ)) => x.2.toMultiset.sort (· ≤ ·)) =
      m.toMultiset.sort (· ≤ ·) := by simp
  rw [hword_v, bulkKoszulSign_sort_get_eq_one]
  simp only [List.map_nil, Int.cast_one, hc, one_mul, List.prod_nil, mul_one, sub_self,
    Int.toNat_zero, Multiset.coe_nil, map_zero, genusZeroFundamentalSolution, and_self,
    ↓reduceIte]

/-- If the exponent energy `ρ` is positive on every nonzero primary value and on every
nonzero exponent, and `(l₀, m₀)` minimizes `ρ` over the support of `v`, then `v` with zero
ordinary Fourier solution value is zero. -/
@[blueprint "ordinary_fourier_solution_value_injective"]
theorem ordinaryFourierSolutionValue_eq_zero_of_order (Y : SmoothProjectiveComplexVariety)
    {L J Γ : Type} [AddCommGroup L] [LinearOrder J] [AddCommGroup Γ] [LinearOrder Γ]
    [IsOrderedAddMonoid Γ]
    (ρ : L × (J →₀ ℕ) →+ Γ) (bulkDegree : J → ℤ)
    (exponent : effectiveNumericalCurveClasses Y.structureMap → L) (h0 : exponent 0 = 0)
    (hexp : ∀ d, d ≠ 0 → 0 < ρ (exponent d, 0))
    (character : effectiveNumericalCurveClasses Y.structureMap → ℂ) (hc : character 0 = 1)
    (N : ℕ) (b : Module.Basis (Fin N) ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (deg : Fin N → ℕ) (hdeg : ∀ a, ∃ x, b a = DirectSum.of _ (deg a) x)
    (τ : L → (J →₀ ℕ) → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (hτ : ∀ l m, τ l m ≠ 0 → 0 < ρ (l, m))
    (v : L → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (hodd : ∀ l m, (∃ j, Odd (bulkDegree j) ∧ 1 < m j) → v l m = 0)
    (hmin : ∀ l m, v l m ≠ 0 → ∃ l₀ m₀, v l₀ m₀ ≠ 0 ∧
      ∀ l' m', v l' m' ≠ 0 → ρ (l₀, m₀) ≤ ρ (l', m'))
    (h : OrdinaryFourierSolutionValue Y bulkDegree exponent character τ v
      (fun _ _ _ => 0)) :
    v = fun _ _ => 0 := by
  by_contra hvne
  have hex : ∃ l m, v l m ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hvne (funext fun l => funext fun m => hcon l m)
  obtain ⟨l, m, hlm⟩ := hex
  obtain ⟨l₀, m₀, hv0, hmin0⟩ := hmin l m hlm
  obtain ⟨p, hp⟩ : ∃ k, (v l₀ m₀).coeff k ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hv0 (Polynomial.ext_iff.mpr fun k => by simp [hcon k])
  have hodd0 : ¬ ∃ j, Odd (bulkDegree j) ∧ 1 < m₀ j :=
    fun hj => hv0 (hodd l₀ m₀ hj)
  obtain ⟨B, cor, _hIn, hCoeff⟩ :=
    (ordinaryFourierSolutionValue_def_rawTerm Y bulkDegree exponent character τ v _).mp h
  obtain ⟨hfin, hout⟩ := hCoeff N b deg hdeg l₀ m₀ (p : ℤ)
  have hlead_of_ne : ∀ t : effectiveNumericalCurveClasses Y.structureMap × ℕ × Fin N ×
        (L × (J →₀ ℕ)) × List (Fin N × (L × (J →₀ ℕ))),
      ordinaryFourierSolutionRawTerm bulkDegree exponent character b deg B cor τ v
          l₀ m₀ (p : ℤ) t ≠ 0 →
      t.1 = 0 ∧ t.2.1 = p ∧ t.2.2.2.1 = (l₀, m₀) ∧ t.2.2.2.2 = [] := by
    intro t ht
    rcases t with ⟨d, k, a, vIndex, factors⟩
    have hguard : ¬ (exponent d +
        ((vIndex :: factors.map Prod.snd).map Prod.fst).sum ≠ l₀ ∨
        ((vIndex :: factors.map Prod.snd).map Prod.snd).sum ≠ m₀ ∨
        (k : ℤ) < (p : ℤ) ∨ ¬ (factors.map Prod.fst).Pairwise (· ≤ ·) ∨
        (∃ j, Odd (bulkDegree j) ∧ 1 < m₀ j)) := by
      intro hg
      apply ht
      rw [ordinaryFourierSolutionRawTerm_def]
      dsimp only
      exact ite_eq_left hg
    push Not at hguard
    obtain ⟨hl_eq, hm_eq, hkz, _, _⟩ := hguard
    have hl_eq' : exponent d + vIndex.1 + (factors.map fun x => x.2.1).sum = l₀ := by
      simpa only [List.map_cons, List.sum_cons, List.map_map, Function.comp_def, add_assoc]
        using hl_eq
    have hm_eq' : vIndex.2 + (factors.map fun x => x.2.2).sum = m₀ := by
      simpa only [List.map_cons, List.sum_cons, List.map_map, Function.comp_def] using hm_eq
    have hv_ne : (v vIndex.1 vIndex.2).coeff k ≠ 0 := by
      intro hvc
      apply ht
      rw [ordinaryFourierSolutionRawTerm_def]
      dsimp only
      split_ifs
      · rfl
      · simp [hvc]
    have hv_ne0 : v vIndex.1 vIndex.2 ≠ 0 := fun h0' => hv_ne (by simp [h0'])
    have hfac_ne : ∀ x ∈ factors, τ x.2.1 x.2.2 ≠ 0 := by
      intro x hx htx
      apply ht
      have hprod0 : (factors.map fun y => b.repr (τ y.2.1 y.2.2) y.1).prod = 0 :=
        List.prod_eq_zero (List.mem_map.mpr ⟨x, hx, by simp [htx]⟩)
      rw [ordinaryFourierSolutionRawTerm_def]
      dsimp only
      split_ifs
      · rfl
      · simp [hprod0]
    have hexp_nn : 0 ≤ ρ (exponent d, 0) := by
      by_cases hd : d = 0
      · rw [hd, h0]
        exact le_of_eq (map_zero ρ).symm
      · exact le_of_lt (hexp d hd)
    have hfac_pos : ∀ x ∈ factors, 0 < ρ (x.2.1, x.2.2) :=
      fun x hx => hτ _ _ (hfac_ne x hx)
    have hmin_le : ρ (l₀, m₀) ≤ ρ (vIndex.1, vIndex.2) := hmin0 _ _ hv_ne0
    have hρ_map_sum : ∀ ls : List (Fin N × (L × (J →₀ ℕ))),
        ρ ((ls.map fun x => x.2.1).sum, (ls.map fun x => x.2.2).sum) =
          (ls.map fun x => ρ (x.2.1, x.2.2)).sum := by
      intro ls
      induction ls with
      | nil =>
        simp only [List.map_nil, List.sum_nil]
        exact map_zero ρ
      | cons y ys ih =>
        simp only [List.map_cons, List.sum_cons]
        have hpair : (y.2.1 + (ys.map fun x => x.2.1).sum,
            y.2.2 + (ys.map fun x => x.2.2).sum) =
            (y.2.1, y.2.2) + ((ys.map fun x => x.2.1).sum,
              (ys.map fun x => x.2.2).sum) := rfl
        rw [hpair, map_add, ih]
    have hsum_nn : ∀ ls : List (Fin N × (L × (J →₀ ℕ))),
        (∀ x ∈ ls, 0 ≤ ρ (x.2.1, x.2.2)) →
        0 ≤ (ls.map fun x => ρ (x.2.1, x.2.2)).sum := by
      intro ls
      induction ls with
      | nil => intro _; simp
      | cons y ys ih =>
        intro hys
        simp only [List.map_cons, List.sum_cons]
        exact add_nonneg (hys y (List.mem_cons_self ..))
          (ih fun z hz => hys z (List.mem_cons_of_mem _ hz))
    have hmem_le : ∀ (ls : List (Fin N × (L × (J →₀ ℕ)))) (x : Fin N × (L × (J →₀ ℕ))),
        x ∈ ls → (∀ z ∈ ls, 0 ≤ ρ (z.2.1, z.2.2)) →
        ρ (x.2.1, x.2.2) ≤ (ls.map fun y => ρ (y.2.1, y.2.2)).sum := by
      intro ls
      induction ls with
      | nil => intro x hx _; cases hx
      | cons y ys ih =>
        intro x hx hle
        simp only [List.map_cons, List.sum_cons]
        rcases List.mem_cons.mp hx with rfl | hmem
        · exact le_add_of_nonneg_right (hsum_nn ys
            fun z hz => hle z (List.mem_cons_of_mem _ hz))
        · exact le_trans (ih x hmem fun z hz => hle z (List.mem_cons_of_mem _ hz))
            (le_add_of_nonneg_left (hle y (List.mem_cons_self ..)))
    have hfac_sum_nn : 0 ≤ (factors.map fun x => ρ (x.2.1, x.2.2)).sum :=
      hsum_nn factors (fun x hx => le_of_lt (hfac_pos x hx))
    have hρeq : ρ (exponent d, 0) + ρ (vIndex.1, vIndex.2) +
        (factors.map fun x => ρ (x.2.1, x.2.2)).sum = ρ (l₀, m₀) := by
      have hpair : (l₀, m₀) = (exponent d, 0) + (vIndex.1, vIndex.2) +
          ((factors.map fun x => x.2.1).sum, (factors.map fun x => x.2.2).sum) := by
        refine Prod.ext ?_ ?_
        · dsimp only [Prod.fst_add]
          exact hl_eq'.symm
        · simp only [Prod.snd_add, zero_add]
          exact hm_eq'.symm
      rw [hpair, map_add, map_add, hρ_map_sum]
    have hd0 : d = 0 := by
      by_contra hdne
      have hpos := hexp d hdne
      have h1 : ρ (exponent d, 0) + ρ (l₀, m₀) ≤
          ρ (exponent d, 0) + ρ (vIndex.1, vIndex.2) +
            (factors.map fun x => ρ (x.2.1, x.2.2)).sum :=
        le_trans (add_le_add_right hmin_le _) (le_add_of_nonneg_right hfac_sum_nn)
      rw [hρeq] at h1
      have h1' : ρ (exponent d, 0) + ρ (l₀, m₀) ≤ 0 + ρ (l₀, m₀) := by simpa using h1
      have hle : ρ (exponent d, 0) ≤ 0 := (add_le_add_iff_right _).mp h1'
      exact absurd hpos (not_lt_of_ge hle)
    have hfac_empty : factors = [] := by
      by_contra hne
      obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil factors hne
      have hle_mem := hmem_le factors x hx (fun z hz => le_of_lt (hfac_pos z hz))
      have hge : ρ (l₀, m₀) ≤ ρ (exponent d, 0) + ρ (vIndex.1, vIndex.2) :=
        le_trans hmin_le (le_add_of_nonneg_left hexp_nn)
      have h1 : (factors.map fun y => ρ (y.2.1, y.2.2)).sum + ρ (l₀, m₀) ≤
          (factors.map fun y => ρ (y.2.1, y.2.2)).sum +
            (ρ (exponent d, 0) + ρ (vIndex.1, vIndex.2)) :=
        add_le_add_right hge _
      have h2 : (factors.map fun y => ρ (y.2.1, y.2.2)).sum +
          (ρ (exponent d, 0) + ρ (vIndex.1, vIndex.2)) = ρ (l₀, m₀) := by
        rw [add_comm ((factors.map fun y => ρ (y.2.1, y.2.2)).sum)]
        exact hρeq
      rw [h2] at h1
      have h1' : (factors.map fun y => ρ (y.2.1, y.2.2)).sum + ρ (l₀, m₀) ≤
          0 + ρ (l₀, m₀) := by simpa using h1
      have hle0 : (factors.map fun y => ρ (y.2.1, y.2.2)).sum ≤ 0 :=
        (add_le_add_iff_right _).mp h1'
      exact absurd (hfac_pos x hx) (not_lt_of_ge (le_trans hle_mem hle0))
    have hvidx : vIndex = (l₀, m₀) := by
      apply Prod.ext
      · simpa [hd0, hfac_empty, h0] using hl_eq'
      · simpa [hfac_empty] using hm_eq'
    have hkp : k = p := by
      have hplek : p ≤ k := by exact_mod_cast hkz
      by_contra hkne
      have hlt : p < k := lt_of_le_of_ne hplek (Ne.symm hkne)
      obtain ⟨s, hs⟩ : ∃ s : ℕ, ((k : ℤ) - (p : ℤ)).toNat = s + 1 :=
        ⟨k - p - 1, by omega⟩
      have hdp : d = 0 ∧ ((factors.map Prod.fst : Multiset (Fin N)).toFinsupp = 0) :=
        ⟨hd0, by simp [hfac_empty]⟩
      apply ht
      rw [ordinaryFourierSolutionRawTerm_def]
      dsimp only
      split_ifs
      · rfl
      · rw [hs]
        unfold genusZeroFundamentalSolution
        dsimp only
        rw [ite_eq_left hdp, smul_zero]
    exact ⟨hd0, hkp, hvidx, hfac_empty⟩
  let IsLead : effectiveNumericalCurveClasses Y.structureMap × ℕ × Fin N ×
        (L × (J →₀ ℕ)) × List (Fin N × (L × (J →₀ ℕ))) → Prop :=
    fun t => t.1 = 0 ∧ t.2.1 = p ∧ t.2.2.2.1 = (l₀, m₀) ∧ t.2.2.2.2 = []
  have hnonlead0 : ∀ t, ¬ IsLead t →
      ordinaryFourierSolutionRawTerm bulkDegree exponent character b deg B cor τ v
        l₀ m₀ (p : ℤ) t = 0 := by
    intro t ht
    by_contra hne
    exact ht (hlead_of_ne t hne)
  have hsum_lead : (∑ᶠ t, ordinaryFourierSolutionRawTerm bulkDegree exponent character
        b deg B cor τ v l₀ m₀ (p : ℤ) t) =
      ∑ᶠ t, if IsLead t then ordinaryFourierSolutionRawTerm bulkDegree exponent character
        b deg B cor τ v l₀ m₀ (p : ℤ) t else 0 := by
    refine finsum_congr fun t => ?_
    by_cases ht : IsLead t
    · simp [ht]
    · simp [ht, hnonlead0 t ht]
  have hlead_eval : (∑ᶠ t, if IsLead t then
        ordinaryFourierSolutionRawTerm bulkDegree exponent character b deg B cor τ v
          l₀ m₀ (p : ℤ) t else 0) =
      (v l₀ m₀).coeff p := by
    let embed : Fin N → effectiveNumericalCurveClasses Y.structureMap × ℕ × Fin N ×
        (L × (J →₀ ℕ)) × List (Fin N × (L × (J →₀ ℕ))) :=
      fun a => ((0 : effectiveNumericalCurveClasses Y.structureMap), p, a, (l₀, m₀), [])
    have hinj : Function.Injective embed :=
      fun _ _ heq => congrArg (fun t => t.2.2.1) heq
    have hsub : Function.support
        (fun t => if IsLead t then ordinaryFourierSolutionRawTerm bulkDegree exponent
          character b deg B cor τ v l₀ m₀ (p : ℤ) t else 0) ⊆
        ((Finset.univ.image embed : Finset _) : Set _) := by
      intro t ht
      simp only [Function.mem_support, ne_eq] at ht
      have hL : IsLead t := by by_contra hnL; exact ht (ite_eq_right hnL)
      rcases t with ⟨d, k, a, vIndex, factors⟩
      rcases hL with ⟨rfl, rfl, rfl, rfl⟩
      exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩)
    rw [finsum_eq_sum_of_support_subset _ hsub,
      Finset.sum_image (fun _ _ _ _ h => hinj h)]
    have hterm_lead : ∀ a : Fin N,
        (if IsLead (embed a) then
          ordinaryFourierSolutionRawTerm bulkDegree exponent character b deg B cor τ v
            l₀ m₀ (p : ℤ) (embed a) else 0) =
          (b.repr ((v l₀ m₀).coeff p) a) • b a := by
      intro a
      rw [ite_eq_left ⟨rfl, rfl, rfl, rfl⟩]
      dsimp only [embed]
      exact ordinaryRawTerm_lead Y bulkDegree exponent h0 character hc B cor τ v
        N b deg l₀ m₀ p a hodd0
    simp_rw [hterm_lead]
    exact b.sum_repr ((v l₀ m₀).coeff p)
  have h0sum : (∑ᶠ t, ordinaryFourierSolutionRawTerm bulkDegree exponent character
      b deg B cor τ v l₀ m₀ (p : ℤ) t) = 0 := by
    simpa using hout.symm
  exact hp (by rw [← hlead_eval, ← hsum_lead, h0sum])

end HodgeAtoms
