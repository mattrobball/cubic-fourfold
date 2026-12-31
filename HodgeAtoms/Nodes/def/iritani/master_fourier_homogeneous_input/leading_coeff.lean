module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.raw_term
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.api
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.raw_term.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization.total_betti_finite_dimensional
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization.total_betti_coefficient_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization.actual_cohomology_coefficient_ulift_iso
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Data.Multiset.Sort

public section

open AlgebraicGeometry
open scoped BigOperators Classical
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

namespace HodgeAtoms

/-- The bulk Koszul sign of a sorted bulk word is `1`. -/
theorem bulkKoszulSign_sort_get_eq_one_lead {J : Type} [LinearOrder J]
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
theorem ordinaryRawTerm_lead_coeff (Y : SmoothProjectiveComplexVariety)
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
  rw [hword_v, bulkKoszulSign_sort_get_eq_one_lead]
  simp only [List.map_nil, Int.cast_one, hc, one_mul, List.prod_nil, mul_one, sub_self,
    Int.toNat_zero, Multiset.coe_nil, map_zero, genusZeroFundamentalSolution, and_self,
    ↓reduceIte]

/-- At the exponent `(0, 0)`, an ordinary Fourier solution value is the coefficient of `v`:
if an additive order `ρ` is positive on every nonzero exponent and every nonzero value of
the primary parameter `τ`, and nonnegative on the support of `v`, then the value at
`(0, 0, z)` is `(v 0 0).coeff z` for `z ≥ 0` and `0` for `z < 0`. -/
theorem ordinaryFourierSolutionValue_coeff_zero (Y : SmoothProjectiveComplexVariety)
    {L J Γ : Type} [AddCommGroup L] [LinearOrder J] [AddCommGroup Γ] [LinearOrder Γ]
    [IsOrderedAddMonoid Γ]
    (ρ : L × (J →₀ ℕ) →+ Γ) (bulkDegree : J → ℤ)
    (exponent : effectiveNumericalCurveClasses Y.structureMap → L) (h0 : exponent 0 = 0)
    (hexp : ∀ d, d ≠ 0 → 0 < ρ (exponent d, 0))
    (character : effectiveNumericalCurveClasses Y.structureMap → ℂ) (hc : character 0 = 1)
    (τ : L → (J →₀ ℕ) → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (hτ : ∀ l m, τ l m ≠ 0 → 0 < ρ (l, m))
    (v : L → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (hvρ : ∀ l m, v l m ≠ 0 → 0 ≤ ρ (l, m))
    (out : L → (J →₀ ℕ) → ℤ → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (h : OrdinaryFourierSolutionValue Y bulkDegree exponent character τ v out) :
    ∀ z : ℤ, out 0 0 z = if 0 ≤ z then (v 0 0).coeff z.toNat else 0 := by
  -- A finite homogeneous complex basis of the ordinary cohomology ring.
  let H := OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ
  have hQ := finiteDimensional_smoothProjectiveTotalRationalBetti Y.over
    (by change Nonempty Y.scheme; infer_instance)
  have hC := Module.Finite.equiv (smoothProjectiveTotalBettiCoefficientComparison Y.over).1
  have : FiniteDimensional ℂ H :=
    Module.Finite.equiv (DirectSum.congrLinearEquiv fun n =>
      (actualComplexPointSingularCohomologyULiftIso Y.over ℂ n).toLinearEquiv)
  let tHom : Set H := {x | ∃ (n : ℕ) (y : (TopCat.of (ComplexPoint Y.over)).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n), x = DirectSum.of _ n y}
  have htspan : ⊤ ≤ Submodule.span ℂ tHom := fun x _ =>
    DirectSum.induction_on x (Submodule.zero_mem _)
      (fun n y => Submodule.subset_span ⟨n, y, rfl⟩)
      (fun _ _ ha hb => Submodule.add_mem _ ha hb)
  have h0li : LinearIndepOn ℂ id (∅ : Set H) := linearIndepOn_empty ℂ id
  let Bset : Set H := h0li.extend (Set.empty_subset tHom)
  have hBli : LinearIndepOn ℂ id Bset := h0li.linearIndepOn_extend (Set.empty_subset tHom)
  have hBt : Bset ⊆ tHom := h0li.extend_subset (Set.empty_subset tHom)
  have hBspan : ⊤ ≤ Submodule.span ℂ (Set.range ((↑) : Bset → H)) := by
    rw [Subtype.range_coe]
    exact htspan.trans (Submodule.span_le.mpr (h0li.subset_span_extend (Set.empty_subset tHom)))
  let bRaw : Module.Basis Bset ℂ H := Module.Basis.mk hBli.linearIndependent hBspan
  have : Finite Bset := Module.Finite.finite_basis bRaw
  obtain ⟨N, ⟨eIdx⟩⟩ := Finite.exists_equiv_fin Bset
  let b : Module.Basis (Fin N) ℂ H := bRaw.reindex eIdx
  have hbMem : ∀ a : Fin N, b a ∈ tHom := fun a => by
    dsimp only [b, bRaw]
    rw [Module.Basis.reindex_apply, Module.Basis.mk_apply]
    exact hBt (eIdx.symm a).property
  let deg : Fin N → ℕ := fun a => (hbMem a).choose
  have hbHom : ∀ a : Fin N, ∃ c, b a = DirectSum.of _ (deg a) c :=
    fun a => (hbMem a).choose_spec
  obtain ⟨B, cor, _hIn, hCoeff⟩ :=
    (ordinaryFourierSolutionValue_def_rawTerm Y bulkDegree exponent character τ v out).mp h
  have hρ0 : ρ ((0 : L), (0 : J →₀ ℕ)) = 0 := map_zero ρ
  intro z
  obtain ⟨hfin, hout⟩ := hCoeff N b deg hbHom 0 0 z
  -- Auxiliary facts about list sums under `ρ`.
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
        (ih fun z' hz => hys z' (List.mem_cons_of_mem _ hz))
  have hmem_le : ∀ (ls : List (Fin N × (L × (J →₀ ℕ)))) (x : Fin N × (L × (J →₀ ℕ))),
      x ∈ ls → (∀ z' ∈ ls, 0 ≤ ρ (z'.2.1, z'.2.2)) →
      ρ (x.2.1, x.2.2) ≤ (ls.map fun y => ρ (y.2.1, y.2.2)).sum := by
    intro ls
    induction ls with
    | nil => intro x hx _; cases hx
    | cons y ys ih =>
      intro x hx hle
      simp only [List.map_cons, List.sum_cons]
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact le_add_of_nonneg_right (hsum_nn ys
          fun z' hz => hle z' (List.mem_cons_of_mem _ hz))
      · exact le_trans (ih x hmem fun z' hz => hle z' (List.mem_cons_of_mem _ hz))
          (le_add_of_nonneg_left (hle y (List.mem_cons_self ..)))
  -- Every nonzero raw term at `(0, 0, z)` is the lead tuple data, with `(k - z).toNat = 0`.
  have hkey : ∀ t : effectiveNumericalCurveClasses Y.structureMap × ℕ × Fin N ×
        (L × (J →₀ ℕ)) × List (Fin N × (L × (J →₀ ℕ))),
      ordinaryFourierSolutionRawTerm bulkDegree exponent character b deg B cor τ v
          0 0 z t ≠ 0 →
      t.1 = 0 ∧ t.2.2.2.1 = (0, 0) ∧ t.2.2.2.2 = [] ∧ ((t.2.1 : ℤ) - z).toNat = 0 ∧
        z ≤ (t.2.1 : ℤ) := by
    intro t ht
    rcases t with ⟨d, k, a, vIndex, factors⟩
    have hguard : ¬ (exponent d +
        ((vIndex :: factors.map Prod.snd).map Prod.fst).sum ≠ 0 ∨
        ((vIndex :: factors.map Prod.snd).map Prod.snd).sum ≠ 0 ∨
        (k : ℤ) < z ∨ ¬ (factors.map Prod.fst).Pairwise (· ≤ ·) ∨
        (∃ j, Odd (bulkDegree j) ∧ 1 < (0 : J →₀ ℕ) j)) := by
      intro hg
      apply ht
      rw [ordinaryFourierSolutionRawTerm_def]
      dsimp only
      exact ite_eq_left hg
    push Not at hguard
    obtain ⟨hl_eq, hm_eq, hkz, _, _⟩ := hguard
    have hl_eq' : exponent d + vIndex.1 + (factors.map fun x => x.2.1).sum = 0 := by
      simpa only [List.map_cons, List.sum_cons, List.map_map, Function.comp_def, add_assoc]
        using hl_eq
    have hm_eq' : vIndex.2 + (factors.map fun x => x.2.2).sum = 0 := by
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
    have hv_nn : 0 ≤ ρ (vIndex.1, vIndex.2) := hvρ _ _ hv_ne0
    have hfac_sum_nn : 0 ≤ (factors.map fun x => ρ (x.2.1, x.2.2)).sum :=
      hsum_nn factors (fun x hx => le_of_lt (hfac_pos x hx))
    have hρeq : ρ (exponent d, 0) + ρ (vIndex.1, vIndex.2) +
        (factors.map fun x => ρ (x.2.1, x.2.2)).sum = 0 := by
      have hpair : ((0 : L), (0 : J →₀ ℕ)) = (exponent d, 0) + (vIndex.1, vIndex.2) +
          ((factors.map fun x => x.2.1).sum, (factors.map fun x => x.2.2).sum) := by
        refine Prod.ext ?_ ?_
        · dsimp only [Prod.fst_add]
          exact hl_eq'.symm
        · simp only [Prod.snd_add, zero_add]
          exact hm_eq'.symm
      rw [← hρ0, hpair, map_add, map_add, hρ_map_sum]
    have hd0 : d = 0 := by
      by_contra hdne
      have hpos := hexp d hdne
      have h1 : ρ (exponent d, 0) ≤ ρ (exponent d, 0) + ρ (vIndex.1, vIndex.2) +
          (factors.map fun x => ρ (x.2.1, x.2.2)).sum := by
        rw [add_assoc]
        exact le_add_of_nonneg_right (add_nonneg hv_nn hfac_sum_nn)
      rw [hρeq] at h1
      exact absurd hpos (not_lt_of_ge h1)
    have hfac_empty : factors = [] := by
      by_contra hne
      obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil factors hne
      have hle_mem := hmem_le factors x hx (fun z' hz => le_of_lt (hfac_pos z' hz))
      have hposx := hfac_pos x hx
      have h1 : (factors.map fun x => ρ (x.2.1, x.2.2)).sum ≤ ρ (exponent d, 0) +
          ρ (vIndex.1, vIndex.2) + (factors.map fun x => ρ (x.2.1, x.2.2)).sum :=
        le_add_of_nonneg_left (add_nonneg hexp_nn hv_nn)
      rw [hρeq] at h1
      exact absurd hposx (not_lt_of_ge (le_trans hle_mem h1))
    have hvidx : vIndex = (0, 0) := by
      apply Prod.ext
      · simpa [hd0, hfac_empty, h0] using hl_eq'
      · simpa [hfac_empty] using hm_eq'
    have hkz0 : ((k : ℤ) - z).toNat = 0 := by
      by_contra hne
      obtain ⟨s, hs⟩ : ∃ s : ℕ, ((k : ℤ) - z).toNat = s + 1 :=
        ⟨((k : ℤ) - z).toNat - 1, by omega⟩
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
    exact ⟨hd0, hvidx, hfac_empty, hkz0, hkz⟩
  by_cases hz : 0 ≤ z
  · -- The only nonzero terms are the lead terms, summing to `(v 0 0).coeff z.toNat`.
    set p : ℕ := z.toNat with hp_def
    have hpz : (p : ℤ) = z := Int.toNat_of_nonneg hz
    let IsLead : effectiveNumericalCurveClasses Y.structureMap × ℕ × Fin N ×
        (L × (J →₀ ℕ)) × List (Fin N × (L × (J →₀ ℕ))) → Prop :=
      fun t => t.1 = 0 ∧ t.2.1 = p ∧ t.2.2.2.1 = (0, 0) ∧ t.2.2.2.2 = []
    have hlead_of_ne : ∀ t : effectiveNumericalCurveClasses Y.structureMap × ℕ × Fin N ×
          (L × (J →₀ ℕ)) × List (Fin N × (L × (J →₀ ℕ))),
        ordinaryFourierSolutionRawTerm bulkDegree exponent character b deg B cor τ v
            0 0 z t ≠ 0 → IsLead t := by
      intro t ht
      obtain ⟨hd0, hvidx, hfac, hkz0, hkz⟩ := hkey t ht
      refine ⟨hd0, ?_, hvidx, hfac⟩
      apply Nat.cast_injective (R := ℤ)
      have hle : (t.2.1 : ℤ) ≤ z := by
        have h := Int.toNat_eq_zero.mp hkz0
        omega
      rw [hpz]
      exact le_antisymm hle hkz
    have hnonlead0 : ∀ t, ¬ IsLead t →
        ordinaryFourierSolutionRawTerm bulkDegree exponent character b deg B cor τ v
          0 0 z t = 0 := by
      intro t ht
      by_contra hne
      exact ht (hlead_of_ne t hne)
    have hsum_lead : (∑ᶠ t, ordinaryFourierSolutionRawTerm bulkDegree exponent character
          b deg B cor τ v 0 0 z t) =
        ∑ᶠ t, if IsLead t then ordinaryFourierSolutionRawTerm bulkDegree exponent character
          b deg B cor τ v 0 0 z t else 0 := by
      refine finsum_congr fun t => ?_
      by_cases ht : IsLead t
      · simp [ht]
      · simp [ht, hnonlead0 t ht]
    have hlead_eval : (∑ᶠ t, if IsLead t then
          ordinaryFourierSolutionRawTerm bulkDegree exponent character b deg B cor τ v
            0 0 z t else 0) =
        (v 0 0).coeff p := by
      let embed : Fin N → effectiveNumericalCurveClasses Y.structureMap × ℕ × Fin N ×
          (L × (J →₀ ℕ)) × List (Fin N × (L × (J →₀ ℕ))) :=
        fun a => ((0 : effectiveNumericalCurveClasses Y.structureMap), p, a, (0, 0), [])
      have hinj : Function.Injective embed :=
        fun _ _ heq => congrArg (fun t => t.2.2.1) heq
      have hsub : Function.support
          (fun t => if IsLead t then ordinaryFourierSolutionRawTerm bulkDegree exponent
            character b deg B cor τ v 0 0 z t else 0) ⊆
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
              0 0 z (embed a) else 0) =
            (b.repr ((v 0 0).coeff p) a) • b a := by
        intro a
        rw [ite_eq_left ⟨rfl, rfl, rfl, rfl⟩]
        dsimp only [embed]
        rw [← hpz]
        exact ordinaryRawTerm_lead_coeff Y bulkDegree exponent h0 character hc B cor τ v
          N b deg 0 0 p a (by simp)
      simp_rw [hterm_lead]
      exact b.sum_repr ((v 0 0).coeff p)
    rw [hout, hsum_lead, hlead_eval]
    simp [hz, hp_def]
  · -- For `z < 0` every raw term vanishes.
    push Not at hz
    have hall0 : ∀ t, ordinaryFourierSolutionRawTerm bulkDegree exponent character b deg B
        cor τ v 0 0 z t = 0 := by
      intro t
      by_contra hne
      obtain ⟨_, _, _, hkz0, _⟩ := hkey t hne
      have hpos : ((t.2.1 : ℤ) - z).toNat ≠ 0 := by
        rw [Ne, Int.toNat_eq_zero]
        have ht1 : (0 : ℤ) ≤ (t.2.1 : ℤ) := Int.natCast_nonneg _
        omega
      exact hpos hkz0
    rw [hout]
    simp [hz.not_ge, hall0]

end HodgeAtoms
