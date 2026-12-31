module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.product_coefficients.word_series
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.quantum_product.bulk_correlator_coefficient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.complex_coefficients
public import HodgeAtoms.Nodes.«def».geometry.ample_invertible_sheaf
public import Other.AlgebraicTopology.Singular.CohomologyZero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.reduced_structure_constants.bulk_correlator_coefficient_divisor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.product_coefficients.word_series.api

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory CategoryTheory.Limits
open TauCeti.AlgebraicGeometry
open scoped DirectSum TensorProduct Classical BigOperators AlgebraicGeometry

namespace HodgeAtoms.BlowupCoefficientRings

open Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

set_option quotPrecheck false

section

/-- Bridge from `bulkCorrelatorCoefficient_divisor` to `evenProfileCoeff`. -/
theorem bulkCorrelatorCoefficient_divisor_evenProfileCoeff
    (Y : SmoothProjectiveComplexVariety)
    (A : InvertibleSheaf Y.scheme) (hA : IsAmple Y.scheme A) (L : ℕ)
    (φ : Module.Basis (Fin (L + 1)) ℚ
      (⨁ n : ℕ, Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) n))
    (deg : Fin (L + 1) → ℕ)
    (hφ : ∀ j, ∃ a, φ j = DirectSum.of _ (deg j) a)
    (hunit : φ 0 = DirectSum.of _ 0
      (Singular.cohomologyUnitZero ℚ (TopCat.of (ComplexPoint Y.over)))) :
    letI : IsLocallyNoetherian Y.over.left := inferInstanceAs (IsLocallyNoetherian Y.scheme)
    letI : LocallyOfFiniteType (Y.over.left ↘ Spec (CommRingCat.of ℂ)) :=
      inferInstanceAs (LocallyOfFiniteType Y.structureMap)
    let N := TopologicalSpace.dim Y.over.left
    letI : SmoothOfRelativeDimension N Y.over.hom :=
      inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom)
    letI : T2Space (ComplexPoint Y.over) :=
      ComplexPoint.t2Space_of_pair_mem_affineOpen Y.over (fun z w =>
        ProjectiveSpace.Presentation.pair_mem_affineOpen
          (Classical.choice (AlgebraicGeometry.IsProjective.nonempty_presentation (f := Y.over.hom))) z w)
    letI : SecondCountableTopology (ComplexPoint Y.over) :=
      ComplexPoint.secondCountableTopology Y.over
    let pairing := (numericalPairing Y.over N).2.choose
    let divisorClass (i : Fin (L + 1)) :=
      let T := TopCat.of (ComplexPoint Y.over)
      let x := DirectSum.component ℚ ℕ (fun r => ↥(Singular.Cohomology ℚ T r)) 2 (φ i)
      let xQ := (cochainModelComparison ℚ T 2).hom x
      let xLift := (HomologicalComplex.homologyMapIso (singularCochainULiftIso ℚ T).1 2).inv.hom xQ
      let yLift := (complexCoefficients (ComplexPoint Y.over) 2).1.1 xLift
      (HomologicalComplex.homologyMapIso (singularCochainULiftIso ℂ T).1 2).hom.hom yLift
    ∀ (i j k : Fin (L + 1)) (d : Multiplicative (effectiveNumericalCurveClasses Y.over.hom))
      (P₁ : Fin (L + 1) →₀ ℕ),
      P₁ 0 = 0 →
      (∀ t, Odd (deg t) → P₁ t ≤ 1) →
      bulkCorrelatorCoefficient Y (⇑φ) deg hφ i j k (Multiplicative.toAdd d) P₁ =
        bulkCorrelatorCoefficient Y (⇑φ) deg hφ i j k (Multiplicative.toAdd d)
          (fun t => if t ≠ 0 ∧ (deg t : ℤ) ≠ 2 then P₁ t else 0) *
        evenProfileCoeff (Finset.univ.filter fun t : Fin (L + 1) => t ≠ 0 ∧ (deg t : ℤ) = 2)
          (fun t => if t ≠ 0 ∧ (deg t : ℤ) = 2 then
            pairing (divisorClass t) (Multiplicative.toAdd d).1 else 0) P₁ := by
  intro N pairing divisorClass i j k d P₁ hP0 hPodd
  have hodd_zmod : ∀ t : Fin (L + 1), (deg t : ZMod 2) = 1 → P₁ t ≤ 1 := fun t ht =>
    hPodd t (ZMod.natCast_eq_one_iff_odd.mp ht)
  have hdiv := bulkCorrelatorCoefficient_divisor Y A hA L φ deg hφ hunit i j k
    (Multiplicative.toAdd d) ⟨P₁, hodd_zmod⟩ hP0
  rw [hdiv]
  congr 1
  · congr 1
    funext t
    dsimp only
    have hiff : (t ≠ 0 ∧ deg t ≠ 2) ↔ (t ≠ 0 ∧ (deg t : ℤ) ≠ 2) := by
      constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩
    by_cases ht : t ≠ 0 ∧ deg t ≠ 2
    · rw [dite_eq_left ht, ite_eq_left (hiff.mp ht)]
      simp [Finsupp.subtypeDomain_apply]
    · rw [dite_eq_right ht, ite_eq_right (fun h => ht (hiff.mpr h))]
  · rw [evenProfileCoeff_def]
    let D_fin : Finset (Fin (L + 1)) := Finset.univ.filter fun t : Fin (L + 1) => t ≠ 0 ∧ (deg t : ℤ) = 2
    have hmem_iff : ∀ t : Fin (L + 1), t ∈ D_fin ↔ (t ≠ 0 ∧ deg t = 2) := fun t => by
      simp only [D_fin, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩
    rw [Finset.prod_subtype D_fin (p := fun t : Fin (L + 1) => t ≠ 0 ∧ deg t = 2) hmem_iff]
    refine Finset.prod_congr rfl fun t _ => ?_
    have ht_z : t.1 ≠ 0 ∧ (deg t.1 : ℤ) = 2 := ⟨t.2.1, by exact_mod_cast t.2.2⟩
    rw [ite_eq_left ht_z, PowerSeries.coeff_rescale, PowerSeries.coeff_exp]
    have hq : algebraMap ℚ ℂ ((1 : ℚ) / (P₁ t.1).factorial) = (1 : ℂ) / ((P₁ t.1).factorial : ℂ) := by
      rw [map_div₀, map_one, map_natCast]
    change (pairing (divisorClass t.1)) (Multiplicative.toAdd d).1 ^ P₁ t.1 *
        algebraMap ℚ ℂ ((1 : ℚ) / (P₁ t.1).factorial) =
      (pairing (divisorClass t.1)) (Multiplicative.toAdd d).1 ^ P₁ t.1 / ((P₁ t.1).factorial : ℂ)
    rw [hq, mul_one_div]

/-- When every non-unit coordinate `U_fam l` vanishes at `((val 0, k'), 0)` for all `k' : ℤ`,
the total length `P₁.sum (fun _ c => c)` of any profile `P₁` contributing to `((val β, k), m)`
is uniformly bounded by `R_max`, and the curve exponent satisfies `wt βd ≤ wt β`. -/
theorem curve_block_total_len_bound_of_zero_const
    {M : Type} [AddCommMonoid M] (wt : M →+ ℝ)
    (hwt_pos : ∀ m : M, m ≠ 0 → 0 < wt m)
    (hwt_fin : ∀ B : ℝ, {m : M | wt m < B}.Finite)
    {Λ J : Type} [AddCommGroup Λ] [LinearOrder J]
    (val : M → Λ) (hval : Function.Injective val) (hvadd : ∀ x y : M, val (x + y) = val x + val y)
    {ι : Type} [Fintype ι] [LinearOrder ι] (l₀ : ι)
    (X_fam : (Λ × ℤ) × (J →₀ ℕ) → ℂ)
    (hX0 : ∀ (l : Λ) (k : ℤ) (m : J →₀ ℕ), l ∉ Set.range val → X_fam ((l, k), m) = 0)
    (Y_fam : ℕ → (Λ × ℤ) × (J →₀ ℕ) → ℂ)
    (hY0 : ∀ (n : ℕ) (l : Λ) (k : ℤ) (m : J →₀ ℕ), l ∉ Set.range val → Y_fam n ((l, k), m) = 0)
    (U_fam : ι → (Λ × ℤ) × (J →₀ ℕ) → ℂ)
    (hU0 : ∀ (i : ι) (l : Λ) (k : ℤ) (m : J →₀ ℕ), l ∉ Set.range val → U_fam i ((l, k), m) = 0)
    (hU_zero : ∀ (i : ι) (k' : ℤ), i ≠ l₀ → U_fam i ((val 0, k'), 0) = 0)
    (β : M) (k : ℤ) (m : J →₀ ℕ) :
    ∃ R_max : ℕ,
      ∀ (βd : M) (kd : ℤ) (n : ℕ) (ψ φ : (Λ × ℤ) × (J →₀ ℕ))
        (P₁ : ι →₀ ℕ) (Λ₁ : List ((Λ × ℤ) × (J →₀ ℕ))),
        P₁ l₀ = 0 →
        (P₁.toMultiset.sort (· ≤ ·)).length = Λ₁.length →
        ((val βd, kd), (0 : J →₀ ℕ)) + ψ + φ + Λ₁.sum = ((val β, k), m) →
        Y_fam n ψ ≠ 0 →
        X_fam φ ≠ 0 →
        ((Λ₁.zip (P₁.toMultiset.sort (· ≤ ·))).map fun p => U_fam p.2 p.1).prod ≠ 0 →
        wt βd ≤ wt β ∧ (P₁.sum fun _ c => c) ≤ R_max := by
  have hwt_nonneg : ∀ x : M, 0 ≤ wt x := fun x => by
    by_cases hx : x = 0
    · subst hx; simp
    · exact le_of_lt (hwt_pos x hx)
  have hval0 : val 0 = 0 := by
    have h := hvadd 0 0; rw [add_zero] at h
    exact add_left_cancel (a := val 0) (by simpa using h.symm)
  have hSM_fin : {x : M | wt x ≤ wt β}.Finite :=
    (hwt_fin (wt β + 1)).subset fun x (hx : wt x ≤ wt β) =>
      (lt_of_le_of_lt hx (lt_add_one _) : wt x < wt β + 1)
  let S_M : Finset M := hSM_fin.toFinset
  have hSM_mem : ∀ x : M, wt x ≤ wt β → x ∈ S_M := fun x hx => (Set.Finite.mem_toFinset _).mpr hx
  let S_pos : Finset M := S_M.filter (· ≠ 0)
  obtain ⟨ε, hε_pos, hε_le⟩ : ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ S_M, x ≠ 0 → ε ≤ wt x := by
    by_cases hne : S_pos.Nonempty
    · obtain ⟨m₀, hm₀, hmin⟩ := S_pos.exists_min_image wt hne
      refine ⟨wt m₀, hwt_pos m₀ (Finset.mem_filter.mp hm₀).2, fun x hx hx0 =>
        hmin x (Finset.mem_filter.mpr ⟨hx, hx0⟩)⟩
    · refine ⟨1, zero_lt_one, fun x hx hx0 =>
        absurd ⟨x, Finset.mem_filter.mpr ⟨hx, hx0⟩⟩ hne⟩
  let deg_m : ℕ := m.sum (fun _ c => c)
  let R_wt : ℕ := Nat.floor (wt β / ε)
  refine ⟨R_wt + deg_m, fun βd kd n ψ φ P₁ Λ₁ hP0 hlen hsum hYne hXne hUne => ?_⟩
  have hψ_rng : ψ.1.1 ∈ Set.range val := by by_contra h; exact hYne (hY0 n ψ.1.1 ψ.1.2 ψ.2 h)
  have hφ_rng : φ.1.1 ∈ Set.range val := by by_contra h; exact hXne (hX0 φ.1.1 φ.1.2 φ.2 h)
  rcases hψ_rng with ⟨βψ, hβψ⟩
  rcases hφ_rng with ⟨βφ, hβφ⟩
  let Z : List (((Λ × ℤ) × (J →₀ ℕ)) × ι) := Λ₁.zip (P₁.toMultiset.sort (· ≤ ·))
  have hZ_ne : ∀ p ∈ Z, U_fam p.2 p.1 ≠ 0 := fun p hp h0 =>
    hUne (List.prod_eq_zero (List.mem_map.mpr ⟨p, hp, h0⟩))
  have hZ_rng : ∀ p ∈ Z, p.1.1.1 ∈ Set.range val := fun p hp => by
    by_contra h; exact hZ_ne p hp (hU0 p.2 p.1.1.1 p.1.1.2 p.1.2 h)
  have hpull : ∀ (ls : List ((Λ × ℤ) × (J →₀ ℕ))),
      (∀ b ∈ ls, b.1.1 ∈ Set.range val) →
      ∃ (βs : List M) (hβlen : βs.length = ls.length),
        (∀ a : Fin ls.length, val (βs.get (Fin.cast hβlen.symm a)) = (ls.get a).1.1) ∧
        val βs.sum = ls.sum.1.1 := by
    intro ls
    induction ls with
    | nil => intro _; exact ⟨[], rfl, fun a => Fin.elim0 a, hval0⟩
    | cons b rest ih =>
      intro h
      obtain ⟨βb, hβb⟩ := h b (List.mem_cons_self ..)
      obtain ⟨βs, hlen_s, hget_s, hsum_s⟩ := ih (fun x hx => h x (List.mem_cons_of_mem b hx))
      refine ⟨βb :: βs, by simp [hlen_s], fun a => Fin.cases hβb (fun a' => hget_s a') a, ?_⟩
      rw [List.sum_cons, hvadd, hβb, hsum_s]; rfl
  have hΛ_rng : ∀ b ∈ Λ₁, b.1.1 ∈ Set.range val := by
    intro b hb
    obtain ⟨a, ha, rfl⟩ := List.getElem_of_mem hb
    have haZ : a < Z.length := by simp [Z, hlen, ha]
    have hget : Z[a] = (Λ₁[a], (P₁.toMultiset.sort (· ≤ ·))[a]'(by omega)) := by simp [Z]
    exact hZ_rng _ (hget ▸ List.getElem_mem haZ)
  obtain ⟨βs, hβs_len, hβs_get, hβs_sum⟩ := hpull Λ₁ hΛ_rng
  have hβ_tot : βd + βψ + βφ + βs.sum = β := hval <| by
    rw [hvadd, hvadd, hvadd, hβψ, hβφ, hβs_sum]
    have h1 := congrArg (fun s : (Λ × ℤ) × (J →₀ ℕ) => s.1.1) hsum
    simpa using h1
  have hm_tot : ψ.2 + φ.2 + Λ₁.sum.2 = m := by
    have h1 := congrArg Prod.snd hsum
    simpa using h1
  have hwt_sum : wt βd + wt βψ + wt βφ + (βs.map wt).sum = wt β := by
    have h1 := congrArg wt hβ_tot
    rw [map_add, map_add, map_add, map_list_sum] at h1
    exact h1
  have hwt_βs_nn : 0 ≤ (βs.map wt).sum :=
    List.sum_nonneg fun x hx => by obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx; exact hwt_nonneg y
  have hwt_d : wt βd ≤ wt β := by linarith [hwt_nonneg βψ, hwt_nonneg βφ, hwt_βs_nn]
  have hwt_each : ∀ a : Fin Λ₁.length, wt (βs.get (Fin.cast hβs_len.symm a)) ≤ wt β := by
    intro a
    have hmem : wt (βs.get (Fin.cast hβs_len.symm a)) ∈ βs.map wt :=
      List.mem_map.mpr ⟨_, List.get_mem _ _, rfl⟩
    have hle : wt (βs.get (Fin.cast hβs_len.symm a)) ≤ (βs.map wt).sum :=
      List.single_le_sum (fun x hx => by
        obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx; exact hwt_nonneg y) _ hmem
    linarith [hwt_nonneg βd, hwt_nonneg βψ, hwt_nonneg βφ]
  let idx_nzβ : Finset (Fin Λ₁.length) :=
    Finset.univ.filter fun a => βs.get (Fin.cast hβs_len.symm a) ≠ 0
  have hcard_nzβ : idx_nzβ.card ≤ R_wt := by
    have hsum_le : ∑ a ∈ idx_nzβ, ε ≤ (βs.map wt).sum := by
      calc ∑ a ∈ idx_nzβ, ε
          ≤ ∑ a ∈ idx_nzβ, wt (βs.get (Fin.cast hβs_len.symm a)) :=
            Finset.sum_le_sum fun a ha =>
              hε_le _ (hSM_mem _ (hwt_each a)) (Finset.mem_filter.mp ha).2
        _ ≤ ∑ a : Fin Λ₁.length, wt (βs.get (Fin.cast hβs_len.symm a)) :=
            Finset.sum_le_univ_sum_of_nonneg fun a => hwt_nonneg _
        _ = (βs.map wt).sum := by
            rw [← List.sum_ofFn]
            congr 1
            apply List.ext_getElem (by simp [hβs_len])
            intro i hi1 hi2
            simp [List.getElem_ofFn]
    rw [Finset.sum_const, nsmul_eq_mul] at hsum_le
    have hle_wt : (idx_nzβ.card : ℝ) * ε ≤ wt β := by
      linarith [hwt_nonneg βd, hwt_nonneg βψ, hwt_nonneg βφ]
    exact Nat.le_floor ((le_div_iff₀ hε_pos).mpr hle_wt)
  let idx_nzm : Finset (Fin Λ₁.length) := Finset.univ.filter fun a => (Λ₁.get a).2 ≠ 0
  have hcard_nzm : idx_nzm.card ≤ deg_m := by
    have hdeg_add : ∀ m₁ m₂ : J →₀ ℕ,
        (m₁ + m₂).sum (fun _ c => c) = m₁.sum (fun _ c => c) + m₂.sum (fun _ c => c) :=
      fun m₁ m₂ => Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)
    have hdeg_list : ∀ ls : List ((Λ × ℤ) × (J →₀ ℕ)),
        ls.sum.2.sum (fun _ c => c) = (ls.map fun x => x.2.sum (fun _ c => c)).sum := by
      intro ls
      induction ls with
      | nil => simp
      | cons x rest ih =>
        rw [List.sum_cons, Prod.snd_add, hdeg_add, List.map_cons, List.sum_cons, ih]
    have hsum_ge : idx_nzm.card ≤ Λ₁.sum.2.sum (fun _ c => c) := by
      rw [hdeg_list]
      calc idx_nzm.card = ∑ _a ∈ idx_nzm, (1 : ℕ) := by simp
        _ ≤ ∑ a ∈ idx_nzm, (Λ₁.get a).2.sum (fun _ c => c) := by
            refine Finset.sum_le_sum fun a ha => ?_
            have hne : (Λ₁.get a).2 ≠ 0 := (Finset.mem_filter.mp ha).2
            obtain ⟨j, hj⟩ := Finsupp.support_nonempty_iff.mpr hne
            have hjpos : 1 ≤ (Λ₁.get a).2 j := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hj)
            exact le_trans hjpos (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hj)
        _ ≤ ∑ a : Fin Λ₁.length, (Λ₁.get a).2.sum (fun _ c => c) :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
        _ = (Λ₁.map fun x => x.2.sum (fun _ c => c)).sum := by
            rw [← List.sum_ofFn]
            congr 1
            apply List.ext_getElem (by simp)
            intro i hi1 hi2
            simp [List.getElem_ofFn]
    have hle_tot : Λ₁.sum.2.sum (fun _ c => c) ≤ deg_m := by
      dsimp only [deg_m]; rw [← hm_tot, hdeg_add]; omega
    exact le_trans hsum_ge hle_tot
  let ℓ : Fin Λ₁.length → ι := fun a => (P₁.toMultiset.sort (· ≤ ·)).get (Fin.cast hlen.symm a)
  have hZ_at : ∀ a : Fin Λ₁.length, U_fam (ℓ a) (Λ₁.get a) ≠ 0 := by
    intro a
    have haZ : a.1 < Z.length := by simp [Z, hlen]
    have hget : Z[a.1] = (Λ₁.get a, ℓ a) := by simp [Z, ℓ]
    exact hZ_ne (Λ₁.get a, ℓ a) (hget ▸ List.getElem_mem haZ)
  have hℓ_ne0 : ∀ a : Fin Λ₁.length, ℓ a ≠ l₀ := by
    intro a heq
    have hmem : l₀ ∈ P₁.toMultiset.sort (· ≤ ·) := heq ▸ List.get_mem _ _
    rw [Multiset.mem_sort, Finsupp.mem_toMultiset, Finsupp.mem_support_iff] at hmem
    exact hmem hP0
  have hall_mem : ∀ a : Fin Λ₁.length, a ∈ idx_nzβ ∪ idx_nzm := by
    intro a
    by_contra hnot
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter] at hnot
    push Not at hnot
    have hβ0 : βs.get (Fin.cast hβs_len.symm a) = 0 := hnot.1 (Finset.mem_univ a)
    have hm0 : (Λ₁.get a).2 = 0 := hnot.2 (Finset.mem_univ a)
    have hval_a : (Λ₁.get a).1.1 = val 0 := by
      have := hβs_get a; rw [hβ0] at this; exact this.symm
    have hpt : Λ₁.get a = ((val 0, (Λ₁.get a).1.2), 0) :=
      Prod.ext (Prod.ext hval_a rfl) hm0
    have hne := hZ_at a
    rw [hpt] at hne
    exact hne (hU_zero (ℓ a) (Λ₁.get a).1.2 (hℓ_ne0 a))
  have hP1_len : (P₁.sum fun _ c => c) = Λ₁.length := by
    rw [← hlen, Multiset.length_sort, Finsupp.card_toMultiset]
    rfl
  refine ⟨hwt_d, ?_⟩
  rw [hP1_len]
  calc Λ₁.length = (Finset.univ : Finset (Fin Λ₁.length)).card := by simp
    _ ≤ (idx_nzβ ∪ idx_nzm).card := Finset.card_le_card fun a _ => hall_mem a
    _ ≤ idx_nzβ.card + idx_nzm.card := Finset.card_union_le _ _
    _ ≤ R_wt + deg_m := Nat.add_le_add hcard_nzβ hcard_nzm

end

end HodgeAtoms.BlowupCoefficientRings
