module

public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.Algebra.Polynomial.Laurent
public import TauCeti.RingTheory.NovikovSeries.Basic
public import TauCeti.RingTheory.SuperMvPowerSeries.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.reconstruction_link.blowup_value_coefficient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.bulk_series_value
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_actual_public.LaurentConeBulkActual
public import HodgeAtoms.Nodes.«def».iritani.finite_cone_bulk_completion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.bulk_series_value.of_coefficients

public section

open CategoryTheory
open scoped Classical

namespace HodgeAtoms

open BlowupCoefficientRings

/-- Transport the defining formula of `blowupValueCoefficient` across a `HEq` of curve monoids
without unfolding the underlying completion package. -/
theorem blowupValueCoefficient_heq (r : ℕ)
    (C₁ C₂ : Type) [inst1 : AddCommMonoid C₁] [inst2 : AddCommMonoid C₂]
    (hC : C₁ = C₂) (hinst : HEq inst1 inst2)
    (deg₁ : C₁ →+ ℤ) (wt₁ : C₁ →+ ℝ)
    (deg₂ : C₂ →+ ℤ) (wt₂ : C₂ →+ ℝ)
    (hdeg : HEq deg₁ deg₂) (hwt : HEq wt₁ wt₂)
    (db : {k : ℕ // 0 < k} → ℕ)
    (data₁ : ConeBulkCompletionData ℂ (blowupLaurent ℂ (r : ℤ)).1
      (blowupLaurent ℂ (r : ℤ)).2.2.2.1 C₁ deg₁ wt₁ db)
    (data₂ : ConeBulkCompletionData ℂ (blowupLaurent ℂ (r : ℤ)).1
      (blowupLaurent ℂ (r : ℤ)).2.2.2.1 C₂ deg₂ wt₂ db)
    (hdata : HEq data₁ data₂)
    {A : AlgCat.{0} ℂ}
    (hA₁ : A = coneBulkCompletedAlgebra data₁)
    (hA₂ : A = coneBulkCompletedAlgebra data₂)
    (c₁ : C₁) (c₂ : C₂) (hc : HEq c₁ c₂) (k ζ : ℤ) (v : A) :
    @blowupValueCoefficient r C₂ inst2 deg₂ wt₂ db data₂ A hA₂ c₂ k ζ v =
      if 0 ≤ ζ then (blowupLaurent ℂ (r : ℤ)).2.2.2.2.1.2.2 ζ.toNat k
        (coneBulkCoefficient data₁ c₁ (0, ∅) ((eqToIso hA₁).toAlgEquiv v)) else 0 := by
  subst hC
  cases eq_of_heq hinst
  cases eq_of_heq hdeg
  cases eq_of_heq hwt
  cases eq_of_heq hdata
  cases eq_of_heq hc
  rw [blowupValueCoefficient_eq]

/-- Given elements `t` and `E` in a completed algebra `A ≃ coneBulkCompletedAlgebra data` whose
Laurent-bulk coefficients match `U` and signed `ΨW`, with vanishing outside `Set.range curve₁` and
outside `Finset.univ.map τIndex`, and nonnegativity of `y`-powers in `ΨW`, every `t i` and `E i j`
is the bulk series value of the restricted coordinate series `coords i` and signed comparison
series `Ψ i j`. -/
theorem kirwanSlice_series_values
    (r : ℕ)
    (C₁ C₂ : Type) [inst1 : AddCommMonoid C₁] [inst2 : AddCommMonoid C₂]
    (hC : C₁ = C₂) (hinst : HEq inst1 inst2)
    (degC : C₁ →+ ℤ) (wt : C₁ →+ ℝ)
    (db : {k : ℕ // 0 < k} → ℕ)
    (data : ConeBulkCompletionData ℂ (blowupLaurent ℂ (r : ℤ)).1
      (blowupLaurent ℂ (r : ℤ)).2.2.2.1 C₁ degC wt db)
    {A : AlgCat.{0} ℂ} (hA : A = coneBulkCompletedAlgebra data)
    {τA : TopologicalSpace A} {z a : A}
    {Q₁ : C₁ → A} {Q₂ : C₂ → A} (hQ : HEq Q₁ Q₂) {b : {k : ℕ // 0 < k} → A}
    (hcoords : LaurentConeBulkCoordinatesOn (if Even (r : ℤ) then (-2 : ℤ) else -1)
      (blowupLaurent ℂ (r : ℤ)) C₁ degC wt db data A τA z a Q₁ b)
    (ops : @LaurentConeBulkOperators A _ _ τA C₂ inst2 db z a Q₂ b)
    (hfin : ∀ B : ℝ, {q : C₁ | wt q < B}.Finite)
    {D₀ D₁ : Type} [AddCommMonoid D₀] [AddCommMonoid D₁]
    {e₀ : D₀ →+ ℝ} {e₁ : D₁ →+ ℝ}
    (curve₀ : D₀ → D₁)
    (curve₁ : D₀ → C₁) (curve₂ : D₀ → C₂)
    (hcurveEq : HEq curve₁ curve₂) (hcurve_inj : Function.Injective curve₁)
    {K : Type} [Fintype K] [LinearOrder K]
    (p : K → ZMod 2)
    (τIndex : K ↪ {k : ℕ // 0 < k}) (hτ_mono : StrictMono τIndex)
    (hparity : ∀ j : K, p j = 1 ↔ Odd (db (τIndex j)))
    (β : K → A) (hβ : ∀ i, β i = b (τIndex i))
    (U : K → TauCeti.NovikovSeries
      (TauCeti.SuperMvPowerSeries p (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ))) _ e₁)
    (ΨW : Matrix K K (TauCeti.NovikovSeries
      (TauCeti.SuperMvPowerSeries p (AlgHom.id (LaurentSeries (LaurentPolynomial ℂ))
        (LaurentSeries (LaurentPolynomial ℂ)))) _ e₁))
    (coords : K → TauCeti.NovikovSeries
      (TauCeti.SuperMvPowerSeries p (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ))) _ e₀)
    (Ψ : Matrix K K (TauCeti.NovikovSeries
      (TauCeti.SuperMvPowerSeries p (AlgHom.id (LaurentSeries (LaurentPolynomial ℂ))
        (LaurentSeries (LaurentPolynomial ℂ)))) _ e₀))
    (t : K → A) (E : K → K → A)
    (hD_coord_mem : ∀ i, (eqToIso hA).toAlgEquiv (t i) ∈
      finiteConeBulkCompletion data (Finset.univ.map τIndex))
    (hD_coord :
      let stride : ℤ := if Even r then 1 else 2
      ∀ (i : K) (d : D₀) (n : K →₀ ℕ) (m : ℕ) (k : ℤ),
        (∀ j, Odd (db (τIndex j)) → n j ≤ 1) →
        (blowupLaurent ℂ (r : ℤ)).2.2.2.2.1.2.2 m k (coneBulkCoefficient data (curve₁ d)
            ((Finsupp.mapDomain τIndex n).subtypeDomain (fun j => Even (db j)),
              (Finsupp.mapDomain τIndex n).support.subtype (fun j => Odd (db j)))
            ((eqToIso hA).toAlgEquiv (t i))) =
          if m = 0 ∧ stride ∣ k then (((U i).coeff (curve₀ d)).coeff n).coeff (k / stride) else 0)
    (hD_mat_mem : ∀ i j, (eqToIso hA).toAlgEquiv (E i j) ∈
      finiteConeBulkCompletion data (Finset.univ.map τIndex))
    (hD_mat :
      ∀ (i j : K) (d : D₀) (n : K →₀ ℕ) (m : ℕ) (k : ℤ),
        (∀ l, Odd (db (τIndex l)) → n l ≤ 1) →
        (blowupLaurent ℂ (r : ℤ)).2.2.2.2.1.2.2 m k (coneBulkCoefficient data (curve₁ d)
            ((Finsupp.mapDomain τIndex n).subtypeDomain (fun j => Even (db j)),
              (Finsupp.mapDomain τIndex n).support.subtype (fun j => Odd (db j)))
            ((eqToIso hA).toAlgEquiv (E i j))) =
          (-1 : ℂ) ^ (TauCeti.oddDegree p n * (p i).val) *
            ((((ΨW i j).coeff (curve₀ d)).coeff n).coeff k).coeff (m : ℤ))
    (hvanish : ∀ c : C₁, c ∉ Set.range curve₁ →
      (∀ i mb, coneBulkCoefficient data c mb ((eqToIso hA).toAlgEquiv (t i)) = 0) ∧
      ∀ i j mb, coneBulkCoefficient data c mb ((eqToIso hA).toAlgEquiv (E i j)) = 0)
    (hnonneg : ∀ (i j : K) (d : D₀) (m : K →₀ ℕ) (k : ℤ) (y : ℤ), y < 0 →
      ((((ΨW i j).coeff (curve₀ d)).coeff m).coeff k).coeff y = 0)
    (hcoordC : ∀ i d m k, (((coords i).coeff d).coeff m).coeff k =
      if ((if Even r then 1 else 2 : ℕ) : ℤ) ∣ k then
        (((U i).coeff (curve₀ d)).coeff m).coeff (k / ((if Even r then 1 else 2 : ℕ) : ℤ)) else 0)
    (hPsiC : ∀ i j d m k y, ((((Ψ i j).coeff d).coeff m).coeff k).coeff y =
      ((((ΨW i j).coeff (curve₀ d)).coeff m).coeff k).coeff y)
    (lc : C₂ → ℤ → ℤ → A → ℂ)
    (hlc : ∀ (c₁ : C₁) (c₂ : C₂), HEq c₁ c₂ → ∀ k ζ v,
      lc c₂ k ζ v = if 0 ≤ ζ then (blowupLaurent ℂ (r : ℤ)).2.2.2.2.1.2.2 ζ.toNat k
        (coneBulkCoefficient data c₁ (0, ∅) ((eqToIso hA).toAlgEquiv v)) else 0) :
    (∀ i, IsBulkSeriesValue ops lc curve₂ β
      (fun d m k ζ => if ζ = 0 then (((coords i).coeff d).coeff m).coeff k else 0) (t i)) ∧
    ∀ i j, IsBulkSeriesValue ops lc curve₂ β
      (fun d m k ζ => (-1 : ℂ) ^ (TauCeti.oddDegree p m * (p i).val) *
        ((((Ψ i j).coeff d).coeff m).coeff k).coeff ζ) (E i j) := by
  subst hC
  cases eq_of_heq hinst
  cases eq_of_heq hQ
  cases eq_of_heq hcurveEq
  have hlc_eq : (fun c k ζ v => if 0 ≤ ζ then (blowupLaurent ℂ (r : ℤ)).2.2.2.2.1.2.2 ζ.toNat k
      (coneBulkCoefficient data c (0, ∅) ((eqToIso hA).toAlgEquiv v)) else 0) = lc := by
    funext c k ζ v
    exact (hlc c c HEq.rfl k ζ v).symm
  have hβ_eq : (fun i => b (τIndex i)) = β := (funext hβ).symm
  subst hlc_eq
  subst hβ_eq
  have hnotsq : ∀ (n : K →₀ ℕ),
      (¬ ∀ j, Odd (db (τIndex j)) → n j ≤ 1) → ¬ TauCeti.OddSquarefree p n := by
    intro n hn hsq
    rw [TauCeti.oddSquarefree_iff] at hsq
    exact hn fun j hj => hsq j ((hparity j).mpr hj)
  have hcoordC' : ∀ (i : K) (d : D₀) (m : K →₀ ℕ) (k : ℤ),
      (((coords i).coeff d).coeff m).coeff k =
        if (if Even r then (1 : ℤ) else 2) ∣ k then
          (((U i).coeff (curve₀ d)).coeff m).coeff
            (k / (if Even r then (1 : ℤ) else 2)) else 0 := by
    intro i d m k
    have h := hcoordC i d m k
    by_cases he : Even r <;> simpa [he] using h
  constructor
  · intro i
    refine isBulkSeriesValue_of_coefficients r C₁ degC wt db data hA hcoords ops hfin
      curve₁ hcurve_inj τIndex hτ_mono
      (fun d m k ζ => if ζ = 0 then (((coords i).coeff d).coeff m).coeff k else 0) (t i)
      ?_ ?_ ?_
    · intro d n hn k ζ
      have hz : ((coords i).coeff d).coeff n = 0 :=
        TauCeti.SuperMvPowerSeries.coeff_eq_zero_of_not_oddSquarefree
          ((coords i).coeff d) (hnotsq n hn)
      by_cases hζ : ζ = 0
      · rw [ite_eq_left hζ, hz, HahnSeries.coeff_zero]
      · rw [ite_eq_right hζ]
    · intro d n hAllow k ζ
      by_cases hζ0 : ζ = 0
      · subst hζ0
        have hcoord := hD_coord i d n 0 k hAllow
        rw [ite_eq_left rfl, ite_eq_left le_rfl, Int.toNat_zero, hcoord, hcoordC' i d n k]
        by_cases hdiv : (if Even r then (1 : ℤ) else 2) ∣ k
        · rw [ite_eq_left hdiv, ite_eq_left (And.intro rfl hdiv)]
        · rw [ite_eq_right hdiv, ite_eq_right (fun h : (0 : ℕ) = 0 ∧ _ => hdiv h.2)]
      · rw [ite_eq_right hζ0]
        by_cases hζpos : 0 ≤ ζ
        · rw [ite_eq_left hζpos]
          have hcoord := hD_coord i d n ζ.toNat k hAllow
          have htoNat : ζ.toNat ≠ 0 := by omega
          rw [hcoord, ite_eq_right (fun h => htoNat h.1)]
        · rw [ite_eq_right hζpos]
    · intro c ν hcond
      rcases hcond with hc | hν
      · exact (hvanish c hc).1 i ν
      · have hmem := (mem_finiteConeBulkCompletion data (Finset.univ.map τIndex)
            ((eqToIso hA).toAlgEquiv (t i))).mp (hD_coord_mem i)
        refine hmem c ν ?_
        rcases hν with ⟨k, hk, hkn⟩ | ⟨k, hk, hkn⟩
        · left
          refine ⟨k, hk, fun hm => hkn ?_⟩
          obtain ⟨j, -, hj⟩ := Finset.mem_map.mp hm
          exact ⟨j, hj⟩
        · right
          refine ⟨k, hk, fun hm => hkn ?_⟩
          obtain ⟨j, -, hj⟩ := Finset.mem_map.mp hm
          exact ⟨j, hj⟩
  · intro i j
    refine isBulkSeriesValue_of_coefficients r C₁ degC wt db data hA hcoords ops hfin
      curve₁ hcurve_inj τIndex hτ_mono
      (fun d m k ζ => (-1 : ℂ) ^ (TauCeti.oddDegree p m * (p i).val) *
        ((((Ψ i j).coeff d).coeff m).coeff k).coeff ζ) (E i j)
      ?_ ?_ ?_
    · intro d n hn k ζ
      have hz : ((Ψ i j).coeff d).coeff n = 0 :=
        TauCeti.SuperMvPowerSeries.coeff_eq_zero_of_not_oddSquarefree
          ((Ψ i j).coeff d) (hnotsq n hn)
      simp [hz]
    · intro d n hAllow k ζ
      by_cases hζ : 0 ≤ ζ
      · rw [ite_eq_left hζ]
        have hmat := hD_mat i j d n ζ.toNat k hAllow
        rw [hmat, Int.toNat_of_nonneg hζ, hPsiC i j d n k ζ]
      · rw [ite_eq_right hζ]
        have hlt : ζ < 0 := lt_of_not_ge hζ
        have hzero := hnonneg i j d n k ζ hlt
        rw [hPsiC i j d n k ζ, hzero, mul_zero]
    · intro c ν hcond
      rcases hcond with hc | hν
      · exact (hvanish c hc).2 i j ν
      · have hmem := (mem_finiteConeBulkCompletion data (Finset.univ.map τIndex)
            ((eqToIso hA).toAlgEquiv (E i j))).mp (hD_mat_mem i j)
        refine hmem c ν ?_
        rcases hν with ⟨k, hk, hkn⟩ | ⟨k, hk, hkn⟩
        · left
          refine ⟨k, hk, fun hm => hkn ?_⟩
          obtain ⟨l, -, hl⟩ := Finset.mem_map.mp hm
          exact ⟨l, hl⟩
        · right
          refine ⟨k, hk, fun hm => hkn ?_⟩
          obtain ⟨l, -, hl⟩ := Finset.mem_map.mp hm
          exact ⟨l, hl⟩

end HodgeAtoms
