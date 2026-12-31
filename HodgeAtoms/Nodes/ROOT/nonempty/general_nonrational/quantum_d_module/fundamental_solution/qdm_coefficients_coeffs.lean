module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.coefficient_extensions.finite_bulk_filtration_matching.z_bulk_series_coefficient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.coefficient_extensions.finite_bulk_filtration_matching.z_bulk_series_coefficient.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.coefficient_extensions.novikov_bulk_substitution.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.descended_novikov_coefficients.z_coefficient.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.string_divisor_pullback.bulk_series_ring
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.novikov_coefficient_api.api
public import TauCeti.RingTheory.SuperMvPowerSeries.Basic
public import Mathlib.Data.Finsupp.Order

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open scoped Classical DirectSum

namespace HodgeAtoms

open Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

/-- The coefficient vector of a squarefree monomial profile: the coordinate `(j, k)` of
`coeffs f d m` is the signed Novikov coefficient of `f j` at weight
`2k + g d + weight(dτ, m)` and signed label `(k, d, evenM, oddS)`. -/
theorem qdmCoefficients_apply
    (Y : SmoothProjectiveComplexVariety)
    (A : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.scheme)
    (hA : IsAmple Y.scheme A) (L : ℕ)
    (φ : Module.Basis (Fin (L + 1)) ℚ
      (DirectSum ℕ (fun n => Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) n)))
    (deg : Fin (L + 1) → ℕ)
    (hφ : ∀ j, ∃ a, φ j = DirectSum.of _ (deg j) a)
    (hunit : φ 0 = DirectSum.of _ 0
      (Singular.cohomologyUnitZero ℚ (TopCat.of (ComplexPoint Y.over))))
    (S : RingCat)
    (hT : S = actualZBulkSeriesRing Y A hA L φ deg hφ hunit)
    (f : Fin (L + 1) → S)
    (d : effectiveNumericalCurveClasses Y.structureMap)
    (m : Fin (L + 1) →₀ ℕ) (j : Fin (L + 1)) (k : ℕ)
    (hst : TauCeti.OddSquarefree (fun i => (deg i : ZMod 2)) m) :
    let J := Fin (L + 1)
    let g := novikov_ring.actualNovikovGrading Y.over (TopologicalSpace.dim Y.over.left)
    let dτ : J → ℤ := fun i => 2 - (deg i : ℤ)
    let coeffs (f : J → S) (d : effectiveNumericalCurveClasses Y.structureMap)
        (m : J →₀ ℕ) : (J × ℕ) →₀ ℂ :=
      if TauCeti.OddSquarefree (fun i => (deg i : ZMod 2)) m then
        ∑ j : J,
          let fj : actualZBulkSeriesRing Y A hA L φ deg hφ hunit := hT ▸ f j
          ∑ w ∈ actualZBulkSeriesRingWeights Y A hA L φ deg hφ hunit fj,
            let diff : ℤ := w - g d - Finsupp.weight dτ m
            if 0 ≤ diff ∧ diff % 2 = 0 then
              let k' : ℕ := (diff / 2).toNat
              let evenM : {i : J // Even (deg i)} →₀ ℕ :=
                Finsupp.ofSupportFinite (fun i => m i.1)
                  (Set.finite_univ.subset (Set.subset_univ _))
              let oddS : Finset {i : J // Odd (deg i)} :=
                Finset.univ.filter (fun i => m i.1 ≠ 0)
              Finsupp.single (j, k')
                (actualZBulkSignedNovikovCoefficient Y A hA L φ deg hφ hunit w
                  ((k', d), (evenM, oddS)) fj)
            else 0
      else 0
    let evenM : {i : J // Even (deg i)} →₀ ℕ :=
      Finsupp.ofSupportFinite (fun i => m i.1)
        (Set.finite_univ.subset (Set.subset_univ _))
    let oddS : Finset {i : J // Odd (deg i)} :=
      Finset.univ.filter (fun i => m i.1 ≠ 0)
    let κ (x : actualZBulkSeriesRing Y A hA L φ deg hφ hunit) (k : ℕ)
        (d : effectiveNumericalCurveClasses Y.structureMap) (m : J →₀ ℕ) : ℂ :=
      actualZBulkSignedNovikovCoefficient Y A hA L φ deg hφ hunit
        (2 * (k : ℤ) + g d + Finsupp.weight dτ m)
        ((k, d), (evenM, oddS)) x
    coeffs f d m (j, k) = κ (hT ▸ f j) k d m := by
  classical
  intro J g dτ coeffs evenM oddS κ
  have hhalf : ∀ {a : ℤ} {kk : ℕ}, 0 ≤ a → a % 2 = 0 →
      ((a / 2).toNat = kk ↔ a = 2 * (kk : ℤ)) := by
    intro a kk h0 he
    have hmul : a / 2 * 2 = a := Int.ediv_mul_cancel_of_emod_eq_zero he
    have hq : 0 ≤ a / 2 := Int.ediv_nonneg h0 (by norm_num)
    constructor
    · intro h
      have hq' : ((a / 2).toNat : ℤ) = a / 2 := Int.toNat_of_nonneg hq
      have hk : (kk : ℤ) = a / 2 := by rw [← h]; exact hq'
      rw [← hmul, ← hk]
      ring
    · intro h
      have hqk : a / 2 = (kk : ℤ) := by
        rw [h]
        exact Int.ediv_eq_of_eq_mul_right (by norm_num) (by ring)
      rw [hqk, Int.toNat_natCast]
  set w0 : ℤ := 2 * (k : ℤ) + g d + Finsupp.weight dτ m with hw0
  have harith : ∀ w : ℤ,
      (0 ≤ w - g d - Finsupp.weight dτ m ∧
          (w - g d - Finsupp.weight dτ m) % 2 = 0 ∧
          ((w - g d - Finsupp.weight dτ m) / 2).toNat = k) ↔ w = w0 := by
    intro w
    constructor
    · rintro ⟨h0, he, hk⟩
      have htwice := (hhalf h0 he).mp hk
      dsimp only [w0]
      omega
    · intro hweq
      subst hweq
      have hdiff : w0 - g d - Finsupp.weight dτ m = 2 * (k : ℤ) := by
        dsimp only [w0]
        ring
      refine ⟨?_, ?_, ?_⟩
      · rw [hdiff]; omega
      · rw [hdiff, Int.mul_emod_right]
      · apply (hhalf (by rw [hdiff]; omega) (by rw [hdiff, Int.mul_emod_right])).mpr
        rw [hdiff]
  have hst' : TauCeti.OddSquarefree (fun i : J => (deg i : ZMod 2)) m := hst
  have hEval :
      coeffs f d m (j, k) =
        if w0 ∈ actualZBulkSeriesRingWeights Y A hA L φ deg hφ hunit (hT ▸ f j) then
          actualZBulkSignedNovikovCoefficient Y A hA L φ deg hφ hunit w0
            ((k, d), (evenM, oddS)) (hT ▸ f j)
        else 0 := by
    dsimp only [coeffs]
    rw [if_pos hst']
    rw [Finsupp.finsetSum_apply]
    rw [Finset.sum_eq_single j]
    · rw [Finsupp.finsetSum_apply]
      trans (∑ w ∈ actualZBulkSeriesRingWeights Y A hA L φ deg hφ hunit (hT ▸ f j),
          if w = w0 then
            actualZBulkSignedNovikovCoefficient Y A hA L φ deg hφ hunit w0
              ((k, d), (evenM, oddS)) (hT ▸ f j)
          else 0)
      · apply Finset.sum_congr rfl
        intro w _
        by_cases hcond : 0 ≤ w - g d - Finsupp.weight dτ m ∧
            (w - g d - Finsupp.weight dτ m) % 2 = 0
        · rw [if_pos hcond]
          by_cases hw : w = w0
          · subst hw
            have hdiff : w0 - g d - Finsupp.weight dτ m = 2 * (k : ℤ) := by
              dsimp only [w0]
              ring
            have hk : ((w0 - g d - Finsupp.weight dτ m) / 2).toNat = k := by
              apply (hhalf hcond.1 hcond.2).mpr
              rw [hdiff]
            rw [hk, Finsupp.single_apply, if_pos rfl, if_pos rfl]
          · have hnot : ¬ ((w - g d - Finsupp.weight dτ m) / 2).toNat = k := by
              intro hk
              have hp : 0 ≤ w - g d - Finsupp.weight dτ m ∧
                  (w - g d - Finsupp.weight dτ m) % 2 = 0 ∧
                  ((w - g d - Finsupp.weight dτ m) / 2).toNat = k :=
                ⟨hcond.1, hcond.2, hk⟩
              exact hw ((harith w).mp hp)
            rw [Finsupp.single_apply]
            have hne : (j, ((w - g d - Finsupp.weight dτ m) / 2).toNat) ≠ (j, k) := by
              intro h
              exact hnot (congrArg Prod.snd h)
            rw [if_neg hne, if_neg hw]
        · rw [if_neg hcond]
          by_cases hw : w = w0
          · subst hw
            have hdiff : w0 - g d - Finsupp.weight dτ m = 2 * (k : ℤ) := by
              dsimp only [w0]
              ring
            have hcond' : 0 ≤ w0 - g d - Finsupp.weight dτ m ∧
                (w0 - g d - Finsupp.weight dτ m) % 2 = 0 := by
              rw [hdiff]
              exact ⟨by omega, Int.mul_emod_right _ _⟩
            exact absurd hcond' hcond
          · rw [if_neg hw]
            rfl
      · rw [Finset.sum_ite_eq']
    · intro j' _ hjne
      rw [Finsupp.finsetSum_apply]
      apply Finset.sum_eq_zero
      intro w _
      by_cases hcond : 0 ≤ w - g d - Finsupp.weight dτ m ∧
          (w - g d - Finsupp.weight dτ m) % 2 = 0
      · rw [if_pos hcond]
        rw [Finsupp.single_apply]
        have hne : (j', ((w - g d - Finsupp.weight dτ m) / 2).toNat) ≠ (j, k) := by
          intro h
          exact hjne (congrArg Prod.fst h)
        rw [if_neg hne]
      · rw [if_neg hcond]
        rfl
    · intro hjnot
      exact absurd (Finset.mem_univ j) hjnot
  rw [hEval]
  dsimp only [κ]
  rw [hw0]
  by_cases hmem : w0 ∈ actualZBulkSeriesRingWeights Y A hA L φ deg hφ hunit (hT ▸ f j)
  · rw [if_pos hmem]
  · rw [if_neg hmem]
    exact (actualZBulkSignedNovikovCoefficient_eq_zero_of_notMem_weights Y A hA L φ deg hφ
      hunit w0 ((k, d), (evenM, oddS)) (hT ▸ f j) hmem).symm

end HodgeAtoms
