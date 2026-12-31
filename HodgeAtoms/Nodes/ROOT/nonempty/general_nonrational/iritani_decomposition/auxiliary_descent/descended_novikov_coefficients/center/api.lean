module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_coefficient_extension.center_laurent_series_substitution_public.centerLaurentSeriesSubstitutionSpec
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.actual_novikov_to_bulk
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.descended_novikov_coefficients.reading
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.descended_novikov_coefficients.source
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.laurent_graded_completion.api
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_coefficient_extension.center_laurent_series_substitution_public.centerLaurentSeriesSubstitutionSpec
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.descended_novikov_coefficients.scalar
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.laurent_graded_completion.coefficient_polynomial_map

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.coefficient_extensions.finite_bulk_filtration_matching.completion_split_comparison.z_bulk_signed_exponent.zero
public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open scoped BigOperators Classical TensorProduct DirectSum

namespace HodgeAtoms

open BlowupCoefficientRings
open Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

section

variable (Z : SmoothProjectiveComplexVariety)
    (AZ : TauCeti.AlgebraicGeometry.InvertibleSheaf Z.scheme)
    (hAZ : IsAmple Z.scheme AZ)
    (L : ℕ) (φ : Module.Basis (Fin (L + 1)) ℚ (DirectSum ℕ (fun n =>
      Singular.Cohomology ℚ (TopCat.of (ComplexPoint Z.over)) n)))
    (e : Fin (L + 1) → ℕ) (hφ : ∀ i, ∃ a, φ i = DirectSum.of _ (e i) a)
    (hunit : φ 0 = DirectSum.of _ 0 (Singular.cohomologyUnitZero ℚ
      (TopCat.of (ComplexPoint Z.over))))
    (d : {a : ℕ // 0 < a} → ℕ)
    (j : Fin (L + 1) → {a : ℕ // 0 < a}) (hj : Function.Injective j)
    (hd : ∀ i, d (j i) = e i)
    (C : Type) [AddCommMonoid C] (degC : C →+ ℤ)
    (wt : C →+ ℝ) (degA : ℤ)
    (laur : LaurentGradedCompletionData ℂ 2 degA)
    (tgt : @ConeBulkCompletionData ℂ inferInstance laur.1 laur.2.1
      laur.2.2.1 laur.2.2.2.1 C inferInstance degC wt d)

local notation "MZ" => effectiveNumericalCurveClasses Z.over.hom
local notation "Bcenter" => actualZBulkSeriesRing Z AZ hAZ L φ e hφ hunit

attribute [local irreducible] zBulkSeriesRing in
set_option cleanup.letToHave false in
/-- The image of a center Novikov series under a center substitution has, at one target
coefficient, the sum of the original coefficients over all curve classes with that image. -/
theorem centerLaurentSeriesSubstitutionSpec_central_coefficient
    (π : MZ →+ C) (ν : MZ →+ ℤ) (A : AlgCat ℂ) (F : Bcenter →+* A)
    (hspec : centerLaurentSeriesSubstitutionSpec Z AZ hAZ L φ e hφ hunit d j hj hd
      C degC wt degA laur tgt π ν A F)
    (f : novikovRing ℂ Z.over (TopologicalSpace.dim Z.over.left) AZ hAZ)
    (y : degreewiseBulkCoordinateCompletion tgt.quotData)
    (hy : HEq (F ((actualNovikovToBulk Z AZ hAZ L φ e hφ hunit).hom f)) y)
    (q : C) (mb : ({a : {n : ℕ // 0 < n} // Even (d a)} →₀ ℕ) ×
      Finset {a : {n : ℕ // 0 < n} // Odd (d a)}) (m : ℕ) (k : ℤ) :
    letI : CommRing laur.1 := laur.2.1
    letI : Algebra ℂ laur.1 := laur.2.2.1
    (Function.support fun δ : MZ =>
        if π δ = q ∧ mb = (0, ∅) ∧ m = 0 ∧ k = ν δ then f.1.coeff δ else 0).Finite ∧
      laur.2.2.2.2.coefficient m k (coneBulkCoefficient tgt q mb y) =
        ∑ᶠ δ : MZ, if π δ = q ∧ mb = (0, ∅) ∧ m = 0 ∧ k = ν δ then f.1.coeff δ else 0 := by
  let : CommRing laur.1 := laur.2.1
  let : Algebra ℂ laur.1 := laur.2.2.1
  obtain ⟨hT, -, hlim⟩ := hspec
  let n := TopologicalSpace.dim Z.over.left
  let g := novikov_ring.actualNovikovGrading Z.over n
  let R := novikovRing ℂ Z.over n AZ hAZ
  let pieces : ℤ → Submodule ℂ R := fun w =>
    (TauCeti.NovikovSeries.gradeBy ℂ (energyOnEffectiveNumericalClasses Z.over.hom AZ)
      g w).comap R.val.toLinearMap
  let τDegree : Fin (L + 1) → ℤ := fun i => 2 - (e i : ℤ)
  let τParity : Fin (L + 1) → ZMod 2 := fun i => (e i : ZMod 2)
  have series : ∃ _ : GradedAlgebra pieces, (∀ w : ℤ, Odd w → pieces w = ⊥) ∧
      (∀ i, (τDegree i : ZMod 2) = τParity i) :=
    actualNovikovSeries_exists Z AZ hAZ L φ e hφ hunit
  let : GradedAlgebra pieces := series.choose
  let src := zBulkSeriesRing (R := R) pieces τDegree τParity
    series.choose_spec.1 series.choose_spec.2
  let signedCoeff := zBulkSeriesCoefficient (R := R) pieces τDegree τParity
    series.choose_spec.1 series.choose_spec.2
  let Eτ := {i : Fin (L + 1) // Even (e i)}
  let Oτ := {i : Fin (L + 1) // Odd (e i)}
  let Eb := {a : {n : ℕ // 0 < n} // Even (d a)}
  let Ob := {a : {n : ℕ // 0 < n} // Odd (d a)}
  let je : Eτ ↪ Eb :=
    ⟨fun i => ⟨j i.1, hd i.1 ▸ i.2⟩, fun _ _ h =>
      Subtype.ext (hj (congrArg Subtype.val h))⟩
  let jo : Oτ ↪ Ob :=
    ⟨fun i => ⟨j i.1, hd i.1 ▸ i.2⟩, fun _ _ h =>
      Subtype.ext (hj (congrArg Subtype.val h))⟩
  let addZ : Eτ ↪ WithBot (Fin (L + 1)) :=
    ⟨fun i => i.1, fun _ _ h => Subtype.ext (WithBot.coe_injective h)⟩
  let Index := (ℕ × MZ) × ((Eτ →₀ ℕ) × Finset Oτ)
  let exponent (i : Index) : WithBot (Fin (L + 1)) →₀ ℕ :=
    Finsupp.single ⊥ i.1.1 + i.2.1.embDomain addZ +
      ∑ o ∈ i.2.2, Finsupp.single (↑o.1 : WithBot (Fin (L + 1))) 1
  let coeff (i : Index) (x : Bcenter) : ℂ :=
    if h : ∀ o : WithBot (Fin (L + 1)), Option.elim o 0 τParity = 1 →
        exponent i o ≤ 1 then
      (signedCoeff (g i.1.2 + Finsupp.weight (fun o : WithBot (Fin (L + 1)) =>
        Option.elim o 2 τDegree) (exponent i)) (exponent i) h x).1.coeff i.1.2
    else 0
  let bulkBasis := (MvPolynomial.basisMonomials Eb ℂ).tensorProduct
    (Finsupp.basisSingleOne (R := ℂ) (ι := Ob)).ExteriorAlgebra
  let σ (i : Index) : Equiv.Perm (Fin i.2.2.card) :=
    (i.2.2.orderIsoOfFin rfl).toEquiv.trans
      ((i.2.2.equivMap jo).trans
        ((i.2.2.map jo).orderIsoOfFin (Finset.card_map (f := jo))).toEquiv.symm)
  let monomial (i : Index) := (σ i).sign •
    ((laur.2.2.2.2.1.2.1
        (LaurentPolynomial.C (Polynomial.X ^ i.1.1) * LaurentPolynomial.T (ν i.1.2))
      ⊗ₜ[ℂ] AddMonoidAlgebra.single (π i.1.2) (1 : ℂ)) ⊗ₜ[ℂ]
      bulkBasis (i.2.1.embDomain je, i.2.2.map jo))
  let x : Bcenter := (actualNovikovToBulk Z AZ hAZ L φ e hφ hunit).hom f
  have hx : x = src.1.2.1.1 f := by
    exact actualNovikovToBulk_hom_central Z AZ hAZ L φ e hφ hunit f series
  have hg : ∀ (w : ℤ) (z : R), z ∈ pieces w → ∀ c : MZ, g c ≠ w → z.1.coeff c = 0 := by
    intro w z hz c hc
    by_contra h
    exact hc (TauCeti.NovikovSeries.mem_gradeBy_iff.mp hz
      (TauCeti.NovikovSeries.mem_support.mpr h))
  have hcoeff (i : Index) :
      coeff i x = if i.1.1 = 0 ∧ i.2 = (0, ∅) then f.1.coeff i.1.2 else 0 := by
    rw [hx]
    refine zBulkSeries_central_coeff R pieces g hg e series.choose_spec.1 series.choose_spec.2
      i _ (fun h1 h2 => ?_) _ (zBulkSignedExponent_def e i).symm f
    have h0 : zBulkSignedExponent e i = 0 :=
      (zBulkSignedExponent_eq_zero_iff e i).mpr
        ⟨h1, congrArg Prod.fst h2, congrArg Prod.snd h2⟩
    have hex : exponent i = zBulkSignedExponent e i := (zBulkSignedExponent_def e i).symm
    rw [hex, h0, map_zero, add_zero]
  have hl : ∀ (w : ℤ) (N : ℕ), ∃ s : Finset Index, ∀ t : Finset Index, s ⊆ t →
      (tgt.quotData.quotientTower w).limπ N (degreewiseCompletionComponent tgt.quotData y w) =
        (tgt.quotData.quotientTower w).limπ N (degreewiseCompletionComponent tgt.quotData
          (degreewiseCompletionCanonicalMap tgt.quotData
            (∑ i ∈ t, coeff i x • monomial i)) w) := by
    intro w N
    refine (hlim x w N).imp fun s hs t ht => ?_
    refine Eq.trans (congrArg (fun z => (tgt.quotData.quotientTower w).limπ N
      (degreewiseCompletionComponent tgt.quotData z w)) ?_) (hs t ht)
    exact eq_of_heq (hy.symm.trans (eqRec_heq _ _).symm)
  let e0 : MZ → Index := fun δ => ((0, δ), (0, ∅))
  have he0 : Function.Injective e0 := fun a b h => congrArg (fun i => i.1.2) h
  have hmem (n' : ℤ) : ∀ (k' : ℤ) (j' : ℕ),
      (((LaurentPolynomial.T n' : LaurentPolynomial (Polynomial ℂ)).coeff k').coeff j') ≠ 0 →
        (j' : ℤ) * 2 + k' * degA = n' * degA := by
    intro k' j' hne
    change ((AddMonoidAlgebra.single n' (1 : Polynomial ℂ)).coeff k').coeff j' ≠ 0 at hne
    rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply] at hne
    split_ifs at hne with hk
    · subst hk
      rw [Polynomial.coeff_one] at hne
      split_ifs at hne with hj'
      · subst hj'; simp
      · exact absurd rfl hne
    · simp at hne
  have hcf (δ : MZ) : laur.2.2.2.2.coefficient m k
      (laur.2.2.2.2.polynomialMap (LaurentPolynomial.T (ν δ))) =
        if m = 0 ∧ k = ν δ then 1 else 0 := by
    rw [LaurentCompletionPresentation.coefficient_polynomialMap_of_homogeneous
      laur.2.2.2.2 (ν δ * degA) _ (hmem (ν δ)) m k]
    change (((AddMonoidAlgebra.single (ν δ) (1 : Polynomial ℂ)).coeff k).coeff m) = _
    rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    by_cases hk : ν δ = k
    · rw [ite_eq_left hk, Polynomial.coeff_one]
      by_cases hm : m = 0
      · rw [ite_eq_left hm, ite_eq_left (show m = 0 ∧ k = ν δ from ⟨hm, hk.symm⟩)]
      · rw [ite_eq_right hm, ite_eq_right (fun h : m = 0 ∧ k = ν δ => hm h.1)]
    · rw [ite_eq_right hk, ite_eq_right (fun h : m = 0 ∧ k = ν δ => hk h.2.symm)]
      simp
  have hread := coneBulkCoefficient_eq_finsum_of_eventual tgt y
    (fun i => coeff i x) monomial hl e0 he0
    (fun i hi => by
      show coeff i x = 0
      rw [hcoeff i]
      refine ite_eq_right fun h => hi ⟨i.1.2, ?_⟩
      exact Prod.ext (Prod.ext h.1.symm rfl) h.2.symm)
    (fun δ => laur.2.2.2.2.polynomialMap (LaurentPolynomial.T (ν δ))) (fun δ => π δ)
    (fun δ => by
      dsimp only [monomial, e0]
      have hs : Equiv.Perm.sign (σ ((0, δ), (0, ∅))) = 1 :=
        perm_sign_eq_one_of_card_eq_zero rfl _
      rw [hs]
      refine (MulAction.one_smul _).trans ?_
      simp only [pow_zero, map_one, one_mul, Finsupp.embDomain_zero, Finset.map_empty]
      rfl)
    (fun δ => ν δ * degA)
    (fun δ => by
      rw [laur.2.2.2.2.polynomialMap_eq (ν δ * degA)
        ⟨LaurentPolynomial.T (ν δ), hmem (ν δ)⟩]
      exact SetLike.coe_mem _)
    q mb (laur.2.2.2.2.coefficient m k) (k * degA + degC q)
    (fun δ _ hne => by
      rw [hcf] at hne
      split_ifs at hne with h
      · rw [h.2]
      · exact absurd rfl hne)
  have hsummand : (fun δ : MZ => if π δ = q ∧ mb = (0, ∅) then
        coeff (e0 δ) x * laur.2.2.2.2.coefficient m k
          (laur.2.2.2.2.polynomialMap (LaurentPolynomial.T (ν δ))) else 0) =
      fun δ : MZ => if π δ = q ∧ mb = (0, ∅) ∧ m = 0 ∧ k = ν δ then f.1.coeff δ else 0 := by
    funext δ
    have h1 : coeff (e0 δ) x = f.1.coeff δ := by
      rw [hcoeff]
      exact ite_eq_left ⟨rfl, rfl⟩
    rw [h1, hcf]
    by_cases hp : π δ = q ∧ mb = (0, ∅)
    · by_cases hm : m = 0 ∧ k = ν δ
      · rw [ite_eq_left hp, ite_eq_left hm, mul_one,
          ite_eq_left (show π δ = q ∧ mb = (0, ∅) ∧ m = 0 ∧ k = ν δ from ⟨hp.1, hp.2, hm⟩)]
      · rw [ite_eq_left hp, ite_eq_right hm, mul_zero,
          ite_eq_right (fun h : π δ = q ∧ mb = (0, ∅) ∧ m = 0 ∧ k = ν δ => hm h.2.2)]
    · rw [ite_eq_right hp,
        ite_eq_right (fun h : π δ = q ∧ mb = (0, ∅) ∧ m = 0 ∧ k = ν δ => hp ⟨h.1, h.2.1⟩)]
  rw [hsummand] at hread
  exact hread

end

end HodgeAtoms
