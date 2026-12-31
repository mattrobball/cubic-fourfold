module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.finite_cone_bulk_completion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.IsActualConeBulkStructure
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.laurent_graded_completion.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_tensor_coefficient.api
import HodgeAtoms.Nodes.«def».qrr_admissible_completion.degreewise_level_alg_hom
import HodgeAtoms.Nodes.«def».qrr_admissible_completion.degreewise_level_alg_hom_public.degreewiseCompletionOf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_component.api

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.child1.finite_bulk_series_helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.child1.finite_bulk_series

public noncomputable section

namespace HodgeAtoms

open BlowupCoefficientRings
open scoped Classical TensorProduct DirectSum

set_option autoImplicit false
set_option cleanup.letToHave false

local notation "Pos" => {n : ℕ // 0 < n}

/-- A homogeneous array of Laurent coefficients `f` determines a single scalar `coeff β n : S`
for each `(β, n)` with `coeff β n` homogeneous of the matching degree and parity, `coeff 0 0 = 0`,
and `(z, k)`-coefficient equal to `f β n k` when `z = 0` and `0` otherwise. -/
private theorem laurentCoeff_spec
    {du : ℤ} {S : Type} [CommRing S] [Algebra ℂ S] {GS : ℤ → Submodule ℂ S}
    (pres : LaurentCompletionPresentation ℂ 2 du S GS)
    {M : Type} [AddCommMonoid M] {degM : M →+ ℤ} (hdu : du ≠ 0)
    {K : Type} [Fintype K] {δ : K → ℕ}
    (q : ℕ) (f : M → (K →₀ ℕ) → ℤ → ℂ)
    (hzero : ∀ k, f 0 0 k = 0)
    (hdeg : ∀ β (n : K →₀ ℕ) k, (∀ j, Odd (δ j) → n j ≤ 1) → f β n k ≠ 0 →
      degM β + du * k + n.sum (fun j m => (m : ℤ) * (2 - (δ j : ℤ))) = 2 - (q : ℤ) ∧
      n.sum (fun j m => (m : ZMod 2) * (δ j : ZMod 2)) = (q : ZMod 2)) :
    ∃ coeff : M → (K →₀ ℕ) → S,
      (∀ β (n : K →₀ ℕ), (∀ j, Odd (δ j) → n j ≤ 1) → coeff β n ≠ 0 →
        coeff β n ∈ GS
          (2 - (q : ℤ) - degM β - n.sum (fun j m => (m : ℤ) * (2 - (δ j : ℤ)))) ∧
        n.sum (fun j m => (m : ZMod 2) * (δ j : ZMod 2)) = (q : ZMod 2)) ∧
      coeff 0 0 = 0 ∧
      ∀ β (n : K →₀ ℕ) (z : ℕ) (k : ℤ), (∀ j, Odd (δ j) → n j ≤ 1) →
        pres.coefficient z k (coeff β n) = if z = 0 then f β n k else 0 := by
  let coeff : M → (K →₀ ℕ) → S := fun β n =>
    if h : ∃ k : ℤ, f β n k ≠ 0 then
      pres.polynomialMap (AddMonoidAlgebra.single h.choose (Polynomial.C (f β n h.choose)))
    else 0
  refine ⟨coeff, ?_, ?_, ?_⟩
  · intro β n hn hc
    by_cases hex : ∃ k : ℤ, f β n k ≠ 0
    · rw [show coeff β n = _ from dite_eq_left hex]
      obtain ⟨hd, hp⟩ := hdeg β n hex.choose hn hex.choose_spec
      have hdeg_eq : hex.choose * du =
          2 - (q : ℤ) - degM β - n.sum (fun j m => (m : ℤ) * (2 - (δ j : ℤ))) := by linarith
      exact ⟨hdeg_eq ▸ (laurentMono_spec pres hex.choose (f β n hex.choose)).1, hp⟩
    · exact absurd (dite_eq_right hex) hc
  · exact dite_eq_right fun ⟨k, hk⟩ => hk (hzero k)
  · intro β n z k hn
    by_cases hex : ∃ k' : ℤ, f β n k' ≠ 0
    · rw [show coeff β n = _ from dite_eq_left hex]
      refine ((laurentMono_spec pres hex.choose (f β n hex.choose)).2 z k).trans ?_
      by_cases hz : z = 0
      · subst hz
        simp only [↓reduceIte, true_and]
        by_cases hk : k = hex.choose
        · subst hk; simp only [↓reduceIte]
        · simp only [hk, ↓reduceIte]
          symm; by_contra hne
          have e1 := (hdeg β n k hn hne).1
          have e2 := (hdeg β n hex.choose hn hex.choose_spec).1
          exact hk (mul_left_cancel₀ hdu (by linarith))
      · simp only [hz, false_and, ↓reduceIte]
    · rw [show coeff β n = 0 from dite_eq_right hex, map_zero]
      by_cases hz : z = 0
      · simp only [hz, ↓reduceIte]
        symm; by_contra hne
        exact hex ⟨k, hne⟩
      · simp only [hz, ↓reduceIte]

/-- A homogeneous array of Laurent coefficients on a finite set of bulk
variables defines a homogeneous element of the graded completion. -/
@[blueprint "finite_bulk_homogeneous_realization"]
theorem finiteBulkHomogeneousRealization
    (du : ℤ) (laur : LaurentGradedCompletionData ℂ 2 du)
    (M : Type) [AddCommMonoid M] (degM : M →+ ℤ) (wt : M →+ ℝ)
    (hfinite : ∀ B : ℝ, {β | wt β < B}.Finite)
    (hdu : du ≠ 0) (dτ : Pos → ℕ)
    (dataτ : @ConeBulkCompletionData ℂ _ laur.carrier laur.commRing laur.algebra
      laur.grading M _ degM wt dτ) :
    letI := laur.commRing
    letI := laur.algebra
    ∀ (G : ℤ × ZMod 2 → Submodule ℂ (coneBulkCompletedAlgebra dataτ))
    (P : ZMod 2 → Submodule ℂ (coneBulkCompletedAlgebra dataτ))
    (F : ℕ → Ideal (coneBulkCompletedAlgebra dataτ))
    (hG : IsActualConeBulkStructure dataτ AlgEquiv.refl G P F)
    (K : Type) [Fintype K] (δ : K → ℕ)
    (τIndex : K ↪ Pos) (hτ : ∀ i, dτ (τIndex i) = δ i)
    (q : ℕ) (f : M → (K →₀ ℕ) → ℤ → ℂ)
    (hzero : ∀ k, f 0 0 k = 0)
    (hdeg : ∀ β (n : K →₀ ℕ) k, (∀ j, Odd (δ j) → n j ≤ 1) → f β n k ≠ 0 →
      degM β + du * k + n.sum (fun j m => (m : ℤ) * (2 - (δ j : ℤ))) = 2 - (q : ℤ) ∧
      n.sum (fun j m => (m : ZMod 2) * (δ j : ZMod 2)) = (q : ZMod 2)),
    ∃ x : {x : coneBulkCompletedAlgebra dataτ //
        x ∈ finiteConeBulkCompletion dataτ (Finset.univ.map τIndex)},
      x.val ∈ G (2 - (q : ℤ), (q : ZMod 2)) ∧
      coneBulkCoefficient dataτ 0 (0, ∅) x.val = 0 ∧
      ∀ β (n : K →₀ ℕ) (z : ℕ) (k : ℤ), (∀ j, Odd (δ j) → n j ≤ 1) →
        let n' := Finsupp.mapDomain τIndex n
        laur.presentation.coefficient z k
          (coneBulkCoefficient dataτ β
            (n'.subtypeDomain (fun j => Even (dτ j)),
              n'.support.subtype (fun j => Odd (dτ j))) x.val) =
            if z = 0 then f β n k else 0 := by
  letI := laur.commRing
  letI := laur.algebra
  intro G P F hG K _ δ τIndex hτ q f hzero hdeg
  obtain ⟨coeff, hhom, hc0, hcoeff⟩ :=
    laurentCoeff_spec laur.presentation hdu q f hzero hdeg
  obtain ⟨x, hx_fin, hx_G, hx_0, hx_coeff⟩ :=
    coneBulkSeries_exists hfinite dataτ hG τIndex hτ (2 - (q : ℤ)) (q : ZMod 2) coeff hhom
  refine ⟨⟨x, hx_fin⟩, hx_G, hx_0.trans hc0, fun β n z k hn => ?_⟩
  show laur.presentation.coefficient z k
      (coneBulkCoefficient dataτ β
        ((Finsupp.mapDomain τIndex n).subtypeDomain (fun j => Even (dτ j)),
          (Finsupp.mapDomain τIndex n).support.subtype (fun j => Odd (dτ j))) x) =
      if z = 0 then f β n k else 0
  exact (congrArg (laur.presentation.coefficient z k) (hx_coeff β n hn)).trans
    (hcoeff β n z k hn)

end HodgeAtoms
