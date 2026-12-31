module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.sigma_chain_rule
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.restricted_pairing_sign_commute
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.sigma_signs

public section

open CategoryTheory
namespace HodgeAtoms
open HodgeAtoms.BlowupCoefficientRings

local notation "Pos" => {n : ℕ // 0 < n}
local notation "BulkIdx[" d "]" => (({a : Pos // Even (d a)} →₀ ℕ) × Finset {a : Pos // Odd (d a)})

/-- A filtered map preserving Laurent scalars and curve generators commutes with canonical
reflection and parity if the bulk images are z-free and have their prescribed parity. -/
theorem finiteSlice_canonical_signs
    {du : ℤ} (hdu : du < 0) (laur : LaurentGradedCompletionData ℂ 2 du)
    (hlaur : laur = laurentGradedCompletion ℂ 2 (by decide) du hdu)
    {M : Type} [AddCommMonoid M] {degD degE : M →+ ℤ} {wtD wtE : M →+ ℝ}
    (hwtD : ∀ c, 0 ≤ wtD c) (hwtE : ∀ c, 0 ≤ wtE c)
    {d t : Pos → ℕ}
    (Ddata : @ConeBulkCompletionData ℂ _ laur.1 laur.2.1 laur.2.2.1 laur.2.2.2.1
      M _ degD wtD d)
    (hD : Ddata = @coneBulkGradedCompletion ℂ _ laur.1 laur.2.1 laur.2.2.1
      laur.2.2.2.1 laur.2.2.2.2.2.1 laur.2.2.2.2.2.2.1 laur.2.2.2.2.2.2.2.2.1
      M _ degD wtD hwtD d)
    (Edata : @ConeBulkCompletionData ℂ _ laur.1 laur.2.1 laur.2.2.1 laur.2.2.2.1
      M _ degE wtE t)
    (hE : Edata = @coneBulkGradedCompletion ℂ _ laur.1 laur.2.1 laur.2.2.1
      laur.2.2.2.1 laur.2.2.2.2.2.1 laur.2.2.2.2.2.2.1 laur.2.2.2.2.2.2.2.2.1
      M _ degE wtE hwtE t) :
    letI : CommRing laur.1 := laur.2.1
    letI : Algebra ℂ laur.1 := laur.2.2.1
    letI : TopologicalSpace (degreewiseBulkCoordinateCompletion Ddata.quotData) :=
      degreewiseCompletionTopology Ddata.quotData
    letI : TopologicalSpace (degreewiseBulkCoordinateCompletion Edata.quotData) :=
      degreewiseCompletionTopology Edata.quotData
    let P := canonicalLaurentConeBulkOperators du hdu laur hlaur M degD wtD hwtD d Ddata hD
    let T := canonicalLaurentConeBulkOperators du hdu laur hlaur M degE wtE hwtE t Edata hE
    ∀ (σ : coneBulkCompletedAlgebra Ddata →ₐ[ℂ] coneBulkCompletedAlgebra Edata),
      (∀ x, σ (laurentConeBulkScalar du laur M degD wtD d Ddata x) =
        laurentConeBulkScalar du laur M degE wtE t Edata x) →
      (∀ k, σ ((laurentConeBulkGenerators du laur M degD wtD d Ddata).2.2.1 k) =
        (laurentConeBulkGenerators du laur M degE wtE t Edata).2.2.1 k) →
      (∀ n, ∃ m, ∀ x, ConeBulkTruncationZero Ddata m x →
        ConeBulkTruncationZero Edata n (σ x)) →
      (∀ (a : Pos) (c : M) (mb : BulkIdx[t]) (p : ℕ) (n : ℤ),
        laur.presentation.coefficient p n
          (coneBulkCoefficient Edata c mb
            (σ ((laurentConeBulkGenerators du laur M degD wtD d Ddata).2.2.2 a))) ≠ 0 →
          p = 0 ∧ (mb.2.card : ZMod 2) = (d a : ZMod 2)) →
      ∀ x, σ (P.reflect x) = T.reflect (σ x) ∧ σ (P.parity x) = T.parity (σ x) := by
  classical
  intro P T σ hs hQ hcont hb
  letI : CommRing laur.1 := laur.2.1
  letI : Algebra ℂ laur.1 := laur.2.2.1
  obtain ⟨reflect, hg, hc, -, -⟩ := laurentScalarReflection_exists du laur
  obtain ⟨ZD, -, hZD, -, -, -⟩ := znegLM_exists laur Ddata reflect hg hc
  obtain ⟨ZE, -, hZE, -, -, -⟩ := znegLM_exists laur Edata reflect hg hc
  obtain ⟨PD, -, hPD, -, -, -⟩ := parityLM_exists laur Ddata
  obtain ⟨PE, -, hPE, -, -, -⟩ := parityLM_exists laur Edata
  have hd := coneBulkSigns_eq_canonical hdu laur hlaur degD wtD hwtD Ddata hD
  extract_lets -descend at hd
  have he := coneBulkSigns_eq_canonical hdu laur hlaur degE wtE hwtE Edata hE
  extract_lets -descend at he
  obtain ⟨hzd, hpd, -⟩ := hd ZD PD hZD hPD
  obtain ⟨hze, hpe, -⟩ := he ZE PE hZE hPE
  have result := coneBulkMap_signs_canonical hdu laur hlaur hwtD hwtE Ddata hD Edata hE
    σ hs hQ hcont hb ZD PD ZE PE hZD hPD hZE hPE
  rw [hzd, hpd, hze, hpe] at result
  exact result

end HodgeAtoms
