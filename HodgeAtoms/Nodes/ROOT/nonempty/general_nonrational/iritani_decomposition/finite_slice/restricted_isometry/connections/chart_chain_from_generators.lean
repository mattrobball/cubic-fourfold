module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.sigma_chain_rule
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.restricted_pairing_sign_commute
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.bulk_divisor_coefficients.sigma_transport
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.transfer
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.transfer_weights
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_generators.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_scalar.api

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.chart_chain
public section

open CategoryTheory
namespace HodgeAtoms
open HodgeAtoms.BlowupCoefficientRings

local notation "Pos" => {n : ℕ // 0 < n}
local notation "BulkIdx[" d "]" => (({a : Pos // Even (d a)} →₀ ℕ) × Finset {a : Pos // Odd (d a)})

/-- Apply the finite chain rules inside the presented algebra, retaining
the same set of bulk indices for the curve and bulk directions. -/
theorem finiteSlice_chart_chain_from_generators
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
    let b := (laurentConeBulkGenerators du laur M degD wtD d Ddata).2.2.2
    ∀ {J K : Type} [Fintype K] (enum : Pos ≃ J) (coords : K → J →₀ ℂ)
      (τ : K ↪ Pos) (v : K → coneBulkCompletedAlgebra Edata)
      (σ : coneBulkCompletedAlgebra Ddata →ₐ[ℂ] coneBulkCompletedAlgebra Edata),
      (∀ x, σ (laurentConeBulkScalar du laur M degD wtD d Ddata x) =
        laurentConeBulkScalar du laur M degE wtE t Edata x) →
      (∀ k, σ ((laurentConeBulkGenerators du laur M degD wtD d Ddata).2.2.1 k) =
        (laurentConeBulkGenerators du laur M degE wtE t Edata).2.2.1 k) →
      (∀ n, ∃ m, ∀ x, ConeBulkTruncationZero Ddata m x →
        ConeBulkTruncationZero Edata n (σ x)) →
      (∀ a, σ (b a) = ∑ i, coords i (enum a) • v i) →
      (∀ (a : Pos) (c : M) (mb : BulkIdx[t]) (p : ℕ) (n : ℤ),
        laur.presentation.coefficient p n
          (coneBulkCoefficient Edata c mb
            (σ ((laurentConeBulkGenerators du laur M degD wtD d Ddata).2.2.2 a))) ≠ 0 →
          p = 0 ∧ (mb.2.card : ZMod 2) = (d a : ZMod 2)) →
    let A := coneBulkCompletedAlgebra Ddata
    ∀ (B : AlgCat.{0} ℂ)
      (hB : B = coneBulkCompletedAlgebra Edata)
      (gr : ℤ × ZMod 2 → Submodule ℂ A) (gr' : ℤ × ZMod 2 → Submodule ℂ B)
      (U : ZMod 2 → Submodule ℂ A) (V : ZMod 2 → Submodule ℂ B) [GradedAlgebra V]
      (F : ℕ → Ideal A) (G : ℕ → Ideal B),
      IsActualConeBulkStructure Ddata (AlgEquiv.refl (R := ℂ) (A₁ := ↥A)) gr U F →
      IsActualConeBulkStructure Edata (eqToIso hB).toAlgEquiv gr' V G →
      ∀ (τA : TopologicalSpace A),
      let gen := laurentConeBulkGenerators du laur M degD wtD d Ddata
      ∀ (_ : LaurentConeBulkCoordinatesOn du laur M degD wtD d Ddata A τA gen.1 gen.2.1 gen.2.2.1 gen.2.2.2)
        (L : LaurentConeBulkOperators A M d gen.1 gen.2.1 gen.2.2.1 gen.2.2.2)
        (τB : TopologicalSpace B) (u c : B) (q : M → B) (bB : Pos → B)
        (_ : LaurentConeBulkCoordinatesOn du laur M degE wtE t Edata B τB u c q bB)
        (N : LaurentConeBulkOperators B M t u c q bB),
      let ε := (eqToIso hB).toAlgEquiv
      let ρ := ε.symm.toAlgHom.comp σ
      ε u = (laurentConeBulkGenerators du laur M degE wtE t Edata).1 →
      ∃ S : Finset Pos,
        (∀ k, ∃ w : Pos → B, (∀ i ∈ S, u * w i = w i * u) ∧
          ∀ x, N.bulkDerivative (τ k) (ρ x) = ∑ j ∈ S, w j * ρ (L.bulkDerivative j x)) ∧
        (∀ χ p, ∃ w : Pos → B, (∀ i ∈ S, u * w i = w i * u) ∧
          ∀ x, N.curveDerivation χ p (ρ x) = ρ (L.curveDerivation χ p x) +
            ∑ j ∈ S, w j * ρ (L.bulkDerivative j x)) ∧
        (∀ n, ∃ m, ∀ x ∈ F m, ρ x ∈ G n) ∧
        (∀ i x, x ∈ U i → ρ x ∈ V i) ∧
        (∀ i x, x ∈ V i → N.parity x = (-1 : ℤ) ^ i.val • x) ∧ ρ gen.1 = u := by
  classical
  let _ : CommRing laur.1 := laur.2.1
  let _ : Algebra ℂ laur.1 := laur.2.2.1
  let _ : TopologicalSpace (degreewiseBulkCoordinateCompletion Ddata.quotData) :=
    degreewiseCompletionTopology Ddata.quotData
  let _ : TopologicalSpace (degreewiseBulkCoordinateCompletion Edata.quotData) :=
    degreewiseCompletionTopology Edata.quotData
  intro P T b J K _ enum coords τ v σ hsc hQ hc hb hs A B hB gr gr' U V _ F G hU hV
  intro τA gen hL L τB u c q bB hN N ε ρ hu
  exact finiteSlice_chart_chain hdu laur hlaur hwtD hwtE Ddata hD Edata hE
    enum coords τ v σ hsc hQ hc hb hs A B rfl hB gr gr' U V F G hU hV
    τA gen.1 gen.2.1 gen.2.2.1 gen.2.2.2 hL L τB u c q bB hN N rfl hu

end HodgeAtoms
