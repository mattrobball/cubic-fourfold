module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.sigma_chain_rule
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.restricted_pairing_sign_commute
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.bulk_divisor_coefficients.sigma_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.chains
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.canonical_signs
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.filtered_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.canonical_derivatives
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.bulk_divisor_coefficients.pullback_base_parity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.divisor_directions.curve_derivation_coefficient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient.laurent_ext
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_scalar.api

public section

open CategoryTheory
namespace HodgeAtoms
open HodgeAtoms.BlowupCoefficientRings

local notation "Pos" => {n : ℕ // 0 < n}
local notation "BulkIdx[" d "]" => (({a : Pos // Even (d a)} →₀ ℕ) × Finset {a : Pos // Odd (d a)})

/-- The filtered substitution between two charts carries each canonical derivative
to its finite chain rule in the coordinates of the source chart. -/
theorem finiteSlice_canonical_chain_transfer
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
    ∀ (A B : AlgCat.{0} ℂ) (hA : A = coneBulkCompletedAlgebra Ddata)
      (hB : B = coneBulkCompletedAlgebra Edata)
      (gr : ℤ × ZMod 2 → Submodule ℂ A) (gr' : ℤ × ZMod 2 → Submodule ℂ B)
      (U : ZMod 2 → Submodule ℂ A) (V : ZMod 2 → Submodule ℂ B) [GradedAlgebra V]
      (F : ℕ → Ideal A) (G : ℕ → Ideal B),
      IsActualConeBulkStructure Ddata (eqToIso hA).toAlgEquiv gr U F →
      IsActualConeBulkStructure Edata (eqToIso hB).toAlgEquiv gr' V G →
      ∀ (τA : TopologicalSpace A) (z a : A) (Q : M → A) (bA : Pos → A)
        (_ : LaurentConeBulkCoordinatesOn du laur M degD wtD d Ddata A τA z a Q bA)
        (L : LaurentConeBulkOperators A M d z a Q bA)
        (τB : TopologicalSpace B) (u c : B) (q : M → B) (bB : Pos → B)
        (_ : LaurentConeBulkCoordinatesOn du laur M degE wtE t Edata B τB u c q bB)
        (N : LaurentConeBulkOperators B M t u c q bB),
      let ε := (eqToIso hB).toAlgEquiv
      let φ := σ.comp (eqToIso hA).toAlgEquiv.toAlgHom
      let S := masterBulkSupport enum coords
      (∃ f, φ z = laurentConeBulkScalar du laur M degE wtE t Edata f) →
      (∀ n, ∃ m, ∀ x ∈ F m, ε.symm (φ x) ∈ G n) ∧
      (∀ i x, x ∈ U i → ε.symm (φ x) ∈ V i) ∧
      (∀ i x, x ∈ V i → N.parity x = (-1 : ℤ) ^ i.val • x) ∧
      (∀ k x, ε (N.bulkDerivative (τ k) x) = T.bulkDerivative (τ k) (ε x)) ∧
      (∀ χ w x, ε (N.curveDerivation χ w x) = T.curveDerivation χ w (ε x)) ∧
      (∀ k, ∃ w : Pos → coneBulkCompletedAlgebra Edata,
        (∀ i ∈ S, φ z * w i = w i * φ z) ∧
        ∀ x, T.bulkDerivative (τ k) (φ x) = ∑ j ∈ S, w j * φ (L.bulkDerivative j x)) ∧
      (∀ χ p, ∃ w : Pos → coneBulkCompletedAlgebra Edata,
        (∀ i ∈ S, φ z * w i = w i * φ z) ∧
        ∀ x, T.curveDerivation χ p (φ x) = φ (L.curveDerivation χ p x) +
          ∑ j ∈ S, w j * φ (L.bulkDerivative j x)) := by
  classical
  let _ : CommRing laur.1 := laur.2.1
  let _ : Algebra ℂ laur.1 := laur.2.2.1
  let _ : TopologicalSpace (degreewiseBulkCoordinateCompletion Ddata.quotData) :=
    degreewiseCompletionTopology Ddata.quotData
  let _ : TopologicalSpace (degreewiseBulkCoordinateCompletion Edata.quotData) :=
    degreewiseCompletionTopology Edata.quotData
  intro P T b J K _ enum coords τ v σ hsc hQ hc hb hs A B hA hB gr gr' U V _ F G hU hV
  intro τA z a Q bA hL L τB u c q bB hN N ε φ S hz
  have hp := finiteSlice_canonical_signs hdu laur hlaur hwtD hwtE Ddata hD Edata hE
    σ hsc hQ hc hs
  have hf := finiteSlice_filtered_change hdu laur hlaur hwtD hwtE Ddata hD Edata hE
    A B hA hB gr gr' U V F G hU hV σ hc (fun x => (hp x).2)
  have hr := finiteSlice_chain_rules hdu laur hlaur hwtD hwtE Ddata hD Edata hE
    enum coords τ v σ hsc hQ hc hb (fun x => (hp x).2)
  have hl := finiteSlice_canonical_derivatives du hdu laur M degD wtD d Ddata
    P A τA z a Q bA hL L hA
  have hn := finiteSlice_canonical_derivatives du hdu laur M degE wtE t Edata
    T B τB u c q bB hN N hB
  have hpar := LaurentConeBulkOperators.parity_eq_sign_of_mem du hdu laur degE wtE
    Edata B τB u c q bB hN N hB gr' V G hV
  have hcomm : ∀ y, φ z * y = y * φ z := by
    obtain ⟨f, he⟩ := hz
    intro y
    rw [he, laurentConeBulkScalar_apply]
    clear he
    let _ : DirectSum.Decomposition laur.2.2.2.1 := laur.2.2.2.2.2.1.chooseDecomposition
    induction f using DirectSum.Decomposition.inductionOn laur.2.2.2.1 with
    | zero => simp
    | @homogeneous i s =>
      refine coneBulk_eq_of_laurentCoefficient laur Edata _ _ fun β μ l n => ?_
      rw [coneBulkCoefficient_homogeneous_scalar_mul Edata β μ i s y,
          coneBulkCoefficient_mul_scalar Edata β μ i s y, mul_comm]
    | add x x' hx hx' =>
      simp only [TensorProduct.add_tmul, map_add, add_mul, mul_add]
      exact congrArg₂ (· + ·) hx hx'
  refine ⟨hf.1, hf.2, hpar, fun k => hn.1 (τ k), hn.2.1, ?_, ?_⟩
  · intro k
    refine ⟨fun j => T.bulkDerivative (τ k) (σ (b j)), fun _ _ => hcomm _, fun x => ?_⟩
    simpa only [φ, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, hl.1] using
      hr.1 k ((eqToIso hA).toAlgEquiv x)
  · intro χ p
    refine ⟨fun j => T.curveDerivation χ p (σ (b j)), fun _ _ => hcomm _, fun x => ?_⟩
    simpa only [φ, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, hl.1, hl.2.1] using
      hr.2 χ p ((eqToIso hA).toAlgEquiv x)

end HodgeAtoms
