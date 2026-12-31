module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.sigma_chain_rule
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.bulk_divisor_coefficients.sigma_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.bulk_divisor_coefficients.pullback_base_parity

public section

open CategoryTheory
namespace HodgeAtoms
open HodgeAtoms.BlowupCoefficientRings
local notation "Pos" => {n : ℕ // 0 < n}

/-- Truncation control and commutation with canonical parity give filtered and graded
transport between the actual coefficient algebras of two presentations. -/
theorem finiteSlice_filtered_change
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
    ∀ (A B : AlgCat.{0} ℂ) (hA : A = coneBulkCompletedAlgebra Ddata)
      (hB : B = coneBulkCompletedAlgebra Edata)
      (gr : ℤ × ZMod 2 → Submodule ℂ A) (gr' : ℤ × ZMod 2 → Submodule ℂ B)
      (U : ZMod 2 → Submodule ℂ A) (V : ZMod 2 → Submodule ℂ B) [GradedAlgebra V]
      (F : ℕ → Ideal A) (G : ℕ → Ideal B),
      IsActualConeBulkStructure Ddata (eqToIso hA).toAlgEquiv gr U F →
      IsActualConeBulkStructure Edata (eqToIso hB).toAlgEquiv gr' V G →
      ∀ σ : coneBulkCompletedAlgebra Ddata →ₐ[ℂ] coneBulkCompletedAlgebra Edata,
      (∀ n, ∃ m, ∀ x, ConeBulkTruncationZero Ddata m x → ConeBulkTruncationZero Edata n (σ x)) →
      (∀ x, σ (P.parity x) = T.parity (σ x)) →
      let φ := (eqToIso hB).toAlgEquiv.symm.toAlgHom.comp
        (σ.comp (eqToIso hA).toAlgEquiv.toAlgHom)
      (∀ n, ∃ m, ∀ x ∈ F m, φ x ∈ G n) ∧
      (∀ p x, x ∈ U p → φ x ∈ V p) := by
  let _ : CommRing laur.1 := laur.2.1
  let _ : Algebra ℂ laur.1 := laur.2.2.1
  let _ : TopologicalSpace (degreewiseBulkCoordinateCompletion Ddata.quotData) :=
    degreewiseCompletionTopology Ddata.quotData
  let _ : TopologicalSpace (degreewiseBulkCoordinateCompletion Edata.quotData) :=
    degreewiseCompletionTopology Edata.quotData
  intro P T A B hA hB
  subst A B
  intro gr gr' U V _ F G hDg hEg σ hcont hp φ
  let g := laurentConeBulkGenerators du laur M degD wtD d Ddata
  let g' := laurentConeBulkGenerators du laur M degE wtE t Edata
  have pD := LaurentConeBulkOperators.parity_eq_sign_of_mem du hdu laur degD wtD Ddata
    (coneBulkCompletedAlgebra Ddata) (degreewiseCompletionTopology Ddata.quotData)
    g.1 g.2.1 g.2.2.1 g.2.2.2 ⟨rfl, HEq.rfl, HEq.rfl, HEq.rfl, HEq.rfl, HEq.rfl⟩ P
    rfl gr U F hDg
  have pE := LaurentConeBulkOperators.parity_eq_sign_of_mem du hdu laur degE wtE Edata
    (coneBulkCompletedAlgebra Edata) (degreewiseCompletionTopology Edata.quotData)
    g'.1 g'.2.1 g'.2.2.1 g'.2.2.2 ⟨rfl, HEq.rfl, HEq.rfl, HEq.rfl, HEq.rfl, HEq.rfl⟩ T
    rfl gr' V G hEg
  exact filtered_parity_of_truncations Ddata Edata _ _ hDg hEg σ hcont
    P.parity.toLinearMap T.parity.toLinearMap pD pE φ (fun _ => rfl) (fun x => (hp x).symm)

end HodgeAtoms
