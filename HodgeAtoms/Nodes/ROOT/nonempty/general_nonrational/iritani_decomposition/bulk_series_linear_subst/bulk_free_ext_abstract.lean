module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_operators
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.coneBulkCompletedAlgebra
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient_public.coneBulkCoefficient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.bulk_free_substitution_helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.bulk_free_substitution_helpers_kernel
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.bulk_free_substitution_helpers_scalar
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.bulk_free_substitution_helpers_compare
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_topology.degreewiseCompletionLevelLift_continuous
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_tensor_coefficient.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.child1.finite_cone_bulk_coefficient_canonical
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.euler_intertwining.child1.cone_bulk_z_coefficient_ext
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_generators.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_scalar.api
import TauCeti.LinearAlgebra.ExteriorAlgebra.Contraction

public section

namespace HodgeAtoms

open CategoryTheory BlowupCoefficientRings
open scoped TensorProduct

/-- The scalar Laurent coefficient functional `lc c k ζ` extracted at `(c, (0, ∅))` from a
completed cone-and-bulk algebra over `blowupLaurent ℂ r` is `ℂ`-linear. -/
theorem blowupLc_isLinearMap
    {T : Type} [Ring T] [Algebra ℂ T] (r : ℕ)
    {C : Type} [AddCommMonoid C] {degC : C →+ ℤ} {wt : C →+ ℝ}
    {d : {k : ℕ // 0 < k} → ℕ}
    (data : ConeBulkCompletionData ℂ (blowupLaurent ℂ (r : ℤ)).1
      (blowupLaurent ℂ (r : ℤ)).2.2.2.1 C degC wt d)
    (e : T ≃ₐ[ℂ] coneBulkCompletedAlgebra data) (c : C) (k ζ : ℤ) :
    IsLinearMap ℂ (fun y : T =>
      if 0 ≤ ζ then (blowupLaurent ℂ (r : ℤ)).2.2.2.2.1.2.2 ζ.toNat k
        (coneBulkCoefficient data c (0, ∅) (e y)) else 0) := by
  refine ⟨fun x y => ?_, fun s x => ?_⟩
  · split_ifs <;> simp [map_add]
  · split_ifs <;> simp [map_smul]

/-- Any element killed by all bulk derivatives of `ops` has vanishing `coneBulkCoefficient` at
every nonconstant bulk monomial `mb ≠ (0, ∅)` in any actual cone-and-bulk presentation of `T`
with the same coordinates `(z, a, Q, b)`. -/
theorem coneBulkCoefficient_eq_zero_of_forall_bulkDerivative_eq_zero
    {T : Type} [Ring T] [Algebra ℂ T] [TopologicalSpace T]
    {C : Type} [AddCommMonoid C] {d : {k : ℕ // 0 < k} → ℕ}
    {z a : T} {Q : C → T} {b : {k : ℕ // 0 < k} → T}
    (ops : LaurentConeBulkOperators T C d z a Q b)
    (degA : ℤ) (hdegA : degA < 0)
    (laur : LaurentGradedCompletionData ℂ 2 degA)
    (degC : C →+ ℤ) (wt : C →+ ℝ)
    (data : @ConeBulkCompletionData ℂ inferInstance laur.1 laur.2.1
      laur.2.2.1 laur.2.2.2.1 C inferInstance degC wt d)
    (hcoords : LaurentConeBulkCoordinatesOn degA laur C degC wt d data
      (AlgCat.of ℂ T) inferInstance z a Q b)
    (hA : AlgCat.of ℂ T = @coneBulkCompletedAlgebra ℂ inferInstance laur.1 laur.2.1
      laur.2.2.1 laur.2.2.2.1 C inferInstance degC wt d data)
    (x : T) (hx : ∀ k, ops.bulkDerivative k x = 0)
    (c : C) (mb : ({a : {n : ℕ // 0 < n} // Even (d a)} →₀ ℕ) ×
      Finset {a : {n : ℕ // 0 < n} // Odd (d a)}) (hmb : mb ≠ (0, ∅)) :
    letI : CommRing laur.1 := laur.2.1
    letI : Algebra ℂ laur.1 := laur.2.2.1
    coneBulkCoefficient data c mb ((eqToIso hA).toAlgEquiv x) = 0 := by
  let _ : CommRing laur.1 := laur.2.1
  let _ : Algebra ℂ laur.1 := laur.2.2.1
  obtain ⟨degA', hdegA', laur', -, degC', wt', -, data', -, s', -, -,
    hcoords', hscalar', -, -, -, hbulk', -⟩ := ops.actual
  let _ : CommRing laur'.1 := laur'.2.1
  let _ : Algebra ℂ laur'.1 := laur'.2.2.1
  obtain ⟨S₁, ψ₁, hS₁, hz₁, ha₁, hψ₁, -⟩ :=
    exists_transported_laurentScalar degA laur degC wt data hcoords
  obtain ⟨S₂, ψ₂, hS₂, hz₂, ha₂, hψ₂, hinj₂⟩ :=
    exists_transported_laurentScalar degA' laur' degC' wt' data' hcoords'
  have hdeg : degA = degA' := by
    let n := degA'.natAbs
    have hnpos : 0 < n := Int.natAbs_pos.mpr (ne_of_lt hdegA')
    obtain ⟨τ₁, hτ₁⟩ := exists_inv_one_sub_of_laurentScalar hdegA'
      laur.presentation laur'.presentation data S₁ S₂ ψ₁
      (laurentScalar_polynomialMap_eq _ _ S₁ S₂ (hz₁.trans hz₂.symm) (ha₁.trans ha₂.symm)) hψ₁
    have h1 := degA_eq_of_mul_one_sub_zpow_asq_eq_one hdegA laur.presentation n hnpos τ₁ hτ₁
    have h2 : degA' = -(n : ℤ) := by dsimp only [n]; omega
    omega
  have htransfer : ∃ τ : laur.1 → laur'.1, ∀ f : laur.1, S₁ f = s' (τ f) := by
    subst hdeg
    obtain ⟨τ, hτ⟩ := exists_transfer_of_laurentScalar hdegA
      laur.presentation laur'.presentation data' S₁ S₂ ψ₂
      (laurentScalar_polynomialMap_eq _ _ S₁ S₂ (hz₁.trans hz₂.symm) (ha₁.trans ha₂.symm))
      hψ₂ hinj₂
    exact ⟨τ, fun f => (hτ f).trans (hS₂ s' hscalar' (τ f)).symm⟩
  obtain ⟨τ, hτ⟩ := htransfer
  have hbulkS₁ : ∀ k f, ops.bulkDerivative k (S₁ f) = 0 := fun k f => by
    rw [hτ f]
    exact hbulk' k (τ f)
  have hS₁_heq : HEq (S₁ : laur.1 → T) (laurentConeBulkScalar degA laur C degC wt d data) := by
    have haux : ∀ (Y : AlgCat.{0} ℂ) (h : (degreewiseBulkCoordinateCompletion data.quotData : AlgCat.{0} ℂ) = Y)
        (S : laur.1 →ₐ[ℂ] Y),
        (∀ s : laur.1 → Y, HEq s (laurentConeBulkScalar degA laur C degC wt d data) → ∀ f, s f = S f) →
        HEq (S : laur.1 → Y) (laurentConeBulkScalar degA laur C degC wt d data) := by
      intro Y h S hS
      subst h
      have heq : (S : laur.1 → degreewiseBulkCoordinateCompletion data.quotData) =
          laurentConeBulkScalar degA laur C degC wt d data :=
        funext fun f => (hS _ HEq.rfl f).symm
      exact heq_of_eq heq
    exact haux (AlgCat.of ℂ T) hcoords.1 S₁ hS₁
  have hmem : x ∈ closure (Algebra.adjoin ℂ (Set.range (S₁ : laur.1 → T) ∪ Set.range Q) : Set T) :=
    mem_closure_adjoin_of_forall_derivative_eq_zero degA laur degC wt data S₁ hcoords hS₁_heq
      ops.parity ops.bulkDerivative ops.bulkDerivative_continuous ops.bulkDerivative_mul hbulkS₁
      ops.bulkDerivative_Q ops.bulkDerivative_b ops.parity_b x hx
  -- Transport membership in the closure across `hA` to `coneBulkCompletedAlgebra data`
  have hvanish : ∀ (Y : AlgCat.{0} ℂ) (τY : TopologicalSpace Y)
      (hY : Y = coneBulkCompletedAlgebra data)
      (hτY : HEq τY (degreewiseCompletionTopology data.quotData))
      (sY : laur.1 → Y) (QY : C → Y)
      (hsY : HEq sY (laurentConeBulkScalar degA laur C degC wt d data))
      (hQY : HEq QY (laurentConeBulkGenerators degA laur C degC wt d data).2.2.1)
      (y : Y),
      y ∈ @closure Y τY (Algebra.adjoin ℂ (Set.range sY ∪ Set.range QY) : Set Y) →
      coneBulkCoefficient data c mb ((eqToIso hY).toAlgEquiv y) = 0 := by
    intro Y τY hY hτY sY QY hsY hQY y hy
    subst hY
    cases eq_of_heq hτY
    have hsEq : sY = laurentConeBulkScalar degA laur C degC wt d data := eq_of_heq hsY
    have hQEq : QY = (laurentConeBulkGenerators degA laur C degC wt d data).2.2.1 := eq_of_heq hQY
    subst hsEq
    subst hQEq
    change coneBulkCoefficient data c mb y = 0
    let _ : TopologicalSpace (degreewiseBulkCoordinateCompletion data.quotData) :=
      degreewiseCompletionTopology data.quotData
    let _ : TopologicalSpace laur.1 := ⊥
    have _ : DiscreteTopology laur.1 := ⟨rfl⟩
    let κ : degreewiseBulkCoordinateCompletion data.quotData →ₗ[ℂ] laur.1 :=
      coneBulkCoefficient data c mb
    have hκc : @Continuous (degreewiseBulkCoordinateCompletion data.quotData) laur.1
        (degreewiseCompletionTopology data.quotData) ⊥ κ := by
      have h := degreewiseCompletionLevelLift_continuous data.quotData _ _
        (coneTensorCoefficient_eq_zero_of_mem data c mb)
      exact (funext fun u => coneBulkCoefficient_eq_levelLift data c mb u) ▸ h
    have hclosed : IsClosed (κ ⁻¹' {0}) :=
      (isClosed_discrete ({0} : Set laur.1)).preimage hκc
    have hsub : (Algebra.adjoin ℂ (Set.range (laurentConeBulkScalar degA laur C degC wt d data) ∪
        Set.range (laurentConeBulkGenerators degA laur C degC wt d data).2.2.1) :
          Set (degreewiseBulkCoordinateCompletion data.quotData)) ⊆ κ ⁻¹' {0} := by
      let ι := degreewiseCompletionCanonicalMap data.quotData
      have hsub_range : ∀ z ∈ Algebra.adjoin ℂ
          (Set.range (laurentConeBulkScalar degA laur C degC wt d data) ∪
            Set.range (laurentConeBulkGenerators degA laur C degC wt d data).2.2.1),
          ∃ u : laur.1 ⊗[ℂ] AddMonoidAlgebra ℂ C,
            z = ι (u ⊗ₜ[ℂ] (1 : MvPolynomial {a : {n : ℕ // 0 < n} // Even (d a)} ℂ ⊗[ℂ]
              ExteriorAlgebra ℂ ({a : {n : ℕ // 0 < n} // Odd (d a)} →₀ ℂ))) := by
        intro z hz
        induction hz using Algebra.adjoin_induction with
        | mem z hz =>
          rcases hz with ⟨f, rfl⟩ | ⟨q, rfl⟩
          · exact ⟨f ⊗ₜ[ℂ] 1, laurentConeBulkScalar_apply degA laur C degC wt d data f⟩
          · exact ⟨1 ⊗ₜ[ℂ] AddMonoidAlgebra.single q 1,
              laurentConeBulkGenerators_curve degA laur C degC wt d data q⟩
        | algebraMap r =>
          exact ⟨algebraMap ℂ (laur.1 ⊗[ℂ] AddMonoidAlgebra ℂ C) r, (ι.commutes r).symm⟩
        | add z₁ z₂ _ _ h₁ h₂ =>
          obtain ⟨u₁, rfl⟩ := h₁
          obtain ⟨u₂, rfl⟩ := h₂
          exact ⟨u₁ + u₂, by rw [TensorProduct.add_tmul, map_add]⟩
        | mul z₁ z₂ _ _ h₁ h₂ =>
          obtain ⟨u₁, rfl⟩ := h₁
          obtain ⟨u₂, rfl⟩ := h₂
          refine ⟨u₁ * u₂, ?_⟩
          rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one]
      intro z hz
      obtain ⟨u, rfl⟩ := hsub_range z hz
      clear hz
      change coneBulkCoefficient data c mb (ι (u ⊗ₜ[ℂ] 1)) = 0
      rw [finiteConeBulkCoefficientCanonical]
      induction u using TensorProduct.inductionOn with
      | add u₁ u₂ h₁ h₂ =>
        rw [TensorProduct.add_tmul, map_add, h₁, h₂, add_zero]
      | tmul f m =>
        rw [coneTensorCoefficient_tmul]
        let B := (MvPolynomial.basisMonomials {a : {n : ℕ // 0 < n} // Even (d a)} ℂ).tensorProduct
          (Finsupp.basisSingleOne (R := ℂ) (ι := {a : {n : ℕ // 0 < n} // Odd (d a)})).ExteriorAlgebra
        have h1B : (1 : MvPolynomial {a : {n : ℕ // 0 < n} // Even (d a)} ℂ ⊗[ℂ]
            ExteriorAlgebra ℂ ({a : {n : ℕ // 0 < n} // Odd (d a)} →₀ ℂ)) = B (0, ∅) := by
          simp [B, Module.Basis.tensorProduct_apply, MvPolynomial.coe_basisMonomials,
            Module.Basis.exteriorAlgebra_eq_prod_map_sort, Algebra.TensorProduct.one_def]
        have hrepr : B.repr (1 : MvPolynomial {a : {n : ℕ // 0 < n} // Even (d a)} ℂ ⊗[ℂ]
            ExteriorAlgebra ℂ ({a : {n : ℕ // 0 < n} // Odd (d a)} →₀ ℂ)) mb = 0 := by
          rw [h1B, Module.Basis.repr_self, Finsupp.single_eq_of_ne hmb]
        change (B.repr 1 mb) • (m.coeff c • f) = 0
        rw [hrepr, zero_smul]
    exact closure_minimal hsub hclosed hy
  exact hvanish (AlgCat.of ℂ T) inferInstance hA hcoords.2.1 S₁ Q hS₁_heq hcoords.2.2.2.2.1 x hmem

/-- Abstract bulk-free extensionality: on any algebra `A : AlgCat.{0} ℂ` with
`LaurentConeBulkOperators` and a presentation over `blowupLaurent ℂ r`, two elements killed by all
bulk derivatives with identical scalar Laurent coefficients at `(c, (0, ∅))` are equal. -/
theorem bulkFree_eq_of_laurentConeBulkCoordinatesOn
    (r : ℕ)
    (C : Type) [AddCommMonoid C] (degC : C →+ ℤ) (wt : C →+ ℝ)
    (d : {k : ℕ // 0 < k} → ℕ)
    (data : ConeBulkCompletionData ℂ (blowupLaurent ℂ (r : ℤ)).1
      (blowupLaurent ℂ (r : ℤ)).2.2.2.1 C degC wt d)
    {A : AlgCat.{0} ℂ} (hA : A = coneBulkCompletedAlgebra data)
    {τ : TopologicalSpace A} {z a : A} {Q : C → A} {b : {k : ℕ // 0 < k} → A}
    (hcoords : LaurentConeBulkCoordinatesOn (if Even (r : ℤ) then -2 else -1)
      (blowupLaurent ℂ (r : ℤ)) C degC wt d data A τ z a Q b)
    (ops : @LaurentConeBulkOperators A _ _ τ C _ d z a Q b)
    (x y : A) (hx : ∀ k, ops.bulkDerivative k x = 0) (hy : ∀ k, ops.bulkDerivative k y = 0)
    (hlc : ∀ c (k ζ : ℤ),
      (if 0 ≤ ζ then (blowupLaurent ℂ (r : ℤ)).2.2.2.2.1.2.2 ζ.toNat k
        (coneBulkCoefficient data c (0, ∅) ((eqToIso hA).toAlgEquiv x)) else 0) =
      (if 0 ≤ ζ then (blowupLaurent ℂ (r : ℤ)).2.2.2.2.1.2.2 ζ.toNat k
        (coneBulkCoefficient data c (0, ∅) ((eqToIso hA).toAlgEquiv y)) else 0)) :
    x = y := by
  let _ : TopologicalSpace A := τ
  have hdegA : (if Even (r : ℤ) then (-2 : ℤ) else -1) < 0 := by split_ifs <;> decide
  have heq : (eqToIso hA).toAlgEquiv x = (eqToIso hA).toAlgEquiv y := by
    refine coneBulkZCoefficient_ext ℂ (r : ℤ) data _ _ fun q mb j t => ?_
    dsimp only
    by_cases hmb : mb = (0, ∅)
    · subst hmb
      have h := hlc q t (j : ℤ)
      simpa only [Nat.cast_nonneg, ↓reduceIte, Int.toNat_natCast] using h
    · have hx0 : coneBulkCoefficient data q mb ((eqToIso hA).toAlgEquiv x) = 0 :=
        coneBulkCoefficient_eq_zero_of_forall_bulkDerivative_eq_zero ops _ hdegA
          (blowupLaurent ℂ (r : ℤ)) degC wt data hcoords hA x hx q mb hmb
      have hy0 : coneBulkCoefficient data q mb ((eqToIso hA).toAlgEquiv y) = 0 :=
        coneBulkCoefficient_eq_zero_of_forall_bulkDerivative_eq_zero ops _ hdegA
          (blowupLaurent ℂ (r : ℤ)) degC wt data hcoords hA y hy q mb hmb
      rw [hx0, hy0]
  exact (eqToIso hA).toAlgEquiv.injective heq

end HodgeAtoms
