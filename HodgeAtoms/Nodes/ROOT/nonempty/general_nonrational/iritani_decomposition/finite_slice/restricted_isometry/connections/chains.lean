module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.sigma_chain_rule
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.restricted_pairing_sign_commute
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.all_orders_pairing.identity_limit_uniqueness.weighted_curve_derivation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.all_orders_pairing.identity_limit_uniqueness.bulk_weight_derivative

public section

open CategoryTheory
namespace HodgeAtoms
open HodgeAtoms.BlowupCoefficientRings

local notation "Pos" => {n : ℕ // 0 < n}

/-- The two chain rules on the finite slice use the same finite support of the master
coordinates. The logarithmic action on the Laurent scalars is unchanged by substitution. -/
theorem finiteSlice_chain_rules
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
      (∀ x, σ (P.parity x) = T.parity (σ x)) →
      (∀ α x, T.bulkDerivative (τ α) (σ x) =
        ∑ j ∈ masterBulkSupport enum coords, T.bulkDerivative (τ α) (σ (b j)) *
          σ (P.bulkDerivative j x)) ∧
      (∀ χ w x, T.curveDerivation χ w (σ x) = σ (P.curveDerivation χ w x) +
        ∑ j ∈ masterBulkSupport enum coords, T.curveDerivation χ w (σ (b j)) *
          σ (P.bulkDerivative j x)) := by
  classical
  letI : CommRing laur.1 := laur.2.1
  letI : Algebra ℂ laur.1 := laur.2.2.1
  letI : TopologicalSpace (degreewiseBulkCoordinateCompletion Ddata.quotData) :=
    degreewiseCompletionTopology Ddata.quotData
  letI : TopologicalSpace (degreewiseBulkCoordinateCompletion Edata.quotData) :=
    degreewiseCompletionTopology Edata.quotData
  intro P T b J K _ enum coords τ v σ hsc hQ hσcont hb hp
  have hσ_cont : Continuous σ := by
    refine continuous_algHom_of_truncation_control Ddata.quotData Edata.quotData σ ?_
    intro n
    obtain ⟨m, hm⟩ := hσcont n
    refine ⟨m, fun x hx => ?_⟩
    exact fun w => coneBulkTruncationZero_component Edata n (σ x)
        (hm x (coneBulkTruncationZero_of_components Ddata m x hx)) w
  let S := masterBulkSupport enum coords
  have hzero : ∀ a ∉ S, σ (b a) = 0 :=
    fun a ha => sigma_masterBulkSupport_eq_zero enum coords b σ.toRingHom v hb ha
  let sE := laurentConeBulkScalar du laur M degE wtE t Edata
  let G := laurentConeBulkGenerators du laur M degE wtE t Edata
  constructor
  · intro α
    exact sigma_bulk_chain_rule du hdu laur hlaur M degD wtD hwtD d Ddata hD K α τ t
      G.1 G.2.1 G.2.2.1 G.2.2.2 T S σ sE hσ_cont hsc hQ hzero hp
      (bulkDerivative_canonicalScalar_eq_zero du hdu laur M degE wtE t Edata T (τ α))
  · refine sigma_curve_chain_rule du hdu laur hlaur M degD wtD hwtD d Ddata hD Unit () (⟨fun _ => ⟨1, by decide⟩, fun _ _ _ => Subsingleton.elim _ _⟩) t
      G.1 G.2.1 G.2.2.1 G.2.2.2 T S σ sE hσ_cont hsc hQ hzero hp ?_
    intro χ w f
    obtain ⟨φ, hmul, -, -, hz, ha⟩ := exists_weightedLaurentDerivation du laur w
    have HD := coneBulkDerivation_laurentScalar_eq du hdu laur M degD wtD d Ddata w
      (P.curveDerivation χ w) φ (P.curveDerivation_mul χ w) (P.curveDerivation_z χ w)
      (P.curveDerivation_a χ w) hmul hz ha f
    have HE := coneBulkDerivation_laurentScalar_eq du hdu laur M degE wtE t Edata w
      (T.curveDerivation χ w) φ (T.curveDerivation_mul χ w) (T.curveDerivation_z χ w)
      (T.curveDerivation_a χ w) hmul hz ha f
    dsimp only [sE]
    rw [laurentConeBulkScalar_apply, laurentConeBulkScalar_apply, HD, HE]
    simpa only [laurentConeBulkScalar_apply] using hsc (φ f)

end HodgeAtoms
