module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.regular_product.connection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.regular_product.leibniz
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.parity_refl
public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped DirectSum TensorProduct Classical MonObj AlgebraicGeometry

namespace HodgeAtoms

open BlowupCoefficientRings
open Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers
open Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.bulk_coordinate_ideal_filtration

set_option quotPrecheck false

local notation "Base" => Spec (CommRingCat.of ℂ)
local notation "DeformationCenter[" X "," I "]" => masterBlowupCentre X I
local notation "Hℂ[" Y "]" => ⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint (Y).over)) n

section

attribute [local irreducible] blowupCoefficientRings actualZBulkSeriesRing
attribute [local irreducible] Scheme.IdealSheafData.blowUp
attribute [local irreducible] degreewiseBulkCoordinateCompletion admissibleSubstitution quantumPoincareBasis

set_option cleanup.letToHave false in
/-- Evaluate both cochain connection operators at the identity presentation. -/
theorem finiteSlice_regular_identity_coefficients
    (db : {a : ℕ // 0 < a} → ℕ)
    {du : ℤ} (hdu : du < 0) (laur : LaurentGradedCompletionData ℂ 2 du)
    {M : Type} [AddCommMonoid M] [Finset.HasAntidiagonal M]
    {degM : M →+ ℤ} {wt : M →+ ℝ}
    (data : @ConeBulkCompletionData ℂ _ laur.carrier laur.commRing laur.algebra
      laur.grading M _ degM wt db)
    (hwt_pos : ∀ m : M, m ≠ 0 → 0 < wt m)
    (hwt_fin : ∀ B : ℝ, {m : M | wt m < B}.Finite)
    :
    letI := laur.commRing
    letI := laur.algebra
    let R := coneBulkCompletedAlgebra data
    ∀ [top : TopologicalSpace R]
    (grading : ℤ × ZMod 2 → Submodule ℂ R) [GradedRing grading]
    [SupercommutativeAlgebra R grading]
    (𝒜 : ZMod 2 → Submodule ℂ R) [GradedAlgebra 𝒜]
    (F : ℕ → Ideal R)
    {Y : SmoothProjectiveComplexVariety}
    (E : InvertibleSheaf Y.scheme) (hE : IsAmple Y.scheme E) {L : ℕ}
    {φ : Module.Basis (Fin (L + 1)) ℚ
      (⨁ n : ℕ, Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) n)}
    {deg : Fin (L + 1) → ℕ} {hφ : ∀ j, ∃ a, φ j = DirectSum.of _ (deg j) a}
    {hunit : φ 0 = DirectSum.of _ 0
      (Singular.cohomologyUnitZero ℚ (TopCat.of (ComplexPoint Y.over)))}
    (cur : Multiplicative (effectiveNumericalCurveClasses Y.structureMap) → R)
    (u₀ : Fin (L + 1) → R)
    (star : (R ⊗[ℂ] Hℂ[Y]) →+ (R ⊗[ℂ] Hℂ[Y]) →+ (R ⊗[ℂ] Hℂ[Y]))
    (hs : finiteSliceRegularProduct R grading 𝒜 F Y φ deg hφ cur u₀ star)
      (z a₀ : R) (Q : M → R) (β : {n : ℕ // 0 < n} → R)
      (_coord : LaurentConeBulkCoordinatesOn du laur M degM wt db data R top z a₀ Q β)
      (_hz : z = (laurentConeBulkGenerators du laur M degM wt db data).1)
      (ops : LaurentConeBulkOperators R M db z a₀ Q β)
      (_ : IsActualConeBulkStructure data (@AlgEquiv.refl ℂ ↥R _ _ _) grading 𝒜 F)
      {Λ J : Type} [AddCommGroup Λ] [LinearOrder J]
      (val : M → Λ) (_ : Function.Injective val) (_ : ∀ x y : M, val (x + y) = val x + val y)
      (enum : J ≃ {a : ℕ // 0 < a})
      (exponent : effectiveNumericalCurveClasses Y.structureMap → Λ × ℤ),
      letI : IsLocallyNoetherian Y.over.left := inferInstanceAs (IsLocallyNoetherian Y.scheme)
      letI : LocallyOfFiniteType (Y.over.left ↘ Spec (CommRingCat.of ℂ)) :=
        inferInstanceAs (LocallyOfFiniteType Y.structureMap)
      letI : SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom :=
        inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom)
      letI : T2Space (ComplexPoint Y.over) :=
        ComplexPoint.t2Space_of_pair_mem_affineOpen Y.over (fun z w =>
          ProjectiveSpace.Presentation.pair_mem_affineOpen
            (Classical.choice
              (AlgebraicGeometry.IsProjective.nonempty_presentation (f := Y.over.hom))) z w)
      letI : SecondCountableTopology (ComplexPoint Y.over) :=
        ComplexPoint.secondCountableTopology Y.over
      let pairing := (numericalPairing Y.over (TopologicalSpace.dim Y.over.left)).2.choose
      let divisorClass (i : Fin (L + 1)) :=
        let T := TopCat.of (ComplexPoint Y.over)
        let x := DirectSum.component ℚ ℕ (fun r => ↥(Singular.Cohomology ℚ T r)) 2 (φ i)
        let xQ := (cochainModelComparison ℚ T 2).hom x
        let xLift := (HomologicalComplex.homologyMapIso (singularCochainULiftIso ℚ T).1 2).inv.hom xQ
        let yLift := (complexCoefficients (ComplexPoint Y.over) 2).1.1 xLift
        (HomologicalComplex.homologyMapIso (singularCochainULiftIso ℂ T).1 2).hom.hom yLift
      let c := productCoeffLinear laur data (@AlgEquiv.refl ℂ ↥R _ _ _) val enum
      let coeff (n : ℕ) (w : R) (l : Λ × ℤ) (m : J →₀ ℕ) := c n l m w
      let HY := OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ
      let eCoh : Hℂ[Y] ≃ₗ[ℂ] HY := DirectSum.congrLinearEquiv fun n =>
        (cochainModelComparison ℂ (TopCat.of (ComplexPoint Y.over)) n).toLinearEquiv
      let bas : Module.Basis (Fin (L + 1)) ℂ HY := (quantumPoincareBasis Y φ).1.map eCoh
      let u := u₀
      let character (d : effectiveNumericalCurveClasses Y.structureMap) :=
        Complex.exp (∑ l : {l : Fin (L + 1) // l ≠ 0 ∧ (deg l : ℤ) = 2},
          pairing (divisorClass l.1) d.1 * coeff 0 (u l.1) 0 0)
      let τ (l : Λ × ℤ) (m : J →₀ ℕ) : HY :=
        ∑ i, (coeff 0 (u i) l m -
          if deg i = 2 ∧ l = 0 ∧ m = 0 then coeff 0 (u i) 0 0 else 0) • bas i
      (∀ β n l m, coeff n (cur β) l m =
        if n = 0 ∧ l = exponent β.toAdd ∧ m = 0 then 1 else 0) →
      (∀ i n, n ≠ 0 → ∀ l m, coeff n (u i) l m = 0) →
      ∀ (B : HY ≃ₗ[ℂ] Module.Dual ℂ HY)
        (cor : effectiveNumericalCurveClasses Y.structureMap → ℕ → List HY → Module.Dual ℂ HY)
        (_ : OrdinaryFundamentalSolutionInputs Y B cor)
        {Ξ : Type} (κ : Ξ → Hℂ[Y]) (χ : Ξ → M →+ ℂ) (w : Ξ → ℂ)
        (j : J) (ξ : Ξ) (eta : Λ →+ ℂ) (_ : ∀ q, eta (val q) = χ ξ q)
        (ρ : Λ × ℤ →+ ℂ) (_ : ∀ l, ρ l = eta l.1 + (l.2 : ℂ) * w ξ)
        (x : R ⊗[ℂ] Hℂ[Y])
        (v_poly : Λ × ℤ → (J →₀ ℕ) → Polynomial HY),
        let y := (TensorProduct.comm ℂ Hℂ[Y] R).symm x
        let bas₀ := (quantumPoincareBasis Y φ).1
        (∀ b : M,
          let bounded := fun d => ∃ a : M, val a = (exponent d).1 ∧ wt a ≤ wt b
          {d | bounded d}.Finite ∨
            ((∀ i k, i ≠ 0 → bas.repr (τ (val 0,k) 0) i = 0) ∧
             ∀ W : ℤ, {d | bounded d ∧ novikov_ring.actualNovikovGrading Y.over
               (TopologicalSpace.dim Y.over.left) d ≤ W}.Finite)) →
        (∀ l m n, (v_poly l m).coeff n = tensorCoefficient eCoh.toLinearMap (c n l m) y) →
        (∀ i, bas₀.repr (κ ξ) i ≠ 0 → deg i = 2) →
        ∀ n l m,
          let up (δ : R →ₗ[ℂ] R) (v : Hℂ[Y]) :=
            ((LinearMap.mulLeft ℂ z) ∘ₗ δ).rTensor Hℂ[Y] x +
              star ((1 : R) ⊗ₜ[ℂ] v + δ.rTensor Hℂ[Y] (∑ i, u i ⊗ₜ[ℂ] bas₀ i)) x
          let swap := (TensorProduct.comm ℂ Hℂ[Y] R).symm
          tensorCoefficient eCoh.toLinearMap (c n l m) (swap (up (ops.bulkDerivative (enum j)) 0)) =
            (bulkVPrime Y (fun i => 2 - (db (enum i) : ℤ)) exponent character bas deg B cor
              τ v_poly j l m).coeff n ∧
          tensorCoefficient eCoh.toLinearMap (c n l m) (swap (up (ops.curveDerivation (χ ξ) (w ξ)) (κ ξ))) =
            (divisorVPrime Y (fun i => 2 - (db (enum i) : ℤ)) exponent character bas deg B cor
              ρ (eCoh (κ ξ)) τ v_poly l m).coeff n := by
  let := laur.commRing
  let := laur.algebra
  intro R top grading _ _ 𝒜 _ F Y E hE L φ deg hφ hunit cur u₀ star hs z a₀ Q β coord hz ops
    hstruct Λ J _ _ val hinj hvadd enum exponent
  intro pairing divisorClass c coeff HY eCoh bas u character τ hexp hu_zfree B cor hIn Ξ κ χ w
    j ξ eta heta ρ hρ x v_poly y bas₀ hfinite hv hκ n l m up swap
  have hpar : ∀ (q : ZMod 2) (r : R), r ∈ 𝒜 q → ops.parity r = (-1 : ℤ) ^ q.val • r :=
    LaurentConeBulkOperators.parity_eq_sign_refl du hdu laur degM wt data top z a₀ Q β coord ops
      grading 𝒜 F hstruct
  have hconn := finiteSlice_regular_connection_coefficients (hunit := hunit) R db grading 𝒜 F E hE
    cur u₀ star hs hdu laur data hwt_pos hwt_fin rfl z a₀ Q β coord hz ops hstruct
    val hinj hvadd enum exponent hexp hu_zfree B cor hIn κ χ w j ξ eta heta ρ hρ y v_poly
    hfinite hv hpar hκ
  obtain ⟨hb, hc⟩ := hconn n l m
  have hleb := finiteSlice_regular_leibniz R db grading 𝒜 F cur u₀ star hs ops hpar
    (fun _ : Ξ => κ ξ) (fun _ : Ξ => χ ξ) (fun _ : Ξ => w ξ) (fun _ξ' i hi => hκ i hi)
  let pullC := parameterPullbackOperators R db ops (⇑bas₀) u star κ χ w
  have hbulk_eq : swap (up (ops.bulkDerivative (enum j)) 0) = pullC.1 (enum j) y :=
    (hleb.1 (enum j)).2.2 x
  have hcurve_eq : swap (up (ops.curveDerivation (χ ξ) (w ξ)) (κ ξ)) = pullC.2 ξ y :=
    (hleb.2 ξ).2.2 x
  refine ⟨?_, ?_⟩
  · rw [hbulk_eq]; exact hb
  · rw [hcurve_eq]; exact hc

end
end HodgeAtoms
