module
public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.bulk_divisor_coefficients.target_connections
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.product_coefficients.curve_weight_helpers
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.regular_product.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.existence.correlator_facts.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.regular_product.identity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.center_add
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.center_pole
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.parity_refl
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.initial_clause.coordinates
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.center_map_jacobian.linear_inversion.basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.euler_part.betti_round_trip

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
attribute [local irreducible] admissibleSubstitution quantumPoincareBasis

set_option cleanup.letToHave false in
/-- For a regular product the signed coefficients distribute over the divisor letter and the pole. -/
theorem finiteSlice_pole_regular
    (R : AlgCat.{0} ℂ) (db : {a : ℕ // 0 < a} → ℕ)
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
    (cur : Multiplicative (effectiveNumericalCurveClasses Y.over.hom) → R)
    (u₀ : Fin (L + 1) → R)
    (star : (R ⊗[ℂ] Hℂ[Y]) →+ (R ⊗[ℂ] Hℂ[Y]) →+ (R ⊗[ℂ] Hℂ[Y]))
    (hs : finiteSliceRegularProduct R grading 𝒜 F Y φ deg hφ cur u₀ star)
    {du : ℤ} (hdu : du < 0) (laur : LaurentGradedCompletionData ℂ 2 du)
    {M : Type} [AddCommMonoid M] [Finset.HasAntidiagonal M]
    {degM : M →+ ℤ} {wt : M →+ ℝ}
    (data : @ConeBulkCompletionData ℂ _ laur.carrier laur.commRing laur.algebra
      laur.grading M _ degM wt db)
    (hwt_pos : ∀ m : M, m ≠ 0 → 0 < wt m)
    (hwt_fin : ∀ B : ℝ, {m : M | wt m < B}.Finite)
    [top : TopologicalSpace R] :
    letI := laur.commRing
    letI := laur.algebra
    ∀ (he : R = coneBulkCompletedAlgebra data)
      (z a₀ : R) (Q : M → R) (β : {n : ℕ // 0 < n} → R)
      (_coord : LaurentConeBulkCoordinatesOn du laur M degM wt db data R top z a₀ Q β)
      (_hz : (eqToIso he).toAlgEquiv z =
        (laurentConeBulkGenerators du laur M degM wt db data).1)
      (ops : LaurentConeBulkOperators R M db z a₀ Q β)
      (_ : IsActualConeBulkStructure data (eqToIso he).toAlgEquiv grading 𝒜 F)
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
      let c := productCoeffLinear laur data (eqToIso he).toAlgEquiv val enum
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
        (y : Hℂ[Y] ⊗[ℂ] R)
        (v_poly : Λ × ℤ → (J →₀ ℕ) → Polynomial HY),
        let bas₀ := (quantumPoincareBasis Y φ).1
        (∀ b : M,
          let bounded := fun d => ∃ a : M, val a = (exponent d).1 ∧ wt a ≤ wt b
          {d | bounded d}.Finite ∨
            ((∀ i k, i ≠ 0 → bas.repr (τ (val 0,k) 0) i = 0) ∧
             ∀ W : ℤ, {d | bounded d ∧ novikov_ring.actualNovikovGrading Y.over
               (TopologicalSpace.dim Y.over.left) d ≤ W}.Finite)) →
        (∀ l m n, (v_poly l m).coeff n = tensorCoefficient eCoh.toLinearMap (c n l m) y) →
        (∀ (q : ZMod 2) (r : R), r ∈ 𝒜 q → ops.parity r = (-1 : ℤ) ^ q.val • r) →
        (∀ i, bas₀.repr (κ ξ) i ≠ 0 → deg i = 2) →
        ∀ (hdeg : deg 0 = 0) (k : ℤ) (a : ℂ) (n : ℕ) (l : Λ × ℤ) (m : J →₀ ℕ),
          (¬ ∃ i, Odd (2 - (db (enum i) : ℤ)) ∧ 1 < m i) →
          let D := divisorLetterFamily ρ (eCoh (κ ξ)) τ
          let W := fun (l' : Λ × ℤ) (m' : J →₀ ℕ) =>
            if l' = (0,k) ∧ m' = 0 then a • bas 0 else 0
          let S := fun P => (bulkStarFamily Y (fun i => 2 - (db (enum i) : ℤ))
            exponent character bas deg B cor τ 0 P v_poly l m).coeff n
          S (fun p q => D p q + W p q) = S D + S W := by
  let := laur.commRing
  let := laur.algebra
  intro he z a₀ Q β coord hz ops hstruct Λ J _ _ val hval hvadd enum exponent
  intro pairing divisorClass c coeff HY eCoh bas u character τ hexp hu_zfree B cor hIn
    Ξ κ χ w j ξ eta heta ρ hρ y v_poly bas₀ hfinite hv hpar hκ
  obtain ⟨U, dU, BA, h, v, u', expV, ev, pair, red, hf, hp, hr'⟩ :=
    (finiteSliceRegularProduct_iff ..).mp hs
  let := dU
  let c₀ : HY := ∑ i, (if deg i = 2 then coeff 0 (u i) 0 0 else 0) • bas i
  refine finiteSlice_pole_add hdu laur data hwt_pos hwt_fin R he
    z a₀ Q β coord hz ops grading 𝒜 F hstruct val hval hvadd enum Y φ deg hφ hunit
    U BA pair cur red u h v u' expV ev star hf ?_ ?_ ?_ exponent ?_ hu_zfree character
    ?_ B cor hIn τ ?_ κ χ w j ξ eta heta ρ hρ c₀ y v_poly hfinite ?_ hv hpar hκ
  · intro i j k d P
    simpa only [ZMod.natCast_eq_one_iff_odd] using hr' i j k d P
  · intro i j k d P h0 hodd
    simp only [hp]
    exact bulkCorrelatorCoefficient_divisor_evenProfileCoeff Y E hE L φ deg hφ hunit i j k d P h0 hodd
  · intro i j k d
    refine (reducedCorrelatorCoefficient_finite Y φ deg hφ hunit i j k d.toAdd).subset ?_
    intro P hP
    change red i j k d P ≠ 0 at hP
    rw [hr'] at hP
    change reducedCorrelatorCoefficient Y φ deg hφ i j k d.toAdd P ≠ 0
    rw [reducedCorrelatorCoefficient_def]
    exact hP
  · exact fun d => hexp (Multiplicative.ofAdd d)
  · intro d
    simp only [hp, character, toAdd_ofAdd]
    rfl
  · intro i _ l m
    exact congrFun (bas.repr_sum_self (fun t => coeff 0 (u t) l m -
      if deg t = 2 ∧ l = 0 ∧ m = 0 then coeff 0 (u t) 0 0 else 0)) i
  · intro l m
    rw [map_sum]
    by_cases hz' : (l, m) = 0
    · rw [ite_eq_left hz']
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (show (l,m) = (0,0) from hz')
      dsimp only [τ, c₀]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [tensorCoefficient_tmul, ← add_smul]
      simp only [eq_self, and_true, sub_add_cancel]
      exact congrArg (coeff 0 (u i) 0 0 • ·) (bas₀.map_apply eCoh i).symm
    · rw [ite_eq_right hz', add_zero]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [tensorCoefficient_tmul, ite_eq_right (fun h => hz' (Prod.ext h.2.1 h.2.2)), sub_zero]
      exact congrArg (coeff 0 (u i) l m • ·) (bas₀.map_apply eCoh i).symm

/-- A pole in the unit direction contributes exactly its differentiated scalar to each coefficient. -/
theorem finiteSlice_pole_conversion
    (Y : SmoothProjectiveComplexVariety)
    {Λ J : Type} [AddCommGroup Λ] [LinearOrder J] (θ : J → ℤ)
    (exponent : effectiveNumericalCurveClasses Y.structureMap → Λ × ℤ)
    (character : effectiveNumericalCurveClasses Y.structureMap → ℂ)
    {L : ℕ} (bas : Module.Basis (Fin (L+1)) ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (deg : Fin (L+1) → ℕ) (hb : ∀ i, ∃ x, bas i = DirectSum.of _ (deg i) x)
    (B : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ ≃ₗ[ℂ] Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (cor : effectiveNumericalCurveClasses Y.structureMap → ℕ → List (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) → Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (hIn : OrdinaryFundamentalSolutionInputs Y B cor)
    (τ : Λ × ℤ → (J →₀ ℕ) → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (v_poly : Λ × ℤ → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (hu : bas 0 = 1) (hd : deg 0 = 0) (hex : exponent 0 = 0) (hch : character 0 = 1)
    (ρ : Λ × ℤ →+ ℂ) (D : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (k : ℤ) (a : ℂ) (τ' : Λ × ℤ → (J →₀ ℕ) → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (ht : τ' = fun p q => τ p q +
        if q = 0 then (if p = (0,k) then a else 0) • (1 : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) else 0)
    (n : ℕ) (l : Λ × ℤ) (m : J →₀ ℕ)
    (hr : (∃ i, Odd (θ i) ∧ 1 < m i) → (v_poly (l - (0,k)) m).coeff n = 0)
    (hadd : (¬ ∃ i, Odd (θ i) ∧ 1 < m i) →
          let V := divisorLetterFamily ρ D τ
          let W := fun (l' : Λ × ℤ) (m' : J →₀ ℕ) =>
            if l' = (0,k) ∧ m' = 0 then (ρ (0,k) * a) • bas 0 else 0
          let S := fun P => (bulkStarFamily Y θ exponent character bas deg B cor τ 0 P v_poly l m).coeff n
          S (fun p q => V p q + W p q) = S V + S W) :
    (divisorVPrime Y θ exponent character bas deg B cor ρ D τ' v_poly l m).coeff n =
      (divisorVPrime Y θ exponent character bas deg B cor ρ D τ v_poly l m).coeff n +
        (ρ (0,k) * a) • (v_poly (l - (0,k)) m).coeff n := by
  by_cases hm : ∃ i, Odd (θ i) ∧ 1 < m i
  · rw [divisorVPrime_of_repeated _ _ _ _ _ _ _ _ _ _ _ _ _ _ hm,
      divisorVPrime_of_repeated _ _ _ _ _ _ _ _ _ _ _ _ _ _ hm, hr hm, smul_zero, add_zero]
  have ha := hadd hm
  dsimp only at ha
  let W := fun (p : Λ × ℤ) (q : J →₀ ℕ) =>
    if p = (0,k) ∧ q = 0 then (ρ (0,k) * a) • bas 0 else 0
  have hlet : divisorLetterFamily ρ D τ' =
      fun p q => divisorLetterFamily ρ D τ p q + W p q := by
    funext p q
    rw [divisorLetterFamily_def, divisorLetterFamily_def, ht]
    dsimp only [W]
    by_cases hp : p = (0,k)
    · subst p
      by_cases hq : q = 0 <;> simp [hq, hu, smul_add, mul_smul, add_right_comm]
    · simp [hp]
  unfold W at hlet
  have htr : bulkStarFamily Y θ exponent character bas deg B cor τ' 0
      (divisorLetterFamily ρ D τ') v_poly l m =
      bulkStarFamily Y θ exponent character bas deg B cor τ 0
      (divisorLetterFamily ρ D τ') v_poly l m := by
    rw [ht]
    exact finiteSlice_pole_translation Y θ exponent character bas deg hb B cor hIn τ
      (fun p => if p = (0,k) then a else 0) 0 _ _ _ _
  have hw := finiteSlice_pole_letter Y θ exponent character bas deg hb B cor hIn τ
    v_poly 0 hu hd hex hch (0,k) (ρ (0,k) * a) l m
  have hww : bulkStarFamily Y θ exponent character bas deg B cor τ 0 W v_poly l m =
      (ρ (0,k) * a) • v_poly (l - (0,k)) m := by
    refine Eq.trans ?_ hw
    congr 1
    funext p q
    dsimp only [W]
    split_ifs <;> rfl
  rw [divisorVPrime_of_not_repeated _ _ _ _ _ _ _ _ _ _ _ _ _ _ hm,
      divisorVPrime_of_not_repeated _ _ _ _ _ _ _ _ _ _ _ _ _ _ hm,
      Polynomial.coeff_add, Polynomial.coeff_add, htr, hlet, ha, add_assoc]
  refine congrArg (_ + ·) (congrArg (_ + ·) ?_)
  refine Eq.trans (congrArg (fun z : Polynomial (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) => z.coeff n) hww) ?_
  rw [Polynomial.coeff_smul]

end
end HodgeAtoms
