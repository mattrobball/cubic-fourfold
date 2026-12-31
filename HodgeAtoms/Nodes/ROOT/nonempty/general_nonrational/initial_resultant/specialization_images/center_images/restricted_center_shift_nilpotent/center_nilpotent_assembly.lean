module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.coefficient_rings
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.scalar_extension_matrix
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_fixed_decomposition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.triple_root_property.transported_hodge_spaces
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.triple_root_property.transported_hodge_spaces.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.degree_two_clause
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_clause
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.base_map_injective.base_submersion.coefficient_landing.novikov_image
public import TauCeti.RingTheory.NovikovSeries.TopologicalRing
public import Mathlib.RingTheory.MvPowerSeries.PiTopology
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Other.AlgebraicGeometry.ComplexPoint.ProjectiveSecondCountable
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.RingTheory.LaurentSeries
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_fails_property.hodge_of_ambient
public import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.translated_coefficient_map_public.IsTranslatedEulerCoefficientMap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.curve_energy_and_cone_filtrations
public import Mathlib.AlgebraicGeometry.Morphisms.WeaklyEtale
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Normal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_resultant.specialization_images.center_images.restricted_center_shift_nilpotent.scalar_extension_matrix_of_invariant
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_resultant.specialization_images.center_images.restricted_center_shift_nilpotent.origin_cup_columns_theorem
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_resultant.specialization_images.center_images.restricted_center_shift_nilpotent.origin_cup_general_column
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_resultant.specialization_images.center_images.restricted_center_shift_nilpotent.restricted_euler_class_origin_expansion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_resultant.specialization_images.center_images.restricted_center_shift_nilpotent.center_unit_novikov_origin
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_resultant.specialization_images.center_images.restricted_center_shift_nilpotent.center_matrix_nilpotent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_resultant.specialization_images.translated_map_origin
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_euler_eigenvalues.cup_matrix_nilpotent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_euler_eigenvalues.cup_matrix_unit
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_euler_eigenvalues.degree_zero_unit
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_euler_eigenvalues.nilpotent_of_entries
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.laurent_order_filtration_public.laurentOrderFiltration.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.blowupLaurentZFree.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.IsConeBulkCoefficientLimit.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.bulk_free_substitution_helpers_scalar_coeff
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.laurent_coefficient_zero
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_euler_eigenvalues.evaluated_cup_at_zero.basis_product_zero_restriction.center_curve_nonzero

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped MvPowerSeries.WithPiTopology
open scoped DirectSum TensorProduct Classical MonObj AlgebraicGeometry BigOperators
open HodgeAtoms.TwistInvariance

namespace HodgeAtoms

open BlowupCoefficientRings CurveEnergyAndConeFiltrations
open Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers
open Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants
open Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.bulk_coordinate_ideal_filtration

set_option quotPrecheck false

attribute [local irreducible] fourierInitialConstants masterCenterNormalData blowupTargetCompletion
attribute [local irreducible] coneBulkCoefficient
attribute [local irreducible] blowupCoefficientRings actualZBulkSeriesRing
attribute [local irreducible] Scheme.IdealSheafData.blowUp
attribute [local irreducible] admissibleSubstitution quantumPoincareBasis
attribute [local irreducible] admissibleParameterPullback smoothCenterBlowupVariety
attribute [local irreducible] equivariantCurveLattice laurentQuantumModules
attribute [local irreducible] restrictedQuantumEulerOperator

/-- Given the center Hodge basis data, a field extension `K`, a coordinate vector `u` with
`u 0 = cj`, and a scalar-extension matrix `A` over a ring `R` with polynomial lifts `P` whose
evaluations give the entries of `σ A`, the evaluated matrix `A.map σ` shifted by `cj` is
nilpotent. -/
theorem center_nilpotent_assembly
    (Z : SmoothProjectiveComplexVariety)
    (AZ : TauCeti.AlgebraicGeometry.InvertibleSheaf Z.scheme) (hAZ : IsAmple Z.scheme AZ)
    (LZ : ℕ)
    (φZ : Module.Basis (Fin (LZ + 1)) ℚ
      (⨁ n : ℕ, Singular.Cohomology ℚ (TopCat.of (ComplexPoint Z.over)) n))
    (eC : Fin (LZ + 1) → ℕ)
    (hφZ : ∀ i, ∃ a, φZ i = DirectSum.of _ (eC i) a)
    (hunitZ : φZ 0 = DirectSum.of _ 0
      (Singular.cohomologyUnitZero ℚ (TopCat.of (ComplexPoint Z.over))))
    (sZ mZ : ℕ) (hmZ : mZ ≤ sZ)
    (φH : Module.Basis (Fin (sZ + 1)) ℂ (hodgeClassSpaces Z).1.1)
    (degH : Fin (sZ + 1) → ℕ)
    (hφH : ∀ j, ∃ (p : ℕ)
      (a : HodgeStructure.Pure.hodgeClasses p (pureHodgeStructureDegree Z p)),
      degH j = 2 * p ∧
        (φH j).val = DirectSum.of _ (2 * p)
          ((complexCoefficients Z.analyticPoint (2 * p)).1.1 a))
    (hunitH : (φH 0).val = DirectSum.of _ 0
      (((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) 0).mapIso
        (singularCochainULiftIso ℂ (TopCat.of Z.analyticPoint)).1).inv.hom
          (TopCat.singularCohomologyZeroOne (k := ℂ) (TopCat.of Z.analyticPoint))))
    (hdegH2 : ∀ i : Fin (sZ + 1), 1 ≤ i.val → i.val ≤ mZ → degH i = 2)
    (kHigh : {i : Fin (sZ + 1) // mZ < i.val} → ℕ)
    (hkHigh : ∀ i, 2 ≤ kHigh i ∧ degH i.1 = 2 * kHigh i)
    (idx : Fin (sZ + 1) ↪ Fin (LZ + 1)) (hidx0 : idx 0 = 0)
    (hbasisH : ∀ i, complexPointULiftToBetti Z.over (φH i).val =
      (quantumPoincareBasis Z φZ).1 (idx i))
    (hdegH : ∀ i, degH i = eC (idx i))
    {K : Type} [Field K] [Algebra ℂ K]
    (u : Fin (LZ + 1) → K) (cj : K) (heC0 : eC 0 = 0) (huv : u (idx 0) = cj)
    (J : Type) [Fintype J] [DecidableEq J]
    (w : Module.Basis J ℂ (hodgeClassSpaces Z).1.1)
    (R : Type) [CommRing R]
    (A : Matrix J J R)
    (f : R → TauCeti.NovikovSeries
      (MvPowerSeries (Option {i : Fin (sZ + 1) // mZ < i.val}) ℂ)
      (↥(effectiveNumericalCurveClasses Z.structureMap))
      (energyOnEffectiveNumericalClasses Z.structureMap AZ))
    (σ : R →+* K)
    (hA : IsScalarExtensionMatrix (k := ℂ)
      (restrictedQuantumEulerOperator Z AZ hAZ sZ mZ hmZ φH degH hφH hunitH hdegH2
        (fun i hi => ⟨kHigh ⟨i, hi⟩, (hkHigh ⟨i, hi⟩).1, (hkHigh ⟨i, hi⟩).2⟩) LZ
        (quantumPoincareBasis Z φZ).1)
      (fun i => complexPointULiftToBetti Z.over (w i).val) (A.map f))
    (P : Matrix J J (MvPolynomial (Option {i : Fin (sZ + 1) // mZ < i.val}) ℂ))
    (hPmat : ∀ l t : J, MvPolynomial.coeToMvPowerSeries.ringHom (P l t) =
      (f (A l t)).coeff 0)
    (hσ : ∀ l t : J, σ (A l t) =
      MvPolynomial.eval₂ (algebraMap ℂ K)
        (Option.elim' (u (idx 0)) (fun t => u (idx t.1))) (P l t)) :
    IsNilpotent (A.map σ - cj • 1) := by
  classical
  let V := Option {i : Fin (sZ + 1) // mZ < i.val}
  let Cbar := TauCeti.NovikovSeries (MvPowerSeries V ℂ)
    (↥(effectiveNumericalCurveClasses Z.structureMap))
    (energyOnEffectiveNumericalClasses Z.structureMap AZ)
  letI hCbarRing : CommRing Cbar := TauCeti.NovikovSeries.instCommRing
  letI hCbarAlg : Algebra ℂ Cbar := TauCeti.NovikovSeries.instAlgebra
  let A' : Matrix J J Cbar := A.map f
  let bZ := (quantumPoincareBasis Z φZ).1
  let TZ := TopCat.of (ComplexPoint Z.over)
  let Xamb := ⨁ r : ℕ, Singular.Cohomology ℂ TZ r
  let c1X : Xamb := DirectSum.of (fun r : ℕ => Singular.Cohomology ℂ TZ r) 2
    (complexifiedTangentChernClass Z)
  let coeffToSeries : MvPolynomial V ℂ →ₗ[ℂ] MvPowerSeries V ℂ :=
    (MvPolynomial.coeToMvPowerSeries.algHom (σ := V) (R := ℂ) (A := ℂ)).toLinearMap
  let highZ : ∀ i : Fin (sZ + 1), mZ < i.val → ∃ k : ℕ, 2 ≤ k ∧ degH i = 2 * k :=
    fun i hi => ⟨kHigh ⟨i, hi⟩, hkHigh ⟨i, hi⟩⟩
  let tPoly : Fin (LZ + 1) → MvPolynomial V ℂ := fun i =>
    MvPolynomial.C (bZ.repr c1X i) +
      (if i = 0 then MvPolynomial.X (none : V) else 0) +
      ∑ l : {i : Fin (sZ + 1) // mZ < i.val},
        if idx l.1 = i then
          MvPolynomial.C ((1 : ℂ) - (degH l.1 : ℂ) / 2) * MvPolynomial.X (some l)
        else 0
  have hEdecomp : restrictedEulerClass Z AZ sZ mZ φH degH =
      ∑ i : Fin (LZ + 1), bZ i ⊗ₜ[ℂ]
        (TauCeti.NovikovSeries.single 0 (coeffToSeries (tPoly i))) := by
    have hE := restrictedEulerClass_originExpansion Z AZ LZ φZ sZ mZ φH degH
      hunitH kHigh hkHigh idx hidx0 hbasisH
    simpa only [bZ, tPoly, coeffToSeries, c1X] using hE
  have hgeneral := originCupGeneralColumn Z AZ hAZ LZ φZ sZ mZ hmZ φH degH
    hφH hunitH hdegH2 highZ tPoly hEdecomp
  let x : V → K := Option.elim' (u (idx 0)) (fun t => u (idx t.1))
  let v : Fin (LZ + 1) → K := fun i =>
    algebraMap ℂ K (bZ.repr c1X i) +
      (if i = 0 then u (idx 0) else 0) +
      ∑ l : {i : Fin (sZ + 1) // mZ < i.val},
        if idx l.1 = i then
          (((1 : ℂ) - (degH l.1 : ℂ) / 2) • u (idx l.1))
        else 0
  have hv_eval : ∀ i : Fin (LZ + 1),
      MvPolynomial.eval₂ (algebraMap ℂ K) x (tPoly i) = v i := by
    intro i
    change MvPolynomial.eval₂Hom (algebraMap ℂ K) x (tPoly i) = v i
    have h_term : ∀ l : {i : Fin (sZ + 1) // mZ < i.val},
        MvPolynomial.eval₂Hom (algebraMap ℂ K) x
          (if idx l.1 = i then
            MvPolynomial.C ((1 : ℂ) - (degH l.1 : ℂ) / 2) * MvPolynomial.X (some l)
          else 0) =
        if idx l.1 = i then
          algebraMap ℂ K ((1 : ℂ) - (degH l.1 : ℂ) / 2) * u (idx l.1) else 0 := by
      intro l
      by_cases h : idx l.1 = i
      · simp only [if_pos h, map_mul, MvPolynomial.eval₂Hom_C,
          MvPolynomial.eval₂Hom_X', x, Option.elim']
      · simp only [if_neg h, map_zero]
    have h_unit :
        MvPolynomial.eval₂Hom (algebraMap ℂ K) x
          (if i = 0 then MvPolynomial.X (none : V) else 0) =
        if i = 0 then u (idx 0) else 0 := by
      by_cases h : i = 0
      · simp only [if_pos h, MvPolynomial.eval₂Hom_X', x, Option.elim']
      · simp only [if_neg h, map_zero]
    simp only [tPoly, v]
    simp only [map_add, map_sum, MvPolynomial.eval₂Hom_C]
    rw [h_unit, Finset.sum_congr rfl (fun l _ => h_term l)]
    simp only [Algebra.smul_def]
  have hv0 : v 0 = cj := by
    have hc1 : bZ.repr c1X 0 = 0 := by
      apply quantumPoincareBasis_repr_eq_zero_of_ne Z φZ eC hφZ 2
        (complexifiedTangentChernClass Z) 0
      rw [heC0]
      norm_num
    have hidxne : ∀ l : {i : Fin (sZ + 1) // mZ < i.val}, idx l.1 ≠ 0 := by
      intro l h
      have hidx : idx l.1 = idx 0 := by rw [hidx0]; exact h
      have hval : l.1 = 0 := idx.injective hidx
      have hgt := l.property
      rw [hval] at hgt
      simp at hgt
    have hsum_zero :
        (∑ l : {i : Fin (sZ + 1) // mZ < i.val},
          if idx l.1 = (0 : Fin (LZ + 1)) then
            (((1 : ℂ) - (degH l.1 : ℂ) / 2) • u (idx l.1)) else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro l _
      simp [hidxne l]
    simp [v, hc1, hsum_zero, huv]
  let H := fun n : ℕ => ↥(TZ.singularCohomology (ModuleCat.of ℂ ℂ) ℂ
    (ModuleCat.of ℂ ℂ) n)
  letI : DirectSum.GSemiring H := singularCohomologyGSemiring TZ ℂ
  let cmp := DirectSum.congrLinearEquiv fun n =>
    (cochainModelComparison ℂ TZ n).symm.toLinearEquiv
  let ec := bZ.map cmp.symm
  let cup : Matrix (Fin (LZ + 1)) (Fin (LZ + 1)) K := fun k l =>
    ∑ i, v i * algebraMap ℂ K (ec.repr (ec i * ec l) k)
  have hCupFinal := originCupFinal Z AZ hAZ LZ φZ eC hφZ hunitZ sZ mZ hmZ
    φH degH hφH hunitH hdegH2 kHigh hkHigh idx hidx0 hbasisH hdegH
    u hgeneral hv_eval (hodgeClassSpaces Z).1.1 (Or.inl rfl)
    J w A' P hA hPmat
  have hcol : ∀ t : J,
      Matrix.toLin (Algebra.TensorProduct.basis K bZ) (Algebra.TensorProduct.basis K bZ)
        cup ((1 : K) ⊗ₜ[ℂ] complexPointULiftToBetti Z.over (w t).val) =
      ∑ l : J, σ (A l t) ⊗ₜ[ℂ]
        complexPointULiftToBetti Z.over (w l).val := by
    intro t
    have h := hCupFinal t
    calc
      Matrix.toLin (Algebra.TensorProduct.basis K bZ) (Algebra.TensorProduct.basis K bZ)
          cup ((1 : K) ⊗ₜ[ℂ] complexPointULiftToBetti Z.over (w t).val)
          = ∑ l : J, MvPolynomial.eval₂ (algebraMap ℂ K) x (P l t) ⊗ₜ[ℂ]
              complexPointULiftToBetti Z.over (w l).val := h
      _ = ∑ l : J, σ (A l t) ⊗ₜ[ℂ]
              complexPointULiftToBetti Z.over (w l).val := by
            refine Finset.sum_congr rfl fun l _ => ?_
            rw [← hσ l t]
  have hv' : ∀ i : Fin (LZ + 1), eC i = 0 → v i - (if i = 0 then cj else 0) = 0 := by
    intro i hi0
    have hi : i = 0 := degreeZero_eq_unit Z LZ φZ eC hφZ hunitZ i hi0
    subst i
    simp [hv0]
  have hcup_nil : IsNilpotent (cup - cj • 1) := by
    have h := cupMatrix_shift_nilpotent Z LZ φZ eC hφZ hunitZ K v cj hv'
    simpa only [bZ, TZ, cmp, ec, v, cup] using h
  let S1 := (hodgeClassSpaces Z).1.1
  let Tlin := (complexPointULiftToBetti Z.over).toLinearMap
  let S' := (transportedHodgeSpaces Z).1
  have hS' : S1.map Tlin = S' := by
    dsimp only [S', S1, Tlin]
    rw [transportedHodgeSpaces_eq Z]
  have hcolA : ∀ t : J,
      Matrix.toLin (Algebra.TensorProduct.basis K bZ) (Algebra.TensorProduct.basis K bZ)
        cup ((1 : K) ⊗ₜ[ℂ] (Tlin (w t).val)) =
      ∑ l : J, (A.map σ) l t ⊗ₜ[ℂ] (Tlin (w l).val) := by
    intro t
    simpa only [Tlin, LinearEquiv.coe_toLinearMap, Matrix.map_apply] using hcol t
  exact isNilpotent_of_baseChange_map_subspace (k := ℂ) (K := K)
    (I := Fin (LZ + 1)) (J := J) cup cj hcup_nil bZ S1 S' Tlin
    (by simpa only [Tlin, LinearEquiv.coe_toLinearMap] using
      (complexPointULiftToBetti Z.over).injective) hS' w (A.map σ) hcolA

end HodgeAtoms
