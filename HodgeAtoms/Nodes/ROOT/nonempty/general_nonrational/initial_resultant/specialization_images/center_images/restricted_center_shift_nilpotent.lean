module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.coefficient_rings
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.scalar_extension_matrix
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_fixed_decomposition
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
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.translated_coefficient_map_public.IsTranslatedEulerCoefficientMap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.curve_energy_and_cone_filtrations
import Mathlib.AlgebraicGeometry.Morphisms.WeaklyEtale
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Normal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_resultant.specialization_images.center_images.restricted_center_shift_nilpotent.center_unit_value
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_resultant.specialization_images.center_images.restricted_center_shift_nilpotent.center_nilpotent_of_unit_value
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_resultant.specialization_images.center_images.restricted_center_shift_nilpotent.scalar_extension_matrix_of_invariant
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_resultant.specialization_images.center_images.restricted_center_shift_nilpotent.origin_cup_columns_theorem
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_resultant.specialization_images.center_images.restricted_center_shift_nilpotent.restricted_euler_class_origin_expansion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_resultant.specialization_images.center_images.restricted_center_shift_nilpotent.origin_cup_general_column
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_resultant.specialization_images.center_images.restricted_center_shift_nilpotent.center_unit_novikov_origin
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_resultant.specialization_images.center_images.restricted_center_shift_nilpotent.initial_clause_second
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_resultant.specialization_images.center_images.restricted_center_shift_nilpotent.center_laurent_identity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_resultant.specialization_images.center_images.restricted_center_shift_nilpotent.center_matrix_nilpotent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_resultant.specialization_images.center_images.restricted_center_shift_nilpotent.center_translated_eval
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_resultant.specialization_images.center_images.restricted_center_shift_nilpotent.center_nilpotent_assembly
import HodgeAtoms.Nodes.«def».iritani.master_fourier_source_filtration.base_map_sub
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_resultant.specialization_images.translated_map_origin
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_euler_eigenvalues.cup_matrix_nilpotent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_euler_eigenvalues.cup_matrix_unit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_euler_eigenvalues.degree_zero_unit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_euler_eigenvalues.nilpotent_of_entries
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.lambda_phase.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_clause.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.degree_two_clause.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_euler_eigenvalues.zero_restriction_graded.degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.laurent_order_filtration_public.laurentOrderFiltration.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.blowupLaurentZFree.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.IsConeBulkCoefficientLimit.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.bulk_free_substitution_helpers_scalar_coeff
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.laurent_coefficient_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_euler_eigenvalues.evaluated_cup_at_zero.basis_product_zero_restriction.center_curve_nonzero

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped MvPowerSeries.WithPiTopology
open scoped DirectSum TensorProduct Classical MonObj AlgebraicGeometry BigOperators
open HodgeAtoms.TwistInvariance

namespace HodgeAtoms

open BlowupCoefficientRings CurveEnergyAndConeFiltrations
open TauCeti.AlgebraicGeometry.Chow (cyclesOfDimension cycleClass mem_cyclesOfDimension_iff mem_pointsOfDimension)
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

local notation "Base" => Spec (CommRingCat.of ℂ)
local notation "Ttor" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "DeformationCenter[" X "," I "]" => masterBlowupCentre X I

section

attribute [local irreducible] blowupTargetCompletion blowupLaurent coneBulkCoefficient
attribute [local irreducible] blowupCoefficientRings actualZBulkSeriesRing
attribute [local irreducible] Scheme.IdealSheafData.blowUp
attribute [local irreducible] admissibleSubstitution quantumPoincareBasis
attribute [local irreducible] admissibleParameterPullback smoothCenterBlowupVariety
attribute [local irreducible] equivariantCurveLattice laurentQuantumModules
attribute [local irreducible] restrictedQuantumEulerOperator

variable (Y Z : SmoothProjectiveComplexVariety)
  (I : Y.scheme.IdealSheafData)
  [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ Y.over.hom)]
  (eZ : Z.over ≅ Over.mk (I.subschemeι ≫ Y.over.hom))
  (r : ℕ) (hr : 2 ≤ r)
  (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
    (m : ℕ∞) = Order.coheight z ∧
    ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
  (g : degenerationGeometry Y.over I)
  (ω : AmpleRealDivisorClass DeformationCenter[Y.over,I].blowUp)
  (NZ : FiniteLocallyFreeSheaf.FixedRank Z.scheme r)
  (hNZ : Nonempty (NZ.1.obj ≅ SheafOfModules.dual
    (Scheme.Hom.conormal (eZ.hom.left ≫ I.subschemeι)).obj))
  (ℓY : ((oneCycleGroup Y.over.left ⧸
    (⨅ L : InvertibleSheaf Y.over.left, (oneCyclePairing Y.over.hom L).ker)) ×
      (Fin 3 → ℤ)) →+ ℝ)
  (hℓY : ∀ x ∈ (equivariantCurveLattice ℂ Y.over I r hr hcodim
    (standardProjectiveLineScalingAction Base) g).2.1.2.1, x ≠ 0 → 0 < ℓY x)
  (hiY : ℓY ∈ @interior _
    (TopologicalSpace.induced (fun f : _ →+ ℝ => (f : _ → ℝ)) inferInstance)
    {f | ∀ c : (equivariantCurveLattice ℂ Y.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) g).2.1.2.1, 0 ≤ f c.val})
  (ℓYt : ((oneCycleGroup Y.over.left ⧸
    (⨅ L : InvertibleSheaf Y.over.left, (oneCyclePairing Y.over.hom L).ker)) ×
      (Fin 3 → ℤ)) →+ ℝ)
  (hℓYt : ∀ x ∈ (equivariantCurveLattice ℂ Y.over I r hr hcodim
    (standardProjectiveLineScalingAction Base) g).2.1.2.2, x ≠ 0 → 0 < ℓYt x)
  (hiYt : ℓYt ∈ @interior _
    (TopologicalSpace.induced (fun f : _ →+ ℝ => (f : _ → ℝ)) inferInstance)
    {f | ∀ c : (equivariantCurveLattice ℂ Y.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) g).2.1.2.2, 0 ≤ f c.val})
  (db : {a : ℕ // 0 < a} → ℕ)

local notation "𝔸" => (blowupCoefficientRings (K := ℂ) ℂ Y.over I r hr hcodim
  (standardProjectiveLineScalingAction Base) g ω ℓY hℓY ℓYt hℓYt db).2.2.2.1

local notation "Ỹ" => smoothCenterBlowupVariety Y I r hr hcodim

set_option cleanup.letToHave false in
/-- The evaluated center substitution on the Hodge restriction of the quantum Euler
operator has nilpotent difference from the Fourier scalar `c_j`. The coefficient
expansion identifies each `ψ j` with the center substitution for `D`, and `ev`
is the joint bulk and Novikov constant term. The Laurent coordinate is
`T = 𝔮^(-1/N)`, so `λ_j = lambdaPhase r j · T^(-N/(r-1))` in that coordinate. -/
@[blueprint "ROOT.nonempty.general_nonrational.initial_resultant.specialization_images.center_images.restricted_center_shift_nilpotent"]
theorem restrictedCenterShiftNilpotent
    (grading : ℤ × ZMod 2 → Submodule ℂ 𝔸) [GradedRing grading]
    [SupercommutativeAlgebra 𝔸 grading]
    (𝒜 : ZMod 2 → Submodule ℂ 𝔸) [GradedAlgebra 𝒜]
    (F : ℕ → Ideal 𝔸)
    (hstruct : IsActualConeBulkStructure (blowupTargetCompletion (K := ℂ) ℂ Y.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) g ω db).2.2.2
      (((fun {A B : AlgCat ℂ} (i : A ≅ B) => (i.toAlgEquiv : A ≃ₐ[ℂ] B))
        (eqToIso (blowupTargetCompletion_eq (K := ℂ) ℂ Y.over I r hr hcodim
          (standardProjectiveLineScalingAction Base) g ω ℓY hℓY ℓYt hℓYt db))))
      grading 𝒜 F)
    (gKir : degenerationGeometry Y.over I
      ⟨Ttor, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (hKir : DegenerationHyperplaneClasses gKir)
    (hg : g = masterDegenerationGeometryStandard gKir)
    (AY : InvertibleSheaf Y.scheme) (hAY : IsAmple Y.scheme AY)
    (AYt : InvertibleSheaf (Ỹ).scheme) (hAYt : IsAmple (Ỹ).scheme AYt)
    (LY : ℕ) (φY : Module.Basis (Fin (LY + 1)) ℚ (DirectSum ℕ (fun n =>
      Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) n)))
    (eY : Fin (LY + 1) → ℕ) (hφY : ∀ i, ∃ a, φY i = DirectSum.of _ (eY i) a)
    (hunitY : φY 0 = DirectSum.of _ 0 (Singular.cohomologyUnitZero ℚ
      (TopCat.of (ComplexPoint Y.over))))
    (jY : Fin (LY + 1) → {a : ℕ // 0 < a}) (hjY : Function.Injective jY)
    (hdegreeY : ∀ i, db (jY i) = eY i)
    (LYt : ℕ) (φYt : Module.Basis (Fin (LYt + 1)) ℚ (DirectSum ℕ (fun n =>
      Singular.Cohomology ℚ (TopCat.of (ComplexPoint (Ỹ).over)) n)))
    (eYt : Fin (LYt + 1) → ℕ) (hφYt : ∀ i, ∃ a, φYt i = DirectSum.of _ (eYt i) a)
    (hunitYt : φYt 0 = DirectSum.of _ 0 (Singular.cohomologyUnitZero ℚ
      (TopCat.of (ComplexPoint (Ỹ).over))))
    (jYt : Fin (LYt + 1) → {a : ℕ // 0 < a}) (hjYt : Function.Injective jYt)
    (hdegreeYt : ∀ i, db (jYt i) = eYt i)
    (AZ : InvertibleSheaf Z.scheme) (hAZ : IsAmple Z.scheme AZ)
    (LZ : ℕ) (φZ : Module.Basis (Fin (LZ + 1)) ℚ (DirectSum ℕ (fun n =>
      Singular.Cohomology ℚ (TopCat.of (ComplexPoint Z.over)) n)))
    (eC : Fin (LZ + 1) → ℕ) (hφZ : ∀ i, ∃ a, φZ i = DirectSum.of _ (eC i) a)
    (hunitZ : φZ 0 = DirectSum.of _ 0 (Singular.cohomologyUnitZero ℚ
      (TopCat.of (ComplexPoint Z.over))))
    (jZ : Fin (LZ + 1) → {a : ℕ // 0 < a}) (hjZ : Function.Injective jZ)
    (hdZ : ∀ i, db (jZ i) = eC i)
    (n : ℕ) (hn : SmoothOfRelativeDimension n Y.over.hom)
    (hnZ : SmoothOfRelativeDimension (n - r) (I.subschemeι ≫ Y.over.hom))
    (hrn : r ≤ n)
    (D : IritaniDecompositionData Y Z I eZ r hr hcodim g ω NZ hNZ ℓY hℓY hiY ℓYt hℓYt hiYt db
      grading 𝒜 F gKir hKir AY hAY AYt hAYt LY φY eY hφY hunitY jY hjY hdegreeY
      LYt φYt eYt hφYt hunitYt jYt hjYt hdegreeYt AZ hAZ LZ φZ eC hφZ hunitZ jZ hjZ hdZ hg hstruct)
    (hDeg : IritaniDegreeTwoClause Y Z I eZ r hr hcodim g ω NZ hNZ ℓY hℓY hiY ℓYt hℓYt hiYt db grading 𝒜 F gKir hKir AY hAY AYt hAYt LY φY eY hφY hunitY jY hjY hdegreeY
      LYt φYt eYt hφYt hunitYt jYt hjYt hdegreeYt AZ hAZ LZ φZ eC hφZ hunitZ jZ hjZ hdZ hg hstruct D)
    (hinit : IritaniInitialClause Y Z I eZ r hr hcodim g ω NZ hNZ ℓY hℓY hiY ℓYt hℓYt hiYt db grading 𝒜 F gKir hKir AY hAY AYt hAYt LY φY eY hφY hunitY jY hjY hdegreeY
      LYt φYt eYt hφYt hunitYt jYt hjYt hdegreeYt AZ hAZ LZ φZ eC hφZ hunitZ jZ hjZ hdZ hg hstruct D)
    (SYt : Finset (Fin (LYt + 1))) (SZ : Finset (Fin (LZ + 1)))
    (hSYt : IsHodgeAdaptedBasis Ỹ φYt SYt) (hSZ : IsHodgeAdaptedBasis Z φZ SZ)
    (mZ sZ : ℕ) (hmZ : mZ ≤ sZ)
    (kZ : {i : Fin (sZ + 1) // mZ < i.val} → ℕ) (hkZ : ∀ i, 2 ≤ kZ i)
    (eSZ : Fin (sZ + 1) ≃ SZ)
    (heSZ0 : (eSZ 0 : Fin (LZ + 1)) = 0)
    (heSZdiv : ∀ i : Fin mZ, eC (eSZ ⟨i.val + 1, by omega⟩) = 2)
    (heSZhigh : ∀ i : {i : Fin (sZ + 1) // mZ < i.val}, eC (eSZ i.1) = 2 * kZ i)
    {σt : Type} [Fintype σt] (eSYt : σt ≃ SYt)
    (N : ℕ) (hN : 0 < N)
    (hdiv : ramificationIndex (r : ℤ) (Int.ofNat_le.mpr hr) ∣ N)
    (φH : Module.Basis (Fin (sZ + 1)) ℂ (hodgeClassSpaces Z).1.1)
    (degH : Fin (sZ + 1) → ℕ)
    (hφH : ∀ j, ∃ (p : ℕ)
      (a : (TauCeti.singularCohomologyFunctor (ModuleCat.of ℚ (ULift.{0} ℚ)) ℚ
        (ModuleCat.of ℚ (ULift.{0} ℚ)) (2 * p)).obj
          (Opposite.op (TopCat.of Z.analyticPoint))),
      degH j = 2 * p ∧
        (φH j).val = DirectSum.of _ (2 * p) ((complexCoefficients Z.analyticPoint (2 * p)).1.1 a))
    (hunitH : (φH 0).val = DirectSum.of _ 0
      (((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) 0).mapIso
        (singularCochainULiftIso ℂ (TopCat.of Z.analyticPoint)).1).inv.hom
          (TopCat.singularCohomologyZeroOne (k := ℂ) (TopCat.of Z.analyticPoint))))
    (hdegH : ∀ i, degH i = eC (eSZ i))
    (hdegH2 : ∀ i : Fin (sZ + 1), 1 ≤ i.val → i.val ≤ mZ → degH i = 2)
    (hdegHhigh : ∀ i : {i : Fin (sZ + 1) // mZ < i.val}, degH i.1 = 2 * kZ i)
    (hbasisH : ∀ i, complexPointULiftToBetti Z.over (φH i).val =
      (quantumPoincareBasis Z φZ).1 (eSZ i)) :
    letI : Z.scheme.Over Base := OverClass.ofHom Z.structureMap
    letI : IsProper (Z.scheme ↘ Base) := show IsProper Z.structureMap from inferInstance
    letI : SmoothOfRelativeDimension (n - r) (Z.scheme ↘ Base) := by
      change SmoothOfRelativeDimension (n - r) Z.over.hom
      have hi : eZ.hom.left ≫ (I.subschemeι ≫ Y.over.hom) = Z.over.hom := Over.w eZ.hom
      rw [← hi]
      simpa only [Nat.zero_add] using
        (smoothOfRelativeDimension_comp (n := 0) (m := n - r) (f := eZ.hom.left)
          (g := I.subschemeι ≫ Y.over.hom) (hg := hnZ))
    letI : IsLocallyNoetherian Z.over.left := LocallyOfFiniteType.isLocallyNoetherian Z.over.hom
    letI : LocallyOfFiniteType (Z.over.left ↘ Base) :=
      show LocallyOfFiniteType Z.structureMap from inferInstance
    letI : SecondCountableTopology (ComplexPoint Z.over) :=
      ComplexPoint.secondCountableTopology Z.over
    letI : T2Space (ComplexPoint Z.over) := inferInstance
    let i : Z.scheme ⟶ Y.scheme := eZ.hom.left ≫ I.subschemeι
    letI : IsClosedImmersion i := by dsimp only [i]; infer_instance
    let hi : i ≫ Y.structureMap = Z.structureMap := by
      rw [Category.assoc]
      exact Over.w eZ.hom
    let MY := ↥(effectiveNumericalCurveClasses Y.structureMap)
    let MZ := ↥(effectiveNumericalCurveClasses Z.structureMap)
    let energyY := energyOnEffectiveNumericalClasses Y.structureMap AY
    let pushZ : MZ →+ MY := numericalInclusionPushforward (Z := Z) (Y := Y) i hi
    let ρ : MZ →+ ℤ := (degreeOnNumericalQuotient Z.over.hom
      ((FiniteLocallyFreeSheaf.determinant Z.scheme r).obj NZ)).comp
      (effectiveNumericalCurveClasses Z.over.hom).subtype
    let K := LaurentSeries ℂ
    letI : Field K := inferInstanceAs (Field (LaurentSeries ℂ))
    letI : Algebra ℂ K := inferInstanceAs (Algebra ℂ (LaurentSeries ℂ))
    letI : CharZero K :=
      charZero_of_injective_algebraMap (algebraMap ℂ (LaurentSeries ℂ)).injective
    let B := TauCeti.NovikovSeries K MY energyY
    letI : CommRing B := TauCeti.NovikovSeries.instCommRing
    letI : Algebra ℂ B := TauCeti.NovikovSeries.instAlgebra
    let S := MvPowerSeries σt B
    letI : CommRing S := MvPowerSeries.instCommRing
    let ringsZ := coefficientRings (F := ℂ) Z.scheme (n - r) AZ hAZ ℂ mZ sZ hmZ kZ hkZ
    let CZ := ↥ringsZ.polynomial
    let RZ := ↥ringsZ.finiteHomogeneous
    let incRZ : RZ →+* CZ := Subring.inclusion ringsZ.finiteHomogeneous_le_polynomial
    letI := (blowupLaurent ℂ (r : ℤ)).2.1
    letI := (blowupLaurent ℂ (r : ℤ)).2.2.1
    let tc := blowupTargetCompletion (K := ℂ) ℂ Y.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) g ω db
    let e : 𝔸 ≃ₐ[ℂ] coneBulkCompletedAlgebra tc.2.2.2 := (fun {A B : AlgCat ℂ} (i : A ≅ B) => (i.toAlgEquiv : A ≃ₐ[ℂ] B)) (eqToIso (blowupTargetCompletion_eq (K := ℂ) ℂ Y.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) g ω ℓY hℓY ℓYt hℓYt db))
    let lc : ℤ → (blowupLaurent ℂ (r : ℤ)).1 →ₗ[ℂ] ℂ :=
      fun k => (blowupLaurent ℂ (r : ℤ)).2.2.2.2.1.2.2 0 k
    let 𝔰 := ramificationIndex (r : ℤ) (Int.ofNat_le.mpr hr)
    let m₀ : ℕ := N / 𝔰
    let embY : MY →+
        ((oneCycleGroup Y.over.left ⧸
          (⨅ L : InvertibleSheaf Y.over.left, (oneCyclePairing Y.over.hom L).ker)) ×
            (Fin 3 → ℤ)) :=
      (AddMonoidHom.inl _ (Fin 3 → ℤ)).comp (effectiveNumericalCurveClasses Y.over.hom).subtype
    let hb : σt → {a : ℕ // 0 < a} := fun H => jYt (eSYt H).1
    let TZ := TopCat.of (ComplexPoint Z.over)
    let divisorClass (k : Fin mZ) := rationalToComplexCohomology TZ 2
      ((cochainModelComparison ℚ TZ 2).hom ((φZ (eSZ ⟨k.val + 1, by omega⟩)) 2))
    let chow := (cycleClass (X := Z.scheme) (k := 1)).comp
      (AddSubgroup.inclusion (show oneCycleGroup Z.scheme ≤ cyclesOfDimension Z.scheme 1 from
        fun _ h => mem_cyclesOfDimension_iff.mpr
          (fun x hx => mem_pointsOfDimension.mpr ⟨1, h x hx, rfl⟩)))
    let curveClass := (projectiveCycleClass Z.over 1).toAddMonoidHom.comp
      ((TensorProduct.mk ℤ ℚ _ 1).toAddMonoidHom.comp chow)
    ∀ (heven : ∀ H : σt, Even (db (hb H)))
      (ς : Fin (r - 1) → Fin (sZ + 1) → S)
      (c : Fin (r - 1) → Fin mZ → ℂ)
      (pairingZ : Fin mZ → MZ →+ ℂ)
      (ψ : Fin (r - 1) → (CZ →+* S)),
      (∀ k (δ : MZ) (u : oneCycleGroup Z.scheme),
        QuotientAddGroup.mk' (⨅ L, (oneCyclePairing Z.structureMap L).ker) u = δ.val →
          pairingZ k δ = mixedKroneckerPairing ℂ TZ 2 (divisorClass k) (curveClass u)) →
      (∀ j l, IsNovikovImage tc.2.2.2 lc m₀ embY energyY hb heven
        (e ((D.2.1 j).1.1 (eSZ l).1)) (ς j l)) →
      (∀ j l (J : σt →₀ ℕ) (β : MY) (t : ℤ), ¬ ((N / (r - 1) : ℕ) : ℤ) ∣ t →
        ((MvPowerSeries.coeff J (ς j l)).coeff β).coeff t = 0) →
      (∀ j : Fin (r - 1),
        IsTranslatedEulerCoefficientMap
          (energyOnEffectiveNumericalClasses Z.structureMap AZ) energyY
          ringsZ.polynomial pushZ ((N / (r - 1) : ℕ) • ρ) pairingZ
          (Option.elim' (ς j 0) (fun idx => ς j idx.1))
          (fun k : Fin mZ => ς j ⟨k.val + 1, by omega⟩) (c j) (ψ j)) →
      ∀ (ev : S →+* K), (∀ f, ev f = (MvPowerSeries.coeff 0 f).coeff 0) →
      let bZ := (quantumPoincareBasis Z φZ).1
      letI : FiniteDimensional ℂ (⨁ k : ℕ,
        Singular.Cohomology ℂ (TopCat.of (ComplexPoint Z.over)) k) := Module.Finite.of_basis bZ
      let high : ∀ i : Fin (sZ + 1), mZ < i.val → ∃ k : ℕ, 2 ≤ k ∧ degH i = 2 * k :=
        fun i hi => ⟨kZ ⟨i, hi⟩, hkZ ⟨i, hi⟩, hdegHhigh ⟨i, hi⟩⟩
      let κ := restrictedQuantumEulerOperator Z AZ hAZ sZ mZ hmZ φH degH (by
        intro j
        obtain ⟨p, a, hdeg, ha⟩ := hφH j
        have hmem := mem_hodgeClasses_of_lof_mem_ambient Z p a
          (ha ▸ (φH j).property)
        exact ⟨p, ⟨a, hmem⟩, hdeg, ha⟩) hunitH hdegH2 high LZ bZ
      ∀ j : Fin (r - 1),
        let lam : K := HahnSeries.single (-((N / (r - 1) : ℕ) : ℤ)) (lambdaPhase r j.val)
        let cj : K := -((r : K) - 1) * lam
        cj ≠ 0 ∧
          ∀ (J : Type) [Fintype J] [DecidableEq J]
            (w : Module.Basis J ℂ (hodgeClassSpaces Z).1.1),
            ∃ A : Matrix J J RZ,
              IsScalarExtensionMatrix (k := ℂ) κ
                (fun i => complexPointULiftToBetti Z.over (w i).val) (A.map Subtype.val) ∧
              IsNilpotent (A.map ((ev.comp (ψ j)).comp incRZ) - cj • 1) := by
  intro i hi MY MZ energyY pushZ ρ K B S ringsZ CZ RZ incRZ
    tc e lc 𝔰 m₀ embY hb TZ divisorClass chow curveClass
    heven ς c pairingZ ψ hpairing hiv hdivT htrans ev hev
    bZ high κ j lam cj
  letI hKfield : Field K := inferInstanceAs (Field (LaurentSeries ℂ))
  letI hKalg : Algebra ℂ K := inferInstanceAs (Algebra ℂ (LaurentSeries ℂ))
  letI hKchar : CharZero K :=
    charZero_of_injective_algebraMap (algebraMap ℂ (LaurentSeries ℂ)).injective
  letI hRZring : CommRing RZ := SubringClass.toCommRing ringsZ.finiteHomogeneous
  letI hCZring : CommRing CZ := SubringClass.toCommRing ringsZ.polynomial
  have hlamK : lambdaPhase r j.val ≠ 0 := by
    intro hzero
    have hp := lambdaPhase_pow r j.val hr
    rw [hzero, zero_pow (by omega : r - 1 ≠ 0)] at hp
    exact (pow_ne_zero r (by norm_num : (-1 : ℂ) ≠ 0)) hp.symm
  have hr1 : (r : K) - 1 ≠ 0 := by
    have hsub : (r : K) - 1 = ((r - 1 : ℕ) : K) := by
      rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
    rw [hsub]
    exact Nat.cast_ne_zero.mpr (by omega : r - 1 ≠ 0)
  have hcj_ne : cj ≠ 0 := by
    simp only [cj, lam]
    refine mul_ne_zero (neg_ne_zero.mpr hr1) ?_
    exact HahnSeries.single_ne_zero hlamK
  refine ⟨hcj_ne, ?_⟩
  intro J hJfin hJdec w
  have hφHred : ∀ j, ∃ (p : ℕ)
      (a : HodgeStructure.Pure.hodgeClasses p (pureHodgeStructureDegree Z p)),
      degH j = 2 * p ∧
        (φH j).val = DirectSum.of _ (2 * p)
          ((complexCoefficients Z.analyticPoint (2 * p)).1.1 a) := by
    intro j
    obtain ⟨p, a, hdeg, ha⟩ := hφH j
    have hmem := mem_hodgeClasses_of_lof_mem_ambient Z p a
      (ha ▸ (φH j).property)
    exact ⟨p, ⟨a, hmem⟩, hdeg, ha⟩
  haveI hSmoothZ : SmoothOfRelativeDimension (n - r) Z.structureMap := by
    change SmoothOfRelativeDimension (n - r) Z.over.hom
    have hzig : eZ.hom.left ≫ (I.subschemeι ≫ Y.over.hom) = Z.over.hom := Over.w eZ.hom
    rw [← hzig]
    simpa only [Nat.zero_add] using
      (smoothOfRelativeDimension_comp (n := 0) (m := n - r) (f := eZ.hom.left)
        (g := I.subschemeι ≫ Y.over.hom) (hg := hnZ))
  have hnov0 : IsNovikovImage tc.2.2.2 lc m₀ embY energyY hb heven
      (e ((D.2.1 j).1.1 0)) (ς j 0) := by
    have h := hiv j 0
    have h0 : (eSZ 0).val = 0 := heSZ0
    rwa [h0] at h
  have hunitvalue : ev (ς j 0) = cj := by
    have hval := center_unit_value Y Z I eZ r hr hcodim g ω NZ hNZ
      ℓY hℓY hiY ℓYt hℓYt hiYt db grading 𝒜 F hstruct gKir hKir hg
      AY hAY AYt hAYt LY φY eY hφY hunitY jY hjY hdegreeY
      LYt φYt eYt hφYt hunitYt jYt hjYt hdegreeYt
      AZ hAZ LZ φZ eC hφZ hunitZ jZ hjZ hdZ D hDeg hinit
      N hN hdiv j hb heven (ς j 0) hnov0
    calc
      ev (ς j 0) = (MvPowerSeries.coeff 0 (ς j 0)).coeff 0 := hev (ς j 0)
      _ = cj := by simpa only [cj, lam] using hval
  exact center_nilpotent_of_unit_value Z AZ hAZ (n - r) LZ φZ eC hφZ hunitZ
    sZ mZ hmZ kZ hkZ SZ eSZ heSZ0 φH degH hφHred hunitH hdegH hdegH2 hdegHhigh hbasisH
    MY energyY pushZ (fun δ hδ => by
      by_contra hne
      exact numericalInclusionPushforward_ne_zero i hi δ hne hδ)
    ((N / (r - 1) : ℕ) • ρ) σt (ς j) (c j) pairingZ (ψ j) (htrans j)
    ev hev cj hunitvalue J w

end
end HodgeAtoms
