module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.base_map_injective.base_submersion.coefficient_landing.novikov_image
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.base_map_injective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.actual_ample_energy_on_effective_numerical_classes.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.bounded_degree_finiteness
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.blowup_source_coefficient_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.translated_coefficient_map
import HodgeAtoms.Nodes.Concepts.SmoothConnectedClosedSubvariety.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.coefficient_rings
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.anticanonical_class.curve_degree_additive.effective_cartier_divisor_invertible_sheaf
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.translated_coefficient_map_public.IsTranslatedEulerCoefficientMap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_fixed_decomposition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.connection_clause
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.degree_two_clause
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.homogeneity_clause
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_clause
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.curve_energy_and_cone_filtrations
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.parameter_laurent_support
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.xy_free_clause
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.source_map_injective.proper_pushforward_effective
public import Hironaka.Algebra.Local.PowerSeriesRegular
public import Hironaka.Scheme.BlowUp.BlowUpAlong
public import Mathlib.AlgebraicGeometry.Morphisms.WeaklyEtale
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Normal
public import Mathlib.RingTheory.PowerSeries.Ideal
public import Other.AlgebraicGeometry.ComplexPoint.ProjectiveConnected
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing
import Other.AlgebraicGeometry.ComplexPoint.ProjectiveSecondCountable
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff
import Other.AlgebraicGeometry.ComplexPoint.SmoothConnected
import Hironaka.Scheme.FiniteType
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.SpecializationInjective.GaloisGenericFibreDescent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_descent.comparison_coefficients.coefficient_ring_dim
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_descent.comparison_coefficients.translated_family
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_descent.comparison_coefficients.novikov_index

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped DirectSum TensorProduct Classical MonObj AlgebraicGeometry BigOperators
  MvPowerSeries.WithPiTopology
open HodgeAtoms.TwistInvariance

namespace HodgeAtoms

open BlowupCoefficientRings CurveEnergyAndConeFiltrations
open Nodes.«def».proper_numerical_curve_pushforward (properNumericalCurvePushforward)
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
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) Base)
local notation "DeformationCenter[" X "," I "]" => masterBlowupCentre X I

section

attribute [local irreducible] blowupCoefficientRings actualZBulkSeriesRing
attribute [local irreducible] admissibleSubstitution quantumPoincareBasis
attribute [local irreducible] admissibleParameterPullback
attribute [local irreducible] equivariantCurveLattice laurentQuantumModules

local notation "Blowup[" X "," I "," r "," hr "," hc "]" => smoothCenterBlowupVariety X I r hr hc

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
/-- PIECE 5 -/
theorem centerMaps_translated
    (grading : ℤ × ZMod 2 → Submodule ℂ 𝔸) [GradedRing grading]
    [SupercommutativeAlgebra 𝔸 grading]
    (𝒜 : ZMod 2 → Submodule ℂ 𝔸) [GradedAlgebra 𝒜]
    (F : ℕ → Ideal 𝔸)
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
    (τA : TopologicalSpace 𝔸) (z a : 𝔸)
    (Q : (equivariantCurveLattice ℂ Y.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) g).2.1.1 → 𝔸)
    (b : {k : ℕ // 0 < k} → 𝔸)
    (hpres : CenterLaurentOperatorsPresented Y Z I eZ r hr hcodim
      (standardProjectiveLineScalingAction Base) g ω NZ hNZ AZ hAZ LZ φZ eC hφZ hunitZ
      db jZ hjZ hdZ ℓY hℓY ℓYt hℓYt τA z a Q b)
    (ops : @LaurentConeBulkOperators 𝔸 _ _ τA _ _ db z a Q b)
    (hb : ∀ k, b k ∈ grading (2 - (db k : ℤ), (db k : ZMod 2)))
    (n : ℕ) (hn : SmoothOfRelativeDimension n Y.over.hom)
    (hnZ : SmoothOfRelativeDimension (n - r) (I.subschemeι ≫ Y.over.hom))
    (hrn : r ≤ n)
    (hstruct : IsActualConeBulkStructure (blowupTargetCompletion (K := ℂ) ℂ Y.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) g ω db).2.2.2
      (((fun {A B : AlgCat ℂ} (i : A ≅ B) => (i.toAlgEquiv : A ≃ₐ[ℂ] B)) (eqToIso (blowupTargetCompletion_eq (K := ℂ) ℂ Y.over I r hr hcodim
        (standardProjectiveLineScalingAction Base) g ω ℓY hℓY ℓYt hℓYt db))))
      grading 𝒜 F)
    (sYt : ParameterSubstitutionData Y Z I eZ r hr hcodim g ω NZ hNZ ℓY hℓY hiY ℓYt hℓYt hiYt db
        grading 𝒜 F
        (IsLaurentCoefficientMap.ofBlowup AY hAY AYt hAYt LY φY eY hφY hunitY jY hjY hdegreeY
          LYt φYt eYt hφYt hunitYt jYt hjYt hdegreeYt))
    (D : IritaniDecompositionData Y Z I eZ r hr hcodim g ω NZ hNZ ℓY hℓY hiY ℓYt hℓYt hiYt db
      grading 𝒜 F gKir hKir AY hAY AYt hAYt LY φY eY hφY hunitY jY hjY hdegreeY
      LYt φYt eYt hφYt hunitYt jYt hjYt hdegreeYt AZ hAZ LZ φZ eC hφZ hunitZ jZ hjZ hdZ hg hstruct)
    (hcoords : sYt.1.1 = (fun α => b (jYt α)))
    (hconn : IritaniConnectionClause Y Z I eZ r hr hcodim g ω NZ hNZ ℓY hℓY hiY ℓYt hℓYt hiYt db grading 𝒜 F gKir hKir AY hAY AYt hAYt LY φY eY hφY hunitY jY hjY hdegreeY
      LYt φYt eYt hφYt hunitYt jYt hjYt hdegreeYt AZ hAZ LZ φZ eC hφZ hunitZ jZ hjZ hdZ τA z a Q b hpres ops hb sYt hg hstruct D)
    (hhom : IritaniHomogeneityClause Y Z I eZ r hr hcodim g ω NZ hNZ ℓY hℓY hiY ℓYt hℓYt hiYt db grading 𝒜 F gKir hKir AY hAY AYt hAYt LY φY eY hφY hunitY jY hjY hdegreeY
      LYt φYt eYt hφYt hunitYt jYt hjYt hdegreeYt AZ hAZ LZ φZ eC hφZ hunitZ jZ hjZ hdZ hg hstruct D)
    (hDeg : IritaniDegreeTwoClause Y Z I eZ r hr hcodim g ω NZ hNZ ℓY hℓY hiY ℓYt hℓYt hiYt db grading 𝒜 F gKir hKir AY hAY AYt hAYt LY φY eY hφY hunitY jY hjY hdegreeY
      LYt φYt eYt hφYt hunitYt jYt hjYt hdegreeYt AZ hAZ LZ φZ eC hφZ hunitZ jZ hjZ hdZ hg hstruct D)
    (hinit : IritaniInitialClause Y Z I eZ r hr hcodim g ω NZ hNZ ℓY hℓY hiY ℓYt hℓYt hiYt db grading 𝒜 F gKir hKir AY hAY AYt hAYt LY φY eY hφY hunitY jY hjY hdegreeY
      LYt φYt eYt hφYt hunitYt jYt hjYt hdegreeYt AZ hAZ LZ φZ eC hφZ hunitZ jZ hjZ hdZ hg hstruct D)
    (hjac : IritaniJacobianClause Y Z I eZ r hr hcodim g ω NZ hNZ ℓY hℓY hiY ℓYt hℓYt hiYt db grading 𝒜 F gKir hKir AY hAY AYt hAYt LY φY eY hφY hunitY jY hjY hdegreeY
      LYt φYt eYt hφYt hunitYt jYt hjYt hdegreeYt AZ hAZ LZ φZ eC hφZ hunitZ jZ hjZ hdZ τA z a Q b hpres ops hg hstruct D)
    (hequiv : IritaniHodgeEquivariance Y Z I eZ r hr hcodim g ω NZ hNZ ℓY hℓY hiY ℓYt hℓYt hiYt db grading 𝒜 F gKir hKir AY hAY AYt hAYt LY φY eY hφY hunitY jY hjY hdegreeY
      LYt φYt eYt hφYt hunitYt jYt hjYt hdegreeYt AZ hAZ LZ φZ eC hφZ hunitZ jZ hjZ hdZ τA z a Q b ops n hn hnZ hrn hg hstruct D)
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
    (hdiv : (if Even r then r - 1 else 2 * (r - 1)) ∣ N) :
    letI : Z.scheme.Over Base := OverClass.ofHom Z.structureMap
    letI : IsProper (Z.scheme ↘ Base) := show IsProper Z.structureMap from inferInstance
    letI : SmoothOfRelativeDimension (n - r) (Z.scheme ↘ Base) := by
      change SmoothOfRelativeDimension (n - r) Z.over.hom
      have hi : eZ.hom.left ≫ (I.subschemeι ≫ Y.over.hom) = Z.over.hom := Over.w eZ.hom
      rw [← hi]
      simpa only [Nat.zero_add] using
        (smoothOfRelativeDimension_comp (n := 0) (m := n - r) (f := eZ.hom.left)
          (g := I.subschemeι ≫ Y.over.hom) (hg := hnZ))
    letI : SmoothOfRelativeDimension (TopologicalSpace.dim Z.scheme) (Z.scheme ↘ Base) := by
      change SmoothOfRelativeDimension (TopologicalSpace.dim Z.scheme) Z.structureMap
      infer_instance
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
    let IZ := Option {i : Fin (sZ + 1) // mZ < i.val}
    let ringsZ := coefficientRings (F := ℂ) Z.scheme (TopologicalSpace.dim Z.scheme) AZ hAZ ℂ mZ sZ hmZ kZ hkZ
    let CZ := ↥ringsZ.polynomial
    letI := (blowupLaurent ℂ (r : ℤ)).2.1
    letI := (blowupLaurent ℂ (r : ℤ)).2.2.1
    let tc := blowupTargetCompletion (K := ℂ) ℂ Y.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) g ω db
    let e : 𝔸 ≃ₐ[ℂ] coneBulkCompletedAlgebra tc.2.2.2 := (fun {A B : AlgCat ℂ} (i : A ≅ B) => (i.toAlgEquiv : A ≃ₐ[ℂ] B)) (eqToIso (blowupTargetCompletion_eq (K := ℂ) ℂ Y.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) g ω ℓY hℓY ℓYt hℓYt db))
    let lc : ℤ → (blowupLaurent ℂ (r : ℤ)).1 →ₗ[ℂ] ℂ :=
      fun k => (blowupLaurent ℂ (r : ℤ)).2.2.2.2.1.2.2 0 k
    let 𝔰 : ℕ := if Even r then r - 1 else 2 * (r - 1)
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
    ∃ (heven : ∀ H : σt, Even (db (hb H)))
      (ς : Fin (r - 1) → Fin (sZ + 1) → S)
      (c : Fin (r - 1) → Fin mZ → ℂ)
      (pairingZ : Fin mZ → MZ →+ ℂ)
      (ψ : Fin (r - 1) → (CZ →+* S)),
      (∀ k (δ : MZ) (u : oneCycleGroup Z.scheme),
        QuotientAddGroup.mk' (⨅ L, (oneCyclePairing Z.structureMap L).ker) u = δ.val →
          pairingZ k δ = mixedKroneckerPairing ℂ TZ 2 (divisorClass k) (curveClass u)) ∧
      (∀ j l, IsNovikovImage tc.2.2.2 lc (N / ramificationIndex (r : ℤ) (by exact_mod_cast hr))
        embY energyY hb heven (e ((D.2.1 j).1.1 (eSZ l).1)) (ς j l)) ∧
      (∀ j, IsTranslatedEulerCoefficientMap
        (energyOnEffectiveNumericalClasses Z.structureMap AZ) energyY
        ringsZ.polynomial pushZ ((N / (r - 1)) • ρ) pairingZ
        (ς j ∘ Option.elim' 0 Subtype.val)
        (fun (k : Fin mZ) => ς j ⟨k.val + 1, by omega⟩) (c j) (ψ j)) := by
  classical
  letI : SmoothOfRelativeDimension n Y.over.hom := hn
  have hdimZ : TopologicalSpace.dim Z.scheme = n - r := by
    letI : SmoothOfRelativeDimension (n - r) Z.over.hom := by
      have hi' : eZ.hom.left ≫ (I.subschemeι ≫ Y.over.hom) = Z.over.hom := Over.w eZ.hom
      rw [← hi']
      simpa only [Nat.zero_add] using
        (smoothOfRelativeDimension_comp (n := 0) (m := n - r) (f := eZ.hom.left)
          (g := I.subschemeι ≫ Y.over.hom) (hg := hnZ))
    exact SmoothOfRelativeDimension.dim_eq Z.over.hom (n - r)
  obtain ⟨hfib, heven, ς, c, pairingZ, ψz, hpairZ, hς, hsuppZ, hcZ, hψZ⟩ :=
    centerMaps Y Z I eZ r hr hcodim g ω NZ hNZ
      ℓY hℓY hiY ℓYt hℓYt hiYt db grading 𝒜 F gKir hKir hg
      AY hAY AYt hAYt LY φY eY hφY hunitY jY hjY hdegreeY
      LYt φYt eYt hφYt hunitYt jYt hjYt hdegreeYt AZ hAZ LZ φZ eC hφZ hunitZ jZ hjZ hdZ
      τA z a Q b hpres ops hb n hn hnZ hrn hstruct sYt D hcoords hconn hhom hDeg hinit hjac hequiv
      SYt SZ hSYt hSZ mZ sZ hmZ kZ hkZ eSZ heSZ0 heSZdiv heSZhigh eSYt N hN hdiv
  letI : Z.scheme.Over Base := OverClass.ofHom Z.structureMap
  letI : IsProper (Z.scheme ↘ Base) := show IsProper Z.structureMap from inferInstance
  letI : SmoothOfRelativeDimension (n - r) (Z.scheme ↘ Base) := by
    change SmoothOfRelativeDimension (n - r) Z.over.hom
    have hi' : eZ.hom.left ≫ (I.subschemeι ≫ Y.over.hom) = Z.over.hom := Over.w eZ.hom
    rw [← hi']
    simpa only [Nat.zero_add] using
      (smoothOfRelativeDimension_comp (n := 0) (m := n - r) (f := eZ.hom.left)
        (g := I.subschemeι ≫ Y.over.hom) (hg := hnZ))
  letI : SmoothOfRelativeDimension (TopologicalSpace.dim Z.scheme) (Z.scheme ↘ Base) := by
    change SmoothOfRelativeDimension (TopologicalSpace.dim Z.scheme) Z.structureMap
    infer_instance
  letI : IsLocallyNoetherian Z.over.left := LocallyOfFiniteType.isLocallyNoetherian Z.over.hom
  letI : LocallyOfFiniteType (Z.over.left ↘ Base) :=
    show LocallyOfFiniteType Z.structureMap from inferInstance
  letI : SecondCountableTopology (ComplexPoint Z.over) :=
    ComplexPoint.secondCountableTopology Z.over
  letI : T2Space (ComplexPoint Z.over) := inferInstance
  letI : SmoothOfRelativeDimension n Y.over.hom := hn
  letI : SecondCountableTopology (ComplexPoint Y.over) := ComplexPoint.secondCountableTopology Y.over
  letI : T2Space (ComplexPoint Y.over) := inferInstance
  intro i hi MY MZ energyY pushZ ρ K B S IZ ringsZ CZ tc e lc 𝔰 m₀ embY hb TZ divisorClass chow curveClass
  have hposY : ∀ β : MY, β ≠ 0 → 0 < energyY β :=
    positiveEnergyOnEffectiveNumericalClasses Y AY
      (smoothProjectiveComplexVariety_isGrothendieckProjective Y) hAY
  let R0 := (coefficientRings (F := ℂ) Z.scheme (n - r) AZ hAZ ℂ mZ sZ hmZ kZ hkZ).polynomial
  have hR : ∀ f ∈ R0, ∀ δ, f.coeff δ ∈
      (MvPolynomial.coeToMvPowerSeries.ringHom : MvPolynomial IZ ℂ →+* MvPowerSeries IZ ℂ).range := by
    intro f hf δ
    exact ((coefficientRings (F := ℂ) Z.scheme (n - r) AZ hAZ ℂ mZ sZ hmZ kZ hkZ).polynomial_mem_iff f).mp hf δ
  have hRingZ : R0 = ringsZ.polynomial :=
    coefficientRings_polynomial_congr (F := ℂ) Z.scheme hdimZ.symm AZ hAZ ℂ mZ sZ hmZ kZ hkZ
  let energyZ : MZ →+ ℝ := energyOnEffectiveNumericalClasses Z.structureMap AZ
  let divZ : Fin (r - 1) → Fin mZ → S := fun j k => ς j ⟨k.val + 1, by omega⟩
  let bulkZ : Fin (r - 1) → IZ → S :=
    fun j (u : IZ) => Option.elim' (ς j 0) (fun idx => ς j idx.1) u
  obtain ⟨ψz', hCenterZ⟩ := exists_translatedFamily_of_formula
    energyZ energyY hposY R0 ringsZ.polynomial hRingZ hR
    pushZ (N / (r - 1)) ρ pairingZ bulkZ bulkZ (fun j => rfl) divZ c hcZ ψz hψZ
  have hram : ramificationIndex (r : ℤ) (by exact_mod_cast hr) =
      if Even r then r - 1 else 2 * (r - 1) := by
    simp only [ramificationIndex, Int.even_natCast]
    split_ifs <;> omega
  let bulkB : Fin (r - 1) → IZ → S :=
    fun j (u : IZ) => ς j (Option.elim' 0 Subtype.val u)
  have hbulkEq : ∀ j, bulkZ j = bulkB j := fun j =>
    funext fun u => by cases u <;> rfl
  refine ⟨heven, ς, c, pairingZ, ψz', ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · intro k δ u hu
    exact hpairZ k δ u hu
  · intro j l
    exact (hς j l).congr_index (congrArg (fun q => N / q) hram.symm)
  · intro j
    have h := hCenterZ j
    rw [hbulkEq j] at h
    exact h

end

end HodgeAtoms
