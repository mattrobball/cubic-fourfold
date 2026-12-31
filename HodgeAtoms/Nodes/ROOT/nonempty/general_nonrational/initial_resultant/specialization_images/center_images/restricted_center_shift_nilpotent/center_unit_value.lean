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
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.translated_coefficient_map_public.IsTranslatedEulerCoefficientMap
import Mathlib.AlgebraicGeometry.Morphisms.WeaklyEtale
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Normal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.curve_energy_and_cone_filtrations
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_resultant.specialization_images.center_images.restricted_center_shift_nilpotent.scalar_extension_matrix_of_invariant
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_resultant.specialization_images.center_images.restricted_center_shift_nilpotent.origin_cup_columns_theorem
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_resultant.specialization_images.center_images.restricted_center_shift_nilpotent.restricted_euler_class_origin_expansion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_resultant.specialization_images.center_images.restricted_center_shift_nilpotent.origin_cup_general_column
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
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_resultant.specialization_images.center_images.restricted_center_shift_nilpotent.initial_degree_two_zero_mem
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_resultant.specialization_images.center_images.restricted_center_shift_nilpotent.initial_laurent_order_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_resultant.specialization_images.center_images.restricted_center_shift_nilpotent.center_unit_novikov_origin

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

attribute [local irreducible] fourierInitialConstants masterCenterNormalData blowupTargetCompletion
attribute [local irreducible] coneBulkZeroRestriction blowupLaurentZFree IsNovikovImage
attribute [local irreducible] coneBulkCoefficient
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

/-- At the origin, the Novikov image of the j-th center unit coordinate has joint constant
term equal to `-((r : LaurentSeries ℂ) - 1) * single (-(N / (r - 1))) (lambdaPhase r j)`. -/
theorem center_unit_value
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
    (D : IritaniDecompositionData Y Z I eZ r hr hcodim g ω NZ hNZ ℓY hℓY hiY ℓYt hℓYt hiYt db
      grading 𝒜 F gKir hKir AY hAY AYt hAYt LY φY eY hφY hunitY jY hjY hdegreeY
      LYt φYt eYt hφYt hunitYt jYt hjYt hdegreeYt AZ hAZ LZ φZ eC hφZ hunitZ jZ hjZ hdZ hg hstruct)
    (hDeg : IritaniDegreeTwoClause Y Z I eZ r hr hcodim g ω NZ hNZ ℓY hℓY hiY ℓYt hℓYt hiYt db grading 𝒜 F gKir hKir AY hAY AYt hAYt LY φY eY hφY hunitY jY hjY hdegreeY
      LYt φYt eYt hφYt hunitYt jYt hjYt hdegreeYt AZ hAZ LZ φZ eC hφZ hunitZ jZ hjZ hdZ hg hstruct D)
    (hinit : IritaniInitialClause Y Z I eZ r hr hcodim g ω NZ hNZ ℓY hℓY hiY ℓYt hℓYt hiYt db grading 𝒜 F gKir hKir AY hAY AYt hAYt LY φY eY hφY hunitY jY hjY hdegreeY
      LYt φYt eYt hφYt hunitYt jYt hjYt hdegreeYt AZ hAZ LZ φZ eC hφZ hunitZ jZ hjZ hdZ hg hstruct D)
    (N : ℕ) (hN : 0 < N)
    (hdiv : ramificationIndex (r : ℤ) (Int.ofNat_le.mpr hr) ∣ N)
    (j : Fin (r - 1))
    {σ : Type} (hb : σ → {a : ℕ // 0 < a}) (heven : ∀ H : σ, Even (db (hb H)))
    (s0 : MvPowerSeries σ (TauCeti.NovikovSeries (LaurentSeries ℂ)
      ↥(effectiveNumericalCurveClasses Y.structureMap)
      (energyOnEffectiveNumericalClasses Y.structureMap AY)))
    (hnov : IsNovikovImage (blowupTargetCompletion (K := ℂ) ℂ Y.over I r hr hcodim
        (standardProjectiveLineScalingAction Base) g ω db).2.2.2
      (fun k => (blowupLaurent ℂ (r : ℤ)).2.2.2.2.1.2.2 0 k)
      (N / ramificationIndex (r : ℤ) (Int.ofNat_le.mpr hr))
      (((AddMonoidHom.inl _ (Fin 3 → ℤ)).comp
        (effectiveNumericalCurveClasses Y.over.hom).subtype) :
        ↥(effectiveNumericalCurveClasses Y.structureMap) →+
          ((oneCycleGroup Y.over.left ⧸
            (⨅ L : InvertibleSheaf Y.over.left, (oneCyclePairing Y.over.hom L).ker)) ×
              (Fin 3 → ℤ)))
      (energyOnEffectiveNumericalClasses Y.structureMap AY) hb heven
      ((((fun {A B : AlgCat ℂ} (i : A ≅ B) => (i.toAlgEquiv : A ≃ₐ[ℂ] B))
        (eqToIso (blowupTargetCompletion_eq (K := ℂ) ℂ Y.over I r hr hcodim
          (standardProjectiveLineScalingAction Base) g ω ℓY hℓY ℓYt hℓYt db))))
        ((D.2.1 j).1.1 0))
      s0) :
    (MvPowerSeries.coeff 0 s0).coeff 0 =
      -((r : LaurentSeries ℂ) - 1) *
        HahnSeries.single (-((N / (r - 1) : ℕ) : ℤ)) (lambdaPhase r j.val) := by
  let Lr := blowupLaurent ℂ (r : ℤ)
  letI hLrRing : CommRing Lr.1 := Lr.2.1
  letI hLrAlg : Algebra ℂ Lr.1 := Lr.2.2.1
  have hdeg₂ := initial_degree_two_zero_mem Y Z I eZ r hr hcodim g ω NZ hNZ
    ℓY hℓY hiY ℓYt hℓYt hiYt db grading 𝒜 F hstruct gKir hKir hg
    AY hAY AYt hAYt LY φY eY hφY hunitY jY hjY hdegreeY
    LYt φYt eYt hφYt hunitYt jYt hjYt hdegreeYt
    AZ hAZ LZ φZ eC hφZ hunitZ jZ hjZ hdZ D hDeg j
  obtain ⟨heC0, hρ_grad, hρ_zfree⟩ := hdeg₂
  let cn := masterCenterNormalData Y I r hr hcodim
  letI cnSmooth : SmoothOfRelativeDimension cn.2.2.1
      (Over.mk (I.subschemeι ≫ Y.over.hom)).hom := cn.2.2.2.1
  letI cnT2 : T2Space (ComplexPoint (Over.mk (I.subschemeι ≫ Y.over.hom))) :=
    cn.2.2.2.2.2.2.2.2.1
  letI cnSC : SecondCountableTopology
      (ComplexPoint (Over.mk (I.subschemeι ≫ Y.over.hom))) :=
    cn.2.2.2.2.2.2.2.2.2.1
  let lamJ : Lr.1 :=
    (fourierInitialConstants Y.over I cn.2.2.1 r j.val hr cn.2.2.2.2.1
      cn.2.2.2.2.2.1).1
  have hlam_eq : lamJ = (fourierInitialConstants Y.over I
      (masterCenterNormalData Y I r hr hcodim).2.2.1 r j.val hr
      (masterCenterNormalData Y I r hr hcodim).2.2.2.2.1
      (masterCenterNormalData Y I r hr hcodim).2.2.2.2.2.1).1 := rfl
  have hpair := initial_laurent_order_eq Y Z I eZ r hr hcodim g ω NZ hNZ
    ℓY hℓY hiY ℓYt hℓYt hiYt db grading 𝒜 F hstruct gKir hKir hg
    AY hAY AYt hAYt LY φY eY hφY hunitY jY hjY hdegreeY
    LYt φYt eYt hφYt hunitYt jYt hjYt hdegreeYt
    AZ hAZ LZ φZ eC hφZ hunitZ jZ hjZ hdZ D hinit j
    lamJ hlam_eq
    ((coneBulkZeroRestriction (blowupTargetCompletion (K := ℂ) ℂ Y.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) g ω db).2.2.2)
      ((((fun {A B : AlgCat ℂ} (i : A ≅ B) => (i.toAlgEquiv : A ≃ₐ[ℂ] B))
        (eqToIso (blowupTargetCompletion_eq (K := ℂ) ℂ Y.over I r hr hcodim
          (standardProjectiveLineScalingAction Base) g ω ℓY hℓY ℓYt hℓYt db))))
        ((D.2.1 j).1.1 0)))
    rfl hρ_grad hρ_zfree
  have hlamcoeff := hpair.1
  have hρ_eq := hpair.2
  have hstep := ramificationStep_mul_fourierExponent r N hr hN hdiv
  have hcoeff0 := novikovOriginCoeff_of_zeroRestriction_eq_neg_mul_single
    (data := (blowupTargetCompletion (K := ℂ) ℂ Y.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) g ω db).2.2.2)
    (lc := fun k => (blowupLaurent ℂ (r : ℤ)).2.2.2.2.1.2.2 0 k)
    (m₀ := N / ramificationIndex (r : ℤ) (Int.ofNat_le.mpr hr)) hstep.1
    (embed := ((AddMonoidHom.inl _ (Fin 3 → ℤ)).comp
      (effectiveNumericalCurveClasses Y.over.hom).subtype :
      ↥(effectiveNumericalCurveClasses Y.structureMap) →+
        ((oneCycleGroup Y.over.left ⧸
          (⨅ L : InvertibleSheaf Y.over.left, (oneCyclePairing Y.over.hom L).ker)) ×
            (Fin 3 → ℤ))))
    (energy := energyOnEffectiveNumericalClasses Y.structureMap AY)
    (hb := hb) (heven := heven)
    (x := ((((fun {A B : AlgCat ℂ} (i : A ≅ B) => (i.toAlgEquiv : A ≃ₐ[ℂ] B))
      (eqToIso (blowupTargetCompletion_eq (K := ℂ) ℂ Y.over I r hr hcodim
        (standardProjectiveLineScalingAction Base) g ω ℓY hℓY ℓYt hℓYt db))))
      ((D.2.1 j).1.1 0)))
    (s := s0) hnov
    (r := r) (lam := lamJ)
    (k := -((((ramificationIndex (r : ℤ) (Int.ofNat_le.mpr hr) : ℕ) : ℤ)) /
      ((r : ℤ) - 1)))
    (c₀ := lambdaPhase r j.val) hlamcoeff hρ_eq
  have hc := hcoeff0
  rw [hstep.2] at hc
  exact hc

end
end HodgeAtoms
