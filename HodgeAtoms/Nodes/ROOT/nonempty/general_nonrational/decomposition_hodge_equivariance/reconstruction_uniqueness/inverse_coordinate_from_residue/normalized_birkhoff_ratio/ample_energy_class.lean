module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.reconstruction_input_series
public import HodgeAtoms.Nodes.«def».iritani.descendant_power_series_evaluation
public import HodgeAtoms.Nodes.«def».iritani.coordinate_inverse
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_connection_data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring.ample_curve_energy_public.AmpleRealDivisorClass
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring.ample_curve_energy_public.AmpleRealDivisorClass.api
import HodgeAtoms.Nodes.def.iritani.master_degree_two_character.line_bundle_chern_pairing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.weight_one_chern_class.complex_integral_class
public noncomputable section

open TauCeti.AlgebraicGeometry.Chow (cyclesOfDimension cycleClass mem_cyclesOfDimension_iff mem_pointsOfDimension)
open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory CategoryTheory.Limits
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module (numericalPairing)
open scoped MonObj DirectSum BigOperators Classical AlgebraicGeometry ContDiff Manifold TensorProduct
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Torus" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "C[" X "," I "]" => masterBlowupCentre X I
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "W[" X "," I "]" => masterBlowup X I
local notation "N₁[" X "]" => oneCycleGroup (X).left ⧸
  (⨅ L : InvertibleSheaf (X).left, (oneCyclePairing (X).hom L).ker)
local notation "Hℂ" => fun (B : TopCat) (q : ℕ) =>
  B.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q
local notation "unitClass" => fun (B : TopCat) =>
  (B.singularCochainComplex (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ)).homologyπ 0
    (B.constSingularCocycle ℂ (𝟙 _))

local notation "Idx(" a "," b "," r ")" => (Σ q, a q) ⊕ (Σ q, Fin (r - 1) × b q)
local notation "𝒮(" p "," e "," A ")" => TauCeti.NovikovSeries
  (TauCeti.SuperMvPowerSeries p (AlgHom.id A A)) _ e

/-- The energy of curve classes for an ample real divisor class is the pairing with a complex
cohomology class of degree two. -/
theorem ampleCurveEnergy_exists_class
    (X : SmoothProjectiveComplexVariety) (ampleX : AmpleRealDivisorClass X.scheme) :
    letI : AlgebraicGeometry.IsIntegral X.over.left := X.isIntegral
    letI : IsLocallyNoetherian X.over.left := inferInstanceAs (IsLocallyNoetherian X.scheme)
    letI : IsProjective X.over.hom := X.projective
    letI : LocallyOfFiniteType (X.over.left ↘ Spec (CommRingCat.of ℂ)) :=
      inferInstanceAs (LocallyOfFiniteType X.structureMap)
    letI : SecondCountableTopology (ComplexPoint X.over) := ComplexPoint.secondCountableTopology X.over
    let chow := (cycleClass (X := X.over.left) (k := 1)).comp
      (AddSubgroup.inclusion (show oneCycleGroup X.over.left ≤ cyclesOfDimension X.over.left 1 from
        fun _ hZ => mem_cyclesOfDimension_iff.mpr
          (fun x hx => mem_pointsOfDimension.mpr ⟨1, hZ x hx, rfl⟩)))
    let rationalize := (TensorProduct.mk ℤ ℚ _ 1).toAddMonoidHom
    let cl := (projectiveCycleClass X.over 1).toAddMonoidHom.comp (rationalize.comp chow)
    let mk := QuotientAddGroup.mk' (⨅ L, (oneCyclePairing X.over.hom L).ker)
    ∃ ξ : Hℂ (TopCat.of (ComplexPoint X.over)) 2,
    ∀ β, ((ampleCurveEnergy X.structureMap ampleX (mk β) : ℝ) : ℂ) =
      mixedKroneckerPairing ℂ (TopCat.of (ComplexPoint X.over)) 2 ξ (cl β) := by
  intro chow rationalize cl mk
  let baseDim := TopologicalSpace.dim X.over.left
  haveI : SmoothOfRelativeDimension baseDim X.over.hom :=
    inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim X.over.left) X.over.hom)
  haveI : IsLocallyNoetherian X.over.left := inferInstanceAs (IsLocallyNoetherian X.scheme)
  haveI : LocallyOfFiniteType (X.over.left ↘ Spec (CommRingCat.of ℂ)) :=
    inferInstanceAs (LocallyOfFiniteType X.structureMap)
  haveI : SecondCountableTopology (ComplexPoint X.over) := ComplexPoint.secondCountableTopology X.over
  haveI : T2Space (ComplexPoint X.over) := IsProjective.complexPoint_t2Space
  have hchoose :
      ∀ (ξ : (TopCat.of (ComplexPoint X.over)).singularCohomology
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2)
        (Z : oneCycleGroup X.over.left),
      Classical.choose (numericalPairing X.over baseDim).2 ξ (mk Z) =
        mixedKroneckerPairing ℂ (TopCat.of (ComplexPoint X.over)) 2 ξ (cl Z) :=
    fun ξ Z => (Classical.choose_spec (numericalPairing X.over baseDim).2).1 ξ Z
  have hdeg : ∀ (L : TauCeti.AlgebraicGeometry.InvertibleSheaf X.over.left)
      (Z : oneCycleGroup X.over.left),
      Classical.choose (numericalPairing X.over baseDim).2
          (complexIntegralClass (TopCat.of (ComplexPoint X.over)) 2
            (algebraicLineBundleFirstChernClass X.over baseDim L)) (mk Z) =
        ((degreeOnNumericalQuotient X.over.hom L (mk Z) : ℤ) : ℂ) :=
    fun L Z => numericalPairing_complexIntegral_chern X.over baseDim baseDim L (mk Z)
  refine ⟨∑ i : Fin ampleX.count,
      ((ampleX.coefficient i : ℝ) : ℂ) •
        complexIntegralClass (TopCat.of (ComplexPoint X.over)) 2
          (algebraicLineBundleFirstChernClass X.over baseDim (ampleX.lineBundle i)), ?_⟩
  intro β
  have hpair :
      mixedKroneckerPairing ℂ (TopCat.of (ComplexPoint X.over)) 2
          (∑ i : Fin ampleX.count,
            ((ampleX.coefficient i : ℝ) : ℂ) •
              complexIntegralClass (TopCat.of (ComplexPoint X.over)) 2
                (algebraicLineBundleFirstChernClass X.over baseDim (ampleX.lineBundle i)))
          (cl β) =
        ∑ i : Fin ampleX.count,
          ((ampleX.coefficient i : ℝ) : ℂ) *
            ((degreeOnNumericalQuotient X.over.hom (ampleX.lineBundle i) (mk β) : ℤ) : ℂ) := by
    rw [map_sum]
    simp only [LinearMap.sum_apply, map_smul]
    apply Finset.sum_congr rfl
    intro i _
    change ((ampleX.coefficient i : ℝ) : ℂ) •
      ((mixedKroneckerPairing ℂ (TopCat.of (ComplexPoint X.over)) 2
        (complexIntegralClass (TopCat.of (ComplexPoint X.over)) 2
          (algebraicLineBundleFirstChernClass X.over baseDim (ampleX.lineBundle i)))) (cl β)) = _
    rw [smul_eq_mul, ← hchoose _ β, hdeg]
  rw [hpair, ampleCurveEnergy_apply X.structureMap ampleX (mk β)]
  show ((∑ i : Fin ampleX.count, ampleX.coefficient i *
      ((degreeOnNumericalQuotient X.over.hom (ampleX.lineBundle i) (mk β) : ℤ) : ℝ) : ℝ) : ℂ) =
    ∑ i : Fin ampleX.count,
      ((ampleX.coefficient i : ℝ) : ℂ) *
        ((degreeOnNumericalQuotient X.over.hom (ampleX.lineBundle i) (mk β) : ℤ) : ℂ)
  push_cast
  rfl

end HodgeAtoms
