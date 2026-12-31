module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.base_map_injective.base_submersion.coefficient_landing.novikov_image
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_descent.comparison_at_maps
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.anticanonical_class.curve_degree_additive.effective_cartier_divisor_invertible_sheaf
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.translated_coefficient_map_public.IsTranslatedEulerCoefficientMap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_fixed_decomposition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.connection_clause
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.degree_two_clause
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_clause
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.curve_energy_and_cone_filtrations
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.parameter_laurent_support
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.xy_free_clause
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.source_map_injective.proper_pushforward_effective
public import Hironaka.Scheme.BlowUp.BlowUpAlong
public import Mathlib.AlgebraicGeometry.Morphisms.WeaklyEtale
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Normal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.v1

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_descent.comparison_from_maps.initial_continuation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_descent.comparison_from_maps.block_identity

public section
open Polynomial

open AlgebraicGeometry AlgebraicTopology CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped DirectSum TensorProduct Classical MonObj AlgebraicGeometry BigOperators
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

local notation "Acoef[" X "," I "," r "," hr "," hc "," g "," ω "," l "," hl "," lt "," hlt "," d "]" =>
  (blowupCoefficientRings (K := ℂ) ℂ (X).over I r hr hc
    (standardProjectiveLineScalingAction Base) g ω l hl lt hlt d).2.2.2.1

local notation "Blowup[" X "," I "," r "," hr "," hc "]" => smoothCenterBlowupVariety X I r hr hc

-- The family consists of the blowup, the base, and the center, in that order.
local notation "Varieties[" X "," Z "," I "," r "," hr "," hc "]" =>
  (fun w : Fin 3 => if w = 0 then Blowup[X,I,r,hr,hc] else if w = 1 then X else Z)

local notation "BettiQ[" W "]" =>
  (⨁ n : ℕ, Singular.Cohomology ℚ (TopCat.of (ComplexPoint (W).over)) n)

local notation "Effective[" X "]" => ↥(effectiveNumericalCurveClasses (X).structureMap)

local notation "NovikovLaurent[" X "," L "]" =>
  TauCeti.NovikovSeries (LaurentSeries ℂ) Effective[X]
    (energyOnEffectiveNumericalClasses (X).structureMap L)

local notation "EulerRings[" X "," L "," hL "," s "," m "," hms "," hdeg "]" =>
  (let d := TopologicalSpace.dim (X).scheme
   letI : IsProper ((X).over.left ↘ Base) := AlgebraicGeometry.IsProjective.isProper (f := (X).structureMap)
   letI : SmoothOfRelativeDimension d ((X).over.left ↘ Base) :=
     show SmoothOfRelativeDimension d (X).structureMap from inferInstance
   coefficientRings (F := ℂ) (X).over.left d L hL ℂ m s hms
     (fun i => (hdeg i.1 i.2).choose) (fun i => (hdeg i.1 i.2).choose_spec.1))

local notation "Novikov[" X "," L "," s "," m "]" =>
  TauCeti.NovikovSeries (MvPowerSeries (Option {i : Fin (s + 1) // m < i.val}) ℂ)
    Effective[X] (energyOnEffectiveNumericalClasses (X).structureMap L)

local notation "Hℂ[" W "]" =>
  (⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint (W).over)) n)

attribute [local irreducible] scalarFirstEulerOperator transportedHodgeSpaces baseChangeCharpoly
attribute [local irreducible] hodgeClassSpaces complexPointULiftToBetti
attribute [local irreducible] energyOnEffectiveNumericalClasses


set_option cleanup.letToHave false in
/-- Feed the characteristic polynomials of the two block factorizations to the continuation,
leaving its initial-resultant part. -/
theorem comparisonMapsEulerStep
    (Y Z : SmoothProjectiveComplexVariety)
    [ConnectedSpace Y.scheme] [ConnectedSpace Z.scheme]
    (I : Y.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ Y.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))

    (A : ∀ w, InvertibleSheaf (Varieties[Y,Z,I,r,hr,hcodim] w).scheme)
    (hA : ∀ w, IsAmple (Varieties[Y,Z,I,r,hr,hcodim] w).scheme (A w))
    (L : Fin 3 → ℕ) (φQ : ∀ w, Module.Basis (Fin (L w + 1)) ℚ BettiQ[Varieties[Y,Z,I,r,hr,hcodim] w])
    (eZ : Z.over ≅ Over.mk (I.subschemeι ≫ Y.over.hom))
    (s m : Fin 3 → ℕ) (hms : ∀ w, m w ≤ s w)
    (deg : ∀ w, Fin (s w + 1) → ℕ)
    (hdeg2 : ∀ w (i : Fin (s w + 1)), 1 ≤ i.val → i.val ≤ m w → deg w i = 2)
    (hdeg : ∀ w (i : Fin (s w + 1)), m w < i.val → ∃ k : ℕ, 2 ≤ k ∧ deg w i = 2 * k)
    (φ : ∀ w, Module.Basis (Fin (s w + 1)) ℂ (hodgeClassSpaces (Varieties[Y,Z,I,r,hr,hcodim] w)).1.1)
    (hφ : ∀ w j, ∃ (p : ℕ)
        (u : HodgeStructure.Pure.hodgeClasses p (pureHodgeStructureDegree (Varieties[Y,Z,I,r,hr,hcodim] w) p)),
        deg w j = 2 * p ∧
          (φ w j).val = DirectSum.of _ (2 * p)
            ((complexCoefficients (Varieties[Y,Z,I,r,hr,hcodim] w).analyticPoint (2 * p)).1.1 u))
    (hunit : ∀ w, (φ w 0).val = DirectSum.of _ 0
        (((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) 0).mapIso
          (singularCochainULiftIso ℂ (TopCat.of (Varieties[Y,Z,I,r,hr,hcodim] w).analyticPoint)).1).inv.hom
            (TopCat.singularCohomologyZeroOne (k := ℂ) (TopCat.of (Varieties[Y,Z,I,r,hr,hcodim] w).analyticPoint))))
    (ψt :
      let W := Varieties[Y,Z,I,r,hr,hcodim]
      let rings (w : Fin 3) := EulerRings[W w,A w,hA w,s w,m w,hms w,hdeg w]
      (rings 0).finiteHomogeneous →+* MvPowerSeries (Fin (s 0 + 1)) NovikovLaurent[Y,A 1])
    (ψy : (EulerRings[Y,A 1,hA 1,s 1,m 1,hms 1,hdeg 1]).polynomial
    →+* MvPowerSeries (Fin (s 0 + 1)) NovikovLaurent[Y,A 1])
    (ψz : Fin (r - 1) → (EulerRings[Z,A 2,hA 2,s 2,m 2,hms 2,hdeg 2]).polynomial
    →+* MvPowerSeries (Fin (s 0 + 1)) NovikovLaurent[Y,A 1])
    (hInjectiveT : Function.Injective ψt) (hInjectiveY : Function.Injective ψy)
    (hSim :
      let comparison := fun weightTwo => HodgeEulerBlockFactorization (_eZ := eZ) (weightTwo := weightTwo)
        (Y := Y) (Z := Z) (I := I) (r := r) (hr := hr) (hcodim := hcodim)
        (A := A) (hA := hA) (L := L) (φQ := φQ)
        (s := s) (m := m) (hms := hms) (φ := φ) (deg := deg)
        (hφ := hφ) (hunit := hunit) (hdeg2 := hdeg2) (hdeg := hdeg)
        (ψt := ψt) (ψy := ψy) (ψz := ψz)
      comparison false ∧ comparison true)
    {P : Prop}
    (consume :
      let W := Varieties[Y,Z,I,r,hr,hcodim]
      let rings (w : Fin 3) := EulerRings[W w,A w,hA w,s w,m w,hms w,hdeg w]
      BlowupEulerComparisonAtMaps Y Z I r hr hcodim A hA L φQ
        s m hms φ deg hφ hunit hdeg2 hdeg P ψt
        (ψy.comp (Subring.inclusion (rings 1).finiteHomogeneous_le_polynomial))
        (fun j => (ψz j).comp (Subring.inclusion (rings 2).finiteHomogeneous_le_polynomial))
) :
    let W := Varieties[Y,Z,I,r,hr,hcodim]
    let rings (w : Fin 3) := EulerRings[W w,A w,hA w,s w,m w,hms w,hdeg w]
    BlowupComparisonInitialContinuation Y Z I r hr hcodim A hA L φQ
      s m hms φ deg hφ hunit hdeg2 hdeg P
      (ψy.comp (Subring.inclusion (rings 1).finiteHomogeneous_le_polynomial))
      (fun j => (ψz j).comp (Subring.inclusion (rings 2).finiteHomogeneous_le_polynomial)) := by
  classical
  intro W rings
  let e (w : Fin 3) := (quantumPoincareBasis (W w) (φQ w)).1
  let (w : Fin 3) : FiniteDimensional ℂ Hℂ[W w] := Module.Finite.of_basis (e w)
  let eU (w : Fin 3) := (e w).map (complexPointULiftToBetti (W w).over).symm
  let (w : Fin 3) := Module.Finite.of_basis (eU w)
  let (w : Fin 3) : FiniteDimensional ℂ (hodgeClassSpaces (W w)).1.2 :=
    FiniteDimensional.finiteDimensional_submodule _
  refine Exists.elim (comparisonMapsBlockIdentity Y Z I r hr hcodim A hA L φQ eZ s m hms
    deg hdeg2 hdeg φ hφ hunit ψt ψy ψz false hSim.1 (fun w => Fin (s w + 1)) (fun w => φ w))
    (fun MF hF => ?_)
  refine Exists.elim (comparisonMapsBlockIdentity Y Z I r hr hcodim A hA L φQ eZ s m hms
    deg hdeg2 hdeg φ hφ hunit ψt ψy ψz true hSim.2
    (fun w => Fin (Module.finrank ℂ (hodgeClassSpaces (W w)).1.2))
    (fun w => Module.finBasis ℂ _)) (fun MG hG => ?_)
  have hFacts := hF.2 (fun w => (MF w).charpoly) (fun _ => rfl)
  have hGacts := hG.2 (fun w => (MG w).charpoly) (fun _ => rfl)
  exact fun gInit fInit hg hf hres => consume hInjectiveT
    (hInjectiveY.comp (Subring.inclusion_injective _))
    (fun w => (MF w).charpoly) (fun w => (MG w).charpoly)
    (fun w => (hF.1 w).2) (fun w => (hG.1 w).2)
    hFacts.1 hGacts.1 hFacts.2 hGacts.2
    gInit fInit hg hf hres

end

end HodgeAtoms
