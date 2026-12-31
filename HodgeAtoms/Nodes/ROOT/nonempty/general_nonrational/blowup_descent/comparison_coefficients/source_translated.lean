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
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_descent.comparison_coefficients.divisor_pairing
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

local notation "Effective[" X "]" => ↥(effectiveNumericalCurveClasses (X).structureMap)

set_option cleanup.letToHave false in
/-- PIECE 6 -/
theorem blowupSource_translated
    (Y Z : SmoothProjectiveComplexVariety)
    [ConnectedSpace Z.scheme]
    (I : Y.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ Y.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (eZ : Z.over ≅ Over.mk (I.subschemeι ≫ Y.over.hom))
    (n : ℕ) (hn : SmoothOfRelativeDimension n Y.over.hom)
    (hnZ : SmoothOfRelativeDimension (n - r) (I.subschemeι ≫ Y.over.hom)) (hrn : r ≤ n)
    (AY : InvertibleSheaf Y.scheme) (hAY : IsAmple Y.scheme AY)
    (A0 : InvertibleSheaf (Blowup[Y,I,r,hr,hcodim]).scheme)
    (hA0 : IsAmple (Blowup[Y,I,r,hr,hcodim]).scheme A0)
    (m s : ℕ) (hms : m ≤ s)
    (k : {i : Fin (s + 1) // m < i.val} → ℕ) (hk : ∀ i, 2 ≤ k i)
    (N : ℕ) (hN : 0 < N) (hdiv : (if Even r then r - 1 else 2 * (r - 1)) ∣ N)
    (ξ : Fin m → (TopCat.of (ComplexPoint (Blowup[Y,I,r,hr,hcodim]).over)).singularCohomology
      (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 2) :
    letI : LocallyOfFiniteType ((Blowup[Y,I,r,hr,hcodim]).over.left ↘ Base) :=
      show LocallyOfFiniteType (Blowup[Y,I,r,hr,hcodim]).structureMap from inferInstance
    letI : IsLocallyNoetherian (Blowup[Y,I,r,hr,hcodim]).over.left :=
      LocallyOfFiniteType.isLocallyNoetherian (Blowup[Y,I,r,hr,hcodim]).over.hom
    letI : IsProper ((Blowup[Y,I,r,hr,hcodim]).over.left ↘ Base) :=
      IsProjective.isProper (f := (Blowup[Y,I,r,hr,hcodim]).structureMap)
    letI : SmoothOfRelativeDimension (TopologicalSpace.dim (Blowup[Y,I,r,hr,hcodim]).over.left)
        ((Blowup[Y,I,r,hr,hcodim]).over.left ↘ Base) := by
      change SmoothOfRelativeDimension (TopologicalSpace.dim (Blowup[Y,I,r,hr,hcodim]).scheme)
        (Blowup[Y,I,r,hr,hcodim]).structureMap
      infer_instance
    let T := TopCat.of (ComplexPoint (Blowup[Y,I,r,hr,hcodim]).over)
    let chow := (cycleClass (X := (Blowup[Y,I,r,hr,hcodim]).scheme) (k := 1)).comp
      (AddSubgroup.inclusion (show oneCycleGroup (Blowup[Y,I,r,hr,hcodim]).scheme ≤
        cyclesOfDimension (Blowup[Y,I,r,hr,hcodim]).scheme 1 from
        fun _ h => mem_cyclesOfDimension_iff.mpr
          (fun x hx => mem_pointsOfDimension.mpr ⟨1, h x hx, rfl⟩)))
    let cycle : oneCycleGroup (Blowup[Y,I,r,hr,hcodim]).scheme →+
        Singular.Homology ℚ T 2 :=
      (projectiveCycleClass (Blowup[Y,I,r,hr,hcodim]).over 1).toAddMonoidHom.comp
        ((TensorProduct.mk ℤ ℚ _ 1).toAddMonoidHom.comp chow)
    let energyY := energyOnEffectiveNumericalClasses Y.structureMap AY
    let B := TauCeti.NovikovSeries (LaurentSeries ℂ) Effective[Y] energyY
    letI : CommRing B := TauCeti.NovikovSeries.instCommRing
    let S := MvPowerSeries (Fin (s + 1)) B
    letI : CommRing S := MvPowerSeries.instCommRing
    let divIdx (i : Fin m) : Fin (s + 1) :=
      ⟨i.val + 1, Nat.succ_lt_succ (i.isLt.trans_le hms)⟩
    let bulkIdx : Option {j : Fin (s + 1) // m < j.val} → Fin (s + 1) :=
      Option.elim' 0 Subtype.val
    let qt : Fin (s + 1) → S := MvPowerSeries.X
    letI : IsProper I.blowUpπ :=
      letI := LocallyOfFiniteType.isLocallyNoetherian Y.structureMap
      Scheme.IdealSheafData.blowUp.isProper_π I
    let blowupIso := eqToIso (smoothCenterBlowupVariety_over Y I r hr hcodim)
    let p : Blowup[Y,I,r,hr,hcodim].scheme ⟶ Y.scheme := blowupIso.hom.left ≫ I.blowUpπ
    let hp : p ≫ Y.structureMap = Blowup[Y,I,r,hr,hcodim].structureMap :=
      (Category.assoc _ _ _).trans (Over.w blowupIso.hom)
    letI : IsProper p := show IsProper (blowupIso.hom.left ≫ I.blowUpπ) from inferInstance
    let pushRaw := properNumericalCurvePushforward p hp
    let pushT : Effective[Blowup[Y,I,r,hr,hcodim]] →+ Effective[Y] := AddMonoidHom.codRestrict
      (pushRaw.comp (effectiveNumericalCurveClasses Blowup[Y,I,r,hr,hcodim].structureMap).subtype) _
      (fun β => SourceMapInjective.properPushforward_mem_effective p hp β.2)
    let exceptional := I.exceptionalDivisor
    let hExceptional : exceptional.IsEffectiveCartierIdeal :=
      (Scheme.IdealSheafData.isEffectiveCartier_iff_isInvertible exceptional).mpr
        (Scheme.IdealSheafData.blowUp.isInvertible_comap_π I)
    let OExceptional :=
      «ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.anticanonical_class.curve_degree_additive.effective_cartier_divisor_invertible_sheaf»
        exceptional hExceptional
    let comparisonPush := properNumericalCurvePushforward
      (v := Blowup[Y,I,r,hr,hcodim].structureMap) (w := I.blowUpπ ≫ Y.structureMap)
      blowupIso.hom.left (Over.w blowupIso.hom)
    let degreeT : Effective[Blowup[Y,I,r,hr,hcodim]] →+ ℤ :=
      (degreeOnNumericalQuotient (I.blowUpπ ≫ Y.structureMap) OExceptional).comp
        (comparisonPush.comp (effectiveNumericalCurveClasses Blowup[Y,I,r,hr,hcodim].structureMap).subtype)
    ∃ (pairing : Fin m → Effective[Blowup[Y,I,r,hr,hcodim]] →+ ℂ)
      (ψ : (coefficientRings (F := ℂ) (Blowup[Y,I,r,hr,hcodim]).over.left
        (TopologicalSpace.dim (Blowup[Y,I,r,hr,hcodim]).over.left)
        A0 hA0 ℂ m s hms k hk).finiteHomogeneous →+* MvPowerSeries (Fin (s + 1)) B),
      (∀ (i : Fin m) (β : Effective[Blowup[Y,I,r,hr,hcodim]])
          (u : oneCycleGroup (Blowup[Y,I,r,hr,hcodim]).scheme),
        QuotientAddGroup.mk u = β.1 →
          pairing i β =
            mixedKroneckerPairing ℂ T 2 (rationalToComplexCohomology T 2 (ξ i)) (cycle u)) ∧
      Function.Injective ψ ∧
      IsTranslatedEulerCoefficientMap
        (energyOnEffectiveNumericalClasses (Blowup[Y,I,r,hr,hcodim]).structureMap A0)
        energyY
        (coefficientRings (F := ℂ) (Blowup[Y,I,r,hr,hcodim]).over.left
          (TopologicalSpace.dim (Blowup[Y,I,r,hr,hcodim]).over.left)
          A0 hA0 ℂ m s hms k hk).finiteHomogeneous
        pushT ((N : ℕ) • degreeT) pairing
        (qt ∘ bulkIdx) (qt ∘ divIdx) 0 ψ := by
  classical
  letI : SmoothOfRelativeDimension n Y.over.hom := hn
  letI : SmoothOfRelativeDimension n Y.structureMap := hn
  letI : SmoothOfRelativeDimension (n - r) (I.subschemeι ≫ Y.over.hom) := hnZ
  letI : Smooth (I.subschemeι ≫ Y.structureMap) := by
    change Smooth (I.subschemeι ≫ Y.over.hom)
    infer_instance
  letI : SmoothOfRelativeDimension (n - r) (I.subschemeι ≫ Y.structureMap) := by
    change SmoothOfRelativeDimension (n - r) (I.subschemeι ≫ Y.over.hom)
    exact hnZ
  letI : ConnectedSpace I.subscheme :=
    Stacks.AlgebraicGeometry.connectedSpace_of_iso (asIso eZ.hom.left)
  let hZ : SmoothConnectedClosedSubvariety Y.structureMap I.subschemeι
      (I.subschemeι ≫ Y.structureMap) :=
    SmoothConnectedClosedSubvariety.of_isClosedImmersion rfl
  letI : LocallyOfFiniteType ((Blowup[Y,I,r,hr,hcodim]).over.left ↘ Base) :=
    show LocallyOfFiniteType (Blowup[Y,I,r,hr,hcodim]).structureMap from inferInstance
  letI : IsLocallyNoetherian (Blowup[Y,I,r,hr,hcodim]).over.left :=
    LocallyOfFiniteType.isLocallyNoetherian (Blowup[Y,I,r,hr,hcodim]).over.hom
  letI : IsProper ((Blowup[Y,I,r,hr,hcodim]).over.left ↘ Base) :=
    IsProjective.isProper (f := (Blowup[Y,I,r,hr,hcodim]).structureMap)
  letI : SmoothOfRelativeDimension (TopologicalSpace.dim (Blowup[Y,I,r,hr,hcodim]).over.left)
      ((Blowup[Y,I,r,hr,hcodim]).over.left ↘ Base) := by
    change SmoothOfRelativeDimension (TopologicalSpace.dim (Blowup[Y,I,r,hr,hcodim]).scheme)
      (Blowup[Y,I,r,hr,hcodim]).structureMap
    infer_instance
  intro T chow cycle energyY B S divIdx bulkIdx qt blowupIso p hp pushRaw pushT exceptional hExceptional
    OExceptional comparisonPush degreeT
  obtain ⟨pairingT, hpairT⟩ := exists_divisorPairing Blowup[Y,I,r,hr,hcodim]
    (fun i => rationalToComplexCohomology T 2 (ξ i))
  letI : SecondCountableTopology (ComplexPoint (Blowup[Y,I,r,hr,hcodim]).over) :=
    ComplexPoint.secondCountableTopology (Blowup[Y,I,r,hr,hcodim]).over
  obtain ⟨ψt, hInjectiveT, hSourceT⟩ :=
    exists_blowupSourceCoefficientMap Y n r I hZ hr hrn
      (Blowup[Y,I,r,hr,hcodim]).over (smoothCenterBlowupVariety_over Y I r hr hcodim)
      AY hAY A0 hA0 m s hms k hk N hN hdiv ξ pairingT hpairT
  refine ⟨pairingT, ψt, hpairT, hInjectiveT, hSourceT⟩

end

end HodgeAtoms
