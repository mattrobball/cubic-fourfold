module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.base_map_injective.base_submersion.coefficient_landing.novikov_image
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
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.base_map_injective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.actual_ample_energy_on_effective_numerical_classes.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.bounded_degree_finiteness
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.blowup_source_coefficient_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.translated_coefficient_map
import HodgeAtoms.Nodes.Concepts.SmoothConnectedClosedSubvariety.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing
import Other.AlgebraicGeometry.ComplexPoint.ProjectiveSecondCountable
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff
import Other.AlgebraicGeometry.ComplexPoint.SmoothConnected
import Hironaka.Scheme.FiniteType
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.SpecializationInjective.GaloisGenericFibreDescent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_descent.comparison_coefficients.coefficient_ring_dim
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_descent.comparison_coefficients.translated_family
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_descent.comparison_coefficients.divisor_pairing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_descent.comparison_coefficients.novikov_index
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_descent.comparison_coefficients.center_translated
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_descent.comparison_coefficients.source_translated
public import Hironaka.Algebra.Local.PowerSeriesRegular
public import Hironaka.Scheme.BlowUp.BlowUpAlong
public import Mathlib.AlgebraicGeometry.Morphisms.WeaklyEtale
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Normal
public import Mathlib.RingTheory.PowerSeries.Ideal
public import Other.AlgebraicGeometry.ComplexPoint.ProjectiveConnected

public section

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

set_option cleanup.letToHave false in
/-- The actual translated substitutions and Novikov images for a fixed Iritani decomposition. -/
@[blueprint "blowup_euler_comparison_coefficients"]
theorem withBlowupEulerComparisonCoefficients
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
    (n : ℕ) (hn : SmoothOfRelativeDimension n Y.over.hom)
    (hnZ : SmoothOfRelativeDimension (n - r) (I.subschemeι ≫ Y.over.hom)) (hrn : r ≤ n)
    (eQ : ∀ w, Fin (L w + 1) → ℕ)
    (hQ : ∀ w i, ∃ a, φQ w i = DirectSum.of _ (eQ w i) a)
    (hunitQ : ∀ w, φQ w 0 = DirectSum.of _ 0
      (Singular.cohomologyUnitZero ℚ (TopCat.of (ComplexPoint (Varieties[Y,Z,I,r,hr,hcodim] w).over))))
    (H : ∀ w, Finset (Fin (L w + 1)))
    (hH : ∀ w, IsHodgeAdaptedBasis (Varieties[Y,Z,I,r,hr,hcodim] w) (φQ w) (H w))
    (s m : Fin 3 → ℕ) (hms : ∀ w, m w ≤ s w)
    (deg : ∀ w, Fin (s w + 1) → ℕ)
    (hdeg2 : ∀ w (i : Fin (s w + 1)), 1 ≤ i.val → i.val ≤ m w → deg w i = 2)
    (hdeg : ∀ w (i : Fin (s w + 1)), m w < i.val → ∃ k : ℕ, 2 ≤ k ∧ deg w i = 2 * k)
    (idx : ∀ w, Fin (s w + 1) ≃ H w)
    (hidx0 : ∀ w, (idx w 0).1 = 0)
    (hidxdeg : ∀ w i, eQ w (idx w i).1 = deg w i)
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
    (grading : ℤ × ZMod 2 → Submodule ℂ Acoef[Y,I,r,hr,hcodim,g,ω,ℓY,hℓY,ℓYt,hℓYt,db]) [GradedRing grading]
    [SupercommutativeAlgebra Acoef[Y,I,r,hr,hcodim,g,ω,ℓY,hℓY,ℓYt,hℓYt,db] grading]
    (𝒜 : ZMod 2 → Submodule ℂ Acoef[Y,I,r,hr,hcodim,g,ω,ℓY,hℓY,ℓYt,hℓYt,db]) [GradedAlgebra 𝒜]
    (F : ℕ → Ideal Acoef[Y,I,r,hr,hcodim,g,ω,ℓY,hℓY,ℓYt,hℓYt,db])
(hstruct : IsActualConeBulkStructure
        (blowupTargetCompletion (K := ℂ) ℂ Y.over I r hr hcodim
          (standardProjectiveLineScalingAction Base) g ω db).2.2.2
        (((fun {A B : AlgCat ℂ} (i : A ≅ B) => (i.toAlgEquiv : A ≃ₐ[ℂ] B)) (eqToIso (blowupTargetCompletion_eq (K := ℂ) ℂ Y.over I r hr hcodim
          (standardProjectiveLineScalingAction Base) g ω ℓY hℓY ℓYt hℓYt db))))
        grading 𝒜 F)
    (gKir : degenerationGeometry Y.over I
        ⟨Ttor, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (hKir : DegenerationHyperplaneClasses gKir)
    (hg : g = masterDegenerationGeometryStandard gKir)
    (jQ : ∀ w, Fin (L w + 1) → {i : ℕ // 0 < i})
    (hjQ : ∀ w, StrictMono (jQ w))
    (hjdeg : ∀ w i, db (jQ w i) = eQ w i)
    (τA : TopologicalSpace Acoef[Y,I,r,hr,hcodim,g,ω,ℓY,hℓY,ℓYt,hℓYt,db]) (z a : Acoef[Y,I,r,hr,hcodim,g,ω,ℓY,hℓY,ℓYt,hℓYt,db])
    (Q : (equivariantCurveLattice ℂ Y.over I r hr hcodim
        (standardProjectiveLineScalingAction Base) g).2.1.1 → Acoef[Y,I,r,hr,hcodim,g,ω,ℓY,hℓY,ℓYt,hℓYt,db])
    (b : {i : ℕ // 0 < i} → Acoef[Y,I,r,hr,hcodim,g,ω,ℓY,hℓY,ℓYt,hℓYt,db])
    (hpres : CenterLaurentOperatorsPresented Y Z I eZ r hr hcodim
        (standardProjectiveLineScalingAction Base) g ω NZ hNZ (A 2) (hA 2)
        (L 2) (φQ 2) (eQ 2) (hQ 2) (hunitQ 2) db (jQ 2) (hjQ 2).injective (hjdeg 2)
        ℓY hℓY ℓYt hℓYt τA z a Q b)
    (ops : @LaurentConeBulkOperators Acoef[Y,I,r,hr,hcodim,g,ω,ℓY,hℓY,ℓYt,hℓYt,db] _ _ τA _ _ db z a Q b)
    (hb : ∀ i, b i ∈ grading (2 - (db i : ℤ), (db i : ZMod 2)))
    (sYt : ParameterSubstitutionData Y Z I eZ r hr hcodim g ω NZ hNZ
        ℓY hℓY hiY ℓYt hℓYt hiYt db grading 𝒜 F
        (IsLaurentCoefficientMap.ofBlowup
          (X := Y) (I := I) (r := r) (hr := hr) (hcodim := hcodim) (g := g) (ω := ω)
          (ℓX := ℓY) (hℓX := hℓY) (hiX := hiY) (ℓXt := ℓYt) (hℓXt := hℓYt) (hiXt := hiYt)
          (d := db) (A 1) (hA 1) (A 0) (hA 0)
          (L 1) (φQ 1) (eQ 1) (hQ 1) (hunitQ 1) (jQ 1) (hjQ 1).injective (hjdeg 1)
          (L 0) (φQ 0) (eQ 0) (hQ 0) (hunitQ 0) (jQ 0) (hjQ 0).injective (hjdeg 0)))
    (hsYt : sYt.1.1 = fun i => b (jQ 0 i))
    (D : IritaniDecompositionData Y Z I eZ r hr hcodim g ω NZ hNZ ℓY hℓY hiY ℓYt hℓYt hiYt db
        grading 𝒜 F gKir hKir (A 1) (hA 1) (A 0) (hA 0)
        (L 1) (φQ 1) (eQ 1) (hQ 1) (hunitQ 1) (jQ 1) (hjQ 1).injective (hjdeg 1)
        (L 0) (φQ 0) (eQ 0) (hQ 0) (hunitQ 0) (jQ 0) (hjQ 0).injective (hjdeg 0)
        (A 2) (hA 2) (L 2) (φQ 2) (eQ 2) (hQ 2) (hunitQ 2) (jQ 2) (hjQ 2).injective (hjdeg 2) hg hstruct)
    (hConn : IritaniConnectionClause Y Z I eZ r hr hcodim g ω NZ hNZ ℓY hℓY hiY ℓYt hℓYt hiYt db
        grading 𝒜 F gKir hKir (A 1) (hA 1) (A 0) (hA 0)
        (L 1) (φQ 1) (eQ 1) (hQ 1) (hunitQ 1) (jQ 1) (hjQ 1).injective (hjdeg 1)
        (L 0) (φQ 0) (eQ 0) (hQ 0) (hunitQ 0) (jQ 0) (hjQ 0).injective (hjdeg 0)
        (A 2) (hA 2) (L 2) (φQ 2) (eQ 2) (hQ 2) (hunitQ 2) (jQ 2) (hjQ 2).injective (hjdeg 2)
        τA z a Q b hpres ops hb sYt hg hstruct D)
    (hXY : IritaniXYFreeClause Y Z I eZ r hr hcodim g ω NZ hNZ ℓY hℓY hiY ℓYt hℓYt hiYt db
        grading 𝒜 F gKir hKir (A 1) (hA 1) (A 0) (hA 0)
        (L 1) (φQ 1) (eQ 1) (hQ 1) (hunitQ 1) (jQ 1) (hjQ 1).injective (hjdeg 1)
        (L 0) (φQ 0) (eQ 0) (hQ 0) (hunitQ 0) (jQ 0) (hjQ 0).injective (hjdeg 0)
        (A 2) (hA 2) (L 2) (φQ 2) (eQ 2) (hQ 2) (hunitQ 2) (jQ 2) (hjQ 2).injective (hjdeg 2)
        τA z a Q b hpres ops hg hstruct D)
    (hEquiv : IritaniHodgeEquivariance Y Z I eZ r hr hcodim g ω NZ hNZ ℓY hℓY hiY ℓYt hℓYt hiYt db
        grading 𝒜 F gKir hKir (A 1) (hA 1) (A 0) (hA 0)
        (L 1) (φQ 1) (eQ 1) (hQ 1) (hunitQ 1) (jQ 1) (hjQ 1).injective (hjdeg 1)
        (L 0) (φQ 0) (eQ 0) (hQ 0) (hunitQ 0) (jQ 0) (hjQ 0).injective (hjdeg 0)
        (A 2) (hA 2) (L 2) (φQ 2) (eQ 2) (hQ 2) (hunitQ 2) (jQ 2) (hjQ 2).injective (hjdeg 2)
        τA z a Q b ops n hn hnZ hrn hg hstruct D)
    (σ₀ : Acoef[Y,I,r,hr,hcodim,g,ω,ℓY,hℓY,ℓYt,hℓYt,db] →ₐ[ℂ] Acoef[Y,I,r,hr,hcodim,g,ω,ℓY,hℓY,ℓYt,hℓYt,db])
    (N : ℕ) (hN : 0 < N) (hdiv : (if Even r then r - 1 else 2 * (r - 1)) ∣ N)
    (hRam :
      letI := (blowupLaurent ℂ (r : ℤ)).2.1
      letI := (blowupLaurent ℂ (r : ℤ)).2.2.1
      let tc := blowupTargetCompletion (K := ℂ) ℂ Y.over I r hr hcodim
        (standardProjectiveLineScalingAction Base) g ω db
      IritaniParameterLaurentSupport r hr tc.2.2.2
        ((fun {A B : AlgCat ℂ} (i : A ≅ B) => (i.toAlgEquiv : A ≃ₐ[ℂ] B)) (eqToIso (blowupTargetCompletion_eq (K := ℂ) ℂ Y.over I r hr hcodim
          (standardProjectiveLineScalingAction Base) g ω ℓY hℓY ℓYt hℓYt db)))
        D.1.1.1 (fun j => (D.2.1 j).1.1))
    (hHom : IritaniHomogeneityClause Y Z I eZ r hr hcodim g ω NZ hNZ ℓY hℓY hiY ℓYt hℓYt hiYt db grading 𝒜 F gKir hKir (A 1) (hA 1) (A 0) (hA 0) (L 1) (φQ 1) (eQ 1) (hQ 1) (hunitQ 1) (jQ 1) (hjQ 1).injective (hjdeg 1)
        (L 0) (φQ 0) (eQ 0) (hQ 0) (hunitQ 0) (jQ 0) (hjQ 0).injective (hjdeg 0) (A 2) (hA 2) (L 2) (φQ 2) (eQ 2) (hQ 2) (hunitQ 2) (jQ 2) (hjQ 2).injective (hjdeg 2) hg hstruct D)
    (hFive : IritaniDegreeTwoClause Y Z I eZ r hr hcodim g ω NZ hNZ ℓY hℓY hiY ℓYt hℓYt hiYt db grading 𝒜 F gKir hKir (A 1) (hA 1) (A 0) (hA 0) (L 1) (φQ 1) (eQ 1) (hQ 1) (hunitQ 1) (jQ 1) (hjQ 1).injective (hjdeg 1)
        (L 0) (φQ 0) (eQ 0) (hQ 0) (hunitQ 0) (jQ 0) (hjQ 0).injective (hjdeg 0) (A 2) (hA 2) (L 2) (φQ 2) (eQ 2) (hQ 2) (hunitQ 2) (jQ 2) (hjQ 2).injective (hjdeg 2) hg hstruct D)
    (hInit : IritaniInitialClause Y Z I eZ r hr hcodim g ω NZ hNZ ℓY hℓY hiY ℓYt hℓYt hiYt db grading 𝒜 F gKir hKir (A 1) (hA 1) (A 0) (hA 0) (L 1) (φQ 1) (eQ 1) (hQ 1) (hunitQ 1) (jQ 1) (hjQ 1).injective (hjdeg 1)
        (L 0) (φQ 0) (eQ 0) (hQ 0) (hunitQ 0) (jQ 0) (hjQ 0).injective (hjdeg 0) (A 2) (hA 2) (L 2) (φQ 2) (eQ 2) (hQ 2) (hunitQ 2) (jQ 2) (hjQ 2).injective (hjdeg 2) hg hstruct D)
    (hJac : IritaniJacobianClause Y Z I eZ r hr hcodim g ω NZ hNZ ℓY hℓY hiY ℓYt hℓYt hiYt db grading 𝒜 F gKir hKir (A 1) (hA 1) (A 0) (hA 0) (L 1) (φQ 1) (eQ 1) (hQ 1) (hunitQ 1) (jQ 1) (hjQ 1).injective (hjdeg 1)
        (L 0) (φQ 0) (eQ 0) (hQ 0) (hunitQ 0) (jQ 0) (hjQ 0).injective (hjdeg 0) (A 2) (hA 2) (L 2) (φQ 2) (eQ 2) (hQ 2) (hunitQ 2) (jQ 2) (hjQ 2).injective (hjdeg 2) τA z a Q b hpres ops hg hstruct D)
    (hσ₀ : @IsBulkFreeSubstitution Acoef[Y,I,r,hr,hcodim,g,ω,ℓY,hℓY,ℓYt,hℓYt,db]
      _ _ τA _ _ db z a Q b ops σ₀ (fun k => if ∃ α ∉ H 0, jQ 0 α = k then 0 else b k))
    (hdivRam : ramificationIndex (r : ℤ) (by exact_mod_cast hr) ∣ N)
    {P : Prop} (consume : ∀
      (ψt :
        let W := Varieties[Y,Z,I,r,hr,hcodim]
        let rings (w : Fin 3) := EulerRings[W w,A w,hA w,s w,m w,hms w,hdeg w]
        (rings 0).finiteHomogeneous →+* MvPowerSeries (Fin (s 0 + 1)) NovikovLaurent[Y,A 1])
      (ψy : (EulerRings[Y,A 1,hA 1,s 1,m 1,hms 1,hdeg 1]).polynomial
      →+* MvPowerSeries (Fin (s 0 + 1)) NovikovLaurent[Y,A 1])
      (ψz : Fin (r - 1) → (EulerRings[Z,A 2,hA 2,s 2,m 2,hms 2,hdeg 2]).polynomial
      →+* MvPowerSeries (Fin (s 0 + 1)) NovikovLaurent[Y,A 1])
      (heven : ∀ i : Fin (s 0 + 1), Even (db (jQ 0 (idx 0 i).1)))
      (τ : Fin (s 1 + 1) → MvPowerSeries (Fin (s 0 + 1)) NovikovLaurent[Y,A 1])
      (ς : Fin (r - 1) → Fin (s 2 + 1) → MvPowerSeries (Fin (s 0 + 1)) NovikovLaurent[Y,A 1])
      (cy : Fin (m 1) → ℂ) (cz : Fin (r - 1) → Fin (m 2) → ℂ)
      (pairing : ∀ w, Fin (m w) → Effective[Varieties[Y,Z,I,r,hr,hcodim] w] →+ ℂ)
      (hInjectiveT : Function.Injective ψt) (hInjectiveY : Function.Injective ψy)
      (hPairing :
        let W := Varieties[Y,Z,I,r,hr,hcodim]
        let M (w : Fin 3) := ↥(effectiveNumericalCurveClasses (W w).structureMap)
        let divIdx (w : Fin 3) (i : Fin (m w)) : Fin (s w + 1) := ⟨i.val + 1, Nat.succ_lt_succ (i.isLt.trans_le (hms w))⟩
        let T (w : Fin 3) := TopCat.of (ComplexPoint (W w).over)
        let divisor (w : Fin 3) (i : Fin (m w)) := rationalToComplexCohomology (T w) 2
          ((cochainModelComparison ℚ (T w) 2).hom
            ((φQ w (idx w (divIdx w i)).1) 2))
        let cycle (w : Fin 3) : oneCycleGroup (W w).scheme →+ Singular.Homology ℚ (T w) 2 :=
          let chow := (cycleClass (X := (W w).scheme) (k := 1)).comp
            (AddSubgroup.inclusion (show oneCycleGroup (W w).scheme ≤ cyclesOfDimension (W w).scheme 1
              from fun _ h => mem_cyclesOfDimension_iff.mpr
                (fun x hx => mem_pointsOfDimension.mpr ⟨1, h x hx, rfl⟩)))
          letI : LocallyOfFiniteType ((W w).over.left ↘ Base) :=
            show LocallyOfFiniteType (W w).structureMap from inferInstance
          letI : IsLocallyNoetherian (W w).over.left :=
            LocallyOfFiniteType.isLocallyNoetherian (W w).over.hom
          (projectiveCycleClass (W w).over 1).toAddMonoidHom.comp
            ((TensorProduct.mk ℤ ℚ _ 1).toAddMonoidHom.comp chow)
        (∀ w i (β : M w) (u : oneCycleGroup (W w).scheme),
            QuotientAddGroup.mk u = β.1 →
              pairing w i β = mixedKroneckerPairing ℂ (T w) 2 (divisor w i) (cycle w u)))
      (hParameters :
        letI := (blowupLaurent ℂ (r : ℤ)).2.1
        letI := (blowupLaurent ℂ (r : ℤ)).2.2.1
        let tc := blowupTargetCompletion (K := ℂ) ℂ Y.over I r hr hcodim
          (standardProjectiveLineScalingAction Base) g ω db
        let e := ((fun {A B : AlgCat ℂ} (i : A ≅ B) => (i.toAlgEquiv : A ≃ₐ[ℂ] B)) (eqToIso (blowupTargetCompletion_eq (K := ℂ) ℂ Y.over I r hr hcodim
          (standardProjectiveLineScalingAction Base) g ω ℓY hℓY ℓYt hℓYt db)))
        let MY := ↥(effectiveNumericalCurveClasses Y.structureMap)
        let energyY := energyOnEffectiveNumericalClasses Y.structureMap (A 1)
        let lc : ℤ → (blowupLaurent ℂ (r : ℤ)).1 →ₗ[ℂ] ℂ :=
          fun k => (blowupLaurent ℂ (r : ℤ)).2.2.2.2.1.2.2 0 k
        let 𝔰 := ramificationIndex (r : ℤ) (Int.ofNat_le.mpr hr)
        let emb : MY →+ ((oneCycleGroup Y.over.left ⧸
          (⨅ L : InvertibleSheaf Y.over.left, (oneCyclePairing Y.over.hom L).ker)) × (Fin 3 → ℤ)) :=
          (AddMonoidHom.inl _ (Fin 3 → ℤ)).comp (effectiveNumericalCurveClasses Y.structureMap).subtype
        let bulkCoord (i : Fin (s 0 + 1)) := jQ 0 (idx 0 i).1
        (∀ i, IsNovikovImage (QW := tc.1) (degM := tc.2.1) (wt := tc.2.2.1) (d := db)
            tc.2.2.2 lc (N / 𝔰) emb energyY bulkCoord heven
            (e (σ₀ (D.1.1.1 (idx 1 i).1))) (τ i)) ∧
          (∀ j i, IsNovikovImage (QW := tc.1) (degM := tc.2.1) (wt := tc.2.2.1) (d := db)
            tc.2.2.2 lc (N / 𝔰) emb energyY bulkCoord heven
            (e ((D.2.1 j).1.1 (idx 2 i).1)) (ς j i)))
      (hSource :
        let W := Varieties[Y,Z,I,r,hr,hcodim]
        let rings (w : Fin 3) := EulerRings[W w,A w,hA w,s w,m w,hms w,hdeg w]
        let energyY := energyOnEffectiveNumericalClasses Y.structureMap (A 1)
        let B := NovikovLaurent[Y,A 1]
        letI : CommRing B := TauCeti.NovikovSeries.instCommRing
        let S := MvPowerSeries (Fin (s 0 + 1)) B
        letI : CommRing S := MvPowerSeries.instCommRing
        let divIdx (i : Fin (m 0)) : Fin (s 0 + 1) :=
          ⟨i.val + 1, Nat.succ_lt_succ (i.isLt.trans_le (hms 0))⟩
        let bulkIdx (i : Option {j : Fin (s 0 + 1) // m 0 < j.val}) : Fin (s 0 + 1) :=
          Option.elim' 0 Subtype.val i
        let qt : Fin (s 0 + 1) → S := MvPowerSeries.X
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
        IsTranslatedEulerCoefficientMap (energyOnEffectiveNumericalClasses (Blowup[Y,I,r,hr,hcodim]).structureMap (A 0)) energyY (rings 0).finiteHomogeneous
            pushT ((N : ℕ) • degreeT) (pairing 0)
            (qt ∘ bulkIdx) (qt ∘ divIdx) 0 ψt)
      (hBase :
        let MY := ↥(effectiveNumericalCurveClasses Y.structureMap)
        let energyY := energyOnEffectiveNumericalClasses Y.structureMap (A 1)
        let divIdx (i : Fin (m 1)) : Fin (s 1 + 1) :=
          ⟨i.val + 1, Nat.succ_lt_succ (i.isLt.trans_le (hms 1))⟩
        let bulkIdx (i : Option {j : Fin (s 1 + 1) // m 1 < j.val}) : Fin (s 1 + 1) :=
          Option.elim' 0 Subtype.val i
        IsTranslatedEulerCoefficientMap energyY energyY EulerRings[Y,A 1,hA 1,s 1,m 1,hms 1,hdeg 1].polynomial
            (AddMonoidHom.id MY) 0 (pairing 1)
            (τ ∘ bulkIdx) (τ ∘ divIdx) cy ψy)
      (hCenter :
        let energyY := energyOnEffectiveNumericalClasses Y.structureMap (A 1)
        let divIdx (i : Fin (m 2)) : Fin (s 2 + 1) :=
          ⟨i.val + 1, Nat.succ_lt_succ (i.isLt.trans_le (hms 2))⟩
        let bulkIdx (i : Option {j : Fin (s 2 + 1) // m 2 < j.val}) : Fin (s 2 + 1) :=
          Option.elim' 0 Subtype.val i
        let iZ : Z.scheme ⟶ Y.scheme := eZ.hom.left ≫ I.subschemeι
        letI : IsClosedImmersion iZ := show IsClosedImmersion (eZ.hom.left ≫ I.subschemeι) from inferInstance
        let hiZ : iZ ≫ Y.structureMap = Z.structureMap :=
          (Category.assoc _ _ _).trans (Over.w eZ.hom)
        let pushZ : Effective[Z] →+ Effective[Y] := numericalInclusionPushforward (Z := Z) (Y := Y) iZ hiZ
        let ρ : Effective[Z] →+ ℤ := (degreeOnNumericalQuotient Z.over.hom
          ((FiniteLocallyFreeSheaf.determinant Z.scheme r).obj NZ)).comp
          (effectiveNumericalCurveClasses Z.over.hom).subtype
        (∀ j, IsTranslatedEulerCoefficientMap (energyOnEffectiveNumericalClasses (Z).structureMap (A 2)) energyY EulerRings[Z,A 2,hA 2,s 2,m 2,hms 2,hdeg 2].polynomial
            pushZ ((N / (r - 1)) • ρ) (pairing 2)
            (ς j ∘ bulkIdx) (ς j ∘ divIdx) (cz j) (ψz j))),
        P) : P := by
  classical
  letI : SmoothOfRelativeDimension n Y.over.hom := hn
  have hdimY : TopologicalSpace.dim Y.scheme = n :=
    SmoothOfRelativeDimension.dim_eq Y.over.hom n
  letI : SmoothOfRelativeDimension n Y.structureMap := hn
  letI : SmoothOfRelativeDimension (n - r) (I.subschemeι ≫ Y.over.hom) := hnZ
  letI : Smooth (I.subschemeι ≫ Y.structureMap) := by
    change Smooth (I.subschemeι ≫ Y.over.hom)
    infer_instance
  letI : SmoothOfRelativeDimension (n - r) (I.subschemeι ≫ Y.structureMap) := by
    change SmoothOfRelativeDimension (n - r) (I.subschemeι ≫ Y.over.hom)
    exact hnZ
  letI : SmoothOfRelativeDimension (n - r) Z.over.hom := by
    have hi : eZ.hom.left ≫ (I.subschemeι ≫ Y.over.hom) = Z.over.hom := Over.w eZ.hom
    rw [← hi]
    simpa only [Nat.zero_add] using
      (smoothOfRelativeDimension_comp (n := 0) (m := n - r) (f := eZ.hom.left)
        (g := I.subschemeι ≫ Y.over.hom) (hg := hnZ))
  have hdimZ : TopologicalSpace.dim Z.scheme = n - r :=
    SmoothOfRelativeDimension.dim_eq Z.over.hom (n - r)
  let kY : {i : Fin (s 1 + 1) // m 1 < i.val} → ℕ :=
    fun i => (hdeg 1 i.1 i.2).choose
  have hkY : ∀ i, 2 ≤ kY i := fun i => (hdeg 1 i.1 i.2).choose_spec.1
  have hidxYdiv : ∀ j : Fin (m 1),
      eQ 1 (idx 1 ⟨j.val + 1, Nat.succ_lt_succ (j.isLt.trans_le (hms 1))⟩).1 = 2 := by
    intro j
    rw [hidxdeg]
    exact hdeg2 1 _ (by simp) j.isLt
  have hidxYhigh : ∀ i : {i : Fin (s 1 + 1) // m 1 < i.val},
      eQ 1 (idx 1 i.1).1 = 2 * kY i := by
    intro i
    rw [hidxdeg]
    exact (hdeg 1 i.1 i.2).choose_spec.2
  obtain ⟨heven, τ, cy, pairingY, ψy, hpairY, hτ, hsuppY, hInjectiveY,
    hInjectiveYfin, hBaseY⟩ := baseMapInjective Y Z I eZ r hr hcodim g ω NZ hNZ
    ℓY hℓY hiY ℓYt hℓYt hiYt db grading 𝒜 F gKir hKir hg
    (A 1) (hA 1) (A 0) (hA 0)
    (L 1) (φQ 1) (eQ 1) (hQ 1) (hunitQ 1) (jQ 1) (hjQ 1).injective (hjdeg 1)
    (L 0) (φQ 0) (eQ 0) (hQ 0) (hunitQ 0) (jQ 0) (hjQ 0).injective (hjdeg 0)
    (A 2) (hA 2) (L 2) (φQ 2) (eQ 2) (hQ 2) (hunitQ 2)
    (jQ 2) (hjQ 2).injective (hjdeg 2)
    τA z a Q b hpres ops hb n hn hnZ hrn hstruct D sYt hsYt hConn hHom hFive hInit hJac hEquiv
    hRam (H 0) (H 1) (H 2) (hH 0) (hH 1) (hH 2) σ₀ hσ₀
    (m 1) (s 1) (hms 1) kY hkY (idx 1) (hidx0 1) hidxYdiv hidxYhigh
    (Fin (s 0 + 1)) (idx 0) N hN hdivRam
  let kZ : {i : Fin (s 2 + 1) // m 2 < i.val} → ℕ :=
    fun i => (hdeg 2 i.1 i.2).choose
  have hkZ : ∀ i, 2 ≤ kZ i := fun i => (hdeg 2 i.1 i.2).choose_spec.1
  have hidxZdiv : ∀ j : Fin (m 2),
      eQ 2 (idx 2 ⟨j.val + 1, Nat.succ_lt_succ (j.isLt.trans_le (hms 2))⟩).1 = 2 := by
    intro j
    rw [hidxdeg]
    exact hdeg2 2 _ (by simp) j.isLt
  have hidxZhigh : ∀ i : {i : Fin (s 2 + 1) // m 2 < i.val},
      eQ 2 (idx 2 i.1).1 = 2 * kZ i := by
    intro i
    rw [hidxdeg]
    exact (hdeg 2 i.1 i.2).choose_spec.2
  obtain ⟨hevenC, ς, cz, pairingZ, ψz', hpairZ, hNovZ, hCenterZ⟩ :=
    centerMaps_translated Y Z I eZ r hr hcodim g ω NZ hNZ
      ℓY hℓY hiY ℓYt hℓYt hiYt db grading 𝒜 F gKir hKir hg
      (A 1) (hA 1) (A 0) (hA 0)
      (L 1) (φQ 1) (eQ 1) (hQ 1) (hunitQ 1) (jQ 1) (hjQ 1).injective (hjdeg 1)
      (L 0) (φQ 0) (eQ 0) (hQ 0) (hunitQ 0) (jQ 0) (hjQ 0).injective (hjdeg 0)
      (A 2) (hA 2) (L 2) (φQ 2) (eQ 2) (hQ 2) (hunitQ 2)
      (jQ 2) (hjQ 2).injective (hjdeg 2)
      τA z a Q b hpres ops hb n hn hnZ hrn hstruct sYt D hsYt hConn hHom hFive hInit hJac hEquiv
      (H 0) (H 2) (hH 0) (hH 2) (m 2) (s 2) (hms 2) kZ hkZ (idx 2) (hidx0 2)
      hidxZdiv hidxZhigh (σt := Fin (s 0 + 1)) (idx 0) N hN hdiv
  let kT : {i : Fin (s 0 + 1) // m 0 < i.val} → ℕ :=
    fun i => (hdeg 0 i.1 i.2).choose
  have hkT : ∀ i, 2 ≤ kT i := fun i => (hdeg 0 i.1 i.2).choose_spec.1
  let ξ : Fin (m 0) → (TopCat.of (ComplexPoint (Blowup[Y,I,r,hr,hcodim]).over)).singularCohomology
      (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 2 := fun i =>
    (cochainModelComparison ℚ (TopCat.of (ComplexPoint (Blowup[Y,I,r,hr,hcodim]).over)) 2).hom
      ((φQ 0 (idx 0 ⟨i.val + 1, Nat.succ_lt_succ (i.isLt.trans_le (hms 0))⟩).1) 2)
  obtain ⟨pairingT, ψt, hpairT, hInjectiveT, hSourceT⟩ :=
    blowupSource_translated Y Z I r hr hcodim eZ n hn hnZ hrn (A 1) (hA 1) (A 0) (hA 0)
      (m 0) (s 0) (hms 0) kT hkT N hN hdiv ξ
  letI : Y.scheme.Over Base := OverClass.ofHom Y.structureMap
  letI : IsProper (Y.scheme ↘ Base) := IsProjective.isProper (f := Y.structureMap)
  letI : SmoothOfRelativeDimension n (Y.scheme ↘ Base) := hn
  letI : SmoothOfRelativeDimension (TopologicalSpace.dim Y.scheme) (Y.scheme ↘ Base) :=
    show SmoothOfRelativeDimension (TopologicalSpace.dim Y.scheme) Y.structureMap from inferInstance
  have hRingY := coefficientRings_polynomial_congr (F := ℂ) Y.scheme hdimY.symm (A 1) (hA 1) ℂ
    (m 1) (s 1) (hms 1) kY hkY
  obtain ⟨ψy', hInjectiveY', hBase'⟩ := hBaseY.exists_injective_congr
    (bulk' := τ ∘ Option.elim' 0 Subtype.val) hInjectiveY hRingY (fun v => by cases v <;> rfl)
  refine consume ψt ψy' ψz' heven τ ς cy cz
    (fun w => match w with
      | 0 => pairingT
      | 1 => pairingY
      | 2 => pairingZ) hInjectiveT hInjectiveY' ?_ ?_ hSourceT hBase' hCenterZ
  · intro W M divIdx T divisor cycle w i β u hβ
    match w with
    | 0 => exact hpairT i β u hβ
    | 1 => exact hpairY i β u hβ
    | 2 => exact hpairZ i β u hβ
  · exact ⟨hτ, fun j i => hNovZ j i⟩

end

end HodgeAtoms
