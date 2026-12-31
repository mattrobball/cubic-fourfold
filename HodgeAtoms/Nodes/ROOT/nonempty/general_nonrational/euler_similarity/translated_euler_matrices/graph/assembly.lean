module

public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Scheme.BlowUp.BlowUpAlong
public import Mathlib.LinearAlgebra.Charpoly.ToMatrix
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.base_map_injective.base_submersion.coefficient_landing.novikov_image
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.coefficient_rings
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.translated_euler_matrices.ambient_matrix_chosen
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.anticanonical_class.curve_degree_additive.effective_cartier_divisor_invertible_sheaf
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.scalar_extension_matrix
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_fixed_decomposition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.connection_clause
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.parameter_laurent_support
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.xy_free_clause
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.source_map_injective.proper_pushforward_effective
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.triple_root_property.base_change_charpoly
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.triple_root_property.euler_invariance
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.translated_coefficient_map_public.IsTranslatedEulerCoefficientMap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.curve_energy_and_cone_filtrations
public import Mathlib.AlgebraicGeometry.Morphisms.WeaklyEtale
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Normal
public import Mathlib.Data.Sum.Interval

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.pullback_z_connection
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator
public import Mathlib.RingTheory.LaurentSeries

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.v1.curve_support
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_resultant.specialization_images.parity_helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fourier_connection_intertwining.base_fourier_maps.child1.lattice_independent_eq
import HodgeAtoms.Nodes.«def».iritani.master_fourier_source_filtration.base_map_rho.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.actual_ample_energy_on_effective_numerical_classes.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.translated_euler_matrices.graph.restrict_subring
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.translated_euler_matrices.graph.substitution_entry
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fourier_connection_intertwining.base_fourier_maps.child1.blowup_target_completion.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.smooth_projective_grothendieck_projective_compatibility
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.translated_euler_matrices.graph.compare_novikov
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.translated_euler_matrices.graph.blowup_graph
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.translated_euler_matrices.graph.curve_images

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.translated_euler_matrices.graph.parameter_images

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
set_option linter.unusedSectionVars false

local notation "Base" => Spec (CommRingCat.of ℂ)
local notation "Ttor" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) Base)
local notation "DeformationCenter[" X "," I "]" => masterBlowupCentre X I

section

attribute [local irreducible] blowupCoefficientRings actualZBulkSeriesRing
attribute [local irreducible] admissibleSubstitution quantumPoincareBasis
attribute [local irreducible] admissibleParameterPullback
attribute [local irreducible] equivariantCurveLattice laurentQuantumModules
attribute [local irreducible] degreewiseBulkCoordinateCompletion IsNovikovImage coneBulkCoefficient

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

variable (Y Z : SmoothProjectiveComplexVariety)
  (I : Y.scheme.IdealSheafData)
  [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ Y.over.hom)]
  (r : ℕ) (hr : 2 ≤ r)
  (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
    (m : ℕ∞) = Order.coheight z ∧
    ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))

variable
  (A : ∀ w, InvertibleSheaf (Varieties[Y,Z,I,r,hr,hcodim] w).scheme)
  (hA : ∀ w, IsAmple (Varieties[Y,Z,I,r,hr,hcodim] w).scheme (A w))
  (L : Fin 3 → ℕ) (φQ : ∀ w, Module.Basis (Fin (L w + 1)) ℚ BettiQ[Varieties[Y,Z,I,r,hr,hcodim] w])
  (s m : Fin 3 → ℕ) (hms : ∀ w, m w ≤ s w)
  (φ : ∀ w, Module.Basis (Fin (s w + 1)) ℂ (hodgeClassSpaces (Varieties[Y,Z,I,r,hr,hcodim] w)).1.1)
  (deg : ∀ w, Fin (s w + 1) → ℕ)
  (hφ : ∀ w j, ∃ (p : ℕ)
      (u : HodgeStructure.Pure.hodgeClasses p (pureHodgeStructureDegree (Varieties[Y,Z,I,r,hr,hcodim] w) p)),
      deg w j = 2 * p ∧
        (φ w j).val = DirectSum.of _ (2 * p)
          ((complexCoefficients (Varieties[Y,Z,I,r,hr,hcodim] w).analyticPoint (2 * p)).1.1 u))
  (hunit : ∀ w, (φ w 0).val = DirectSum.of _ 0
      (((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) 0).mapIso
        (singularCochainULiftIso ℂ (TopCat.of (Varieties[Y,Z,I,r,hr,hcodim] w).analyticPoint)).1).inv.hom
          (TopCat.singularCohomologyZeroOne (k := ℂ) (TopCat.of (Varieties[Y,Z,I,r,hr,hcodim] w).analyticPoint))))
  (hdeg2 : ∀ w (i : Fin (s w + 1)), 1 ≤ i.val → i.val ≤ m w → deg w i = 2)
  (hdeg : ∀ w (i : Fin (s w + 1)), m w < i.val → ∃ k : ℕ, 2 ≤ k ∧ deg w i = 2 * k)
  (ψt :
    let W := Varieties[Y,Z,I,r,hr,hcodim]
    let rings (w : Fin 3) := EulerRings[W w,A w,hA w,s w,m w,hms w,hdeg w]
    (rings 0).finiteHomogeneous →+* MvPowerSeries (Fin (s 0 + 1)) NovikovLaurent[Y,A 1])
  (ψy : (EulerRings[Y,A 1,hA 1,s 1,m 1,hms 1,hdeg 1]).polynomial
  →+* MvPowerSeries (Fin (s 0 + 1)) NovikovLaurent[Y,A 1])
  (ψz : Fin (r - 1) → (EulerRings[Z,A 2,hA 2,s 2,m 2,hms 2,hdeg 2]).polynomial
  →+* MvPowerSeries (Fin (s 0 + 1)) NovikovLaurent[Y,A 1])

variable
  (eZ : Z.over ≅ Over.mk (I.subschemeι ≫ Y.over.hom))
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
  (eQ : ∀ w, Fin (L w + 1) → ℕ)
  (hQ : ∀ w i, ∃ a, φQ w i = DirectSum.of _ (eQ w i) a)
  (hunitQ : ∀ w, φQ w 0 = DirectSum.of _ 0
      (Singular.cohomologyUnitZero ℚ (TopCat.of (ComplexPoint (Varieties[Y,Z,I,r,hr,hcodim] w).over))))
  (jQ : ∀ w, Fin (L w + 1) → {i : ℕ // 0 < i})
  (hjQ : ∀ w, Function.Injective (jQ w))
  (hjdeg : ∀ w i, db (jQ w i) = eQ w i)
  (τA : TopologicalSpace Acoef[Y,I,r,hr,hcodim,g,ω,ℓY,hℓY,ℓYt,hℓYt,db]) (z a : Acoef[Y,I,r,hr,hcodim,g,ω,ℓY,hℓY,ℓYt,hℓYt,db])
  (Q : (equivariantCurveLattice ℂ Y.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) g).2.1.1 → Acoef[Y,I,r,hr,hcodim,g,ω,ℓY,hℓY,ℓYt,hℓYt,db])
  (b : {i : ℕ // 0 < i} → Acoef[Y,I,r,hr,hcodim,g,ω,ℓY,hℓY,ℓYt,hℓYt,db])
  (hpres : CenterLaurentOperatorsPresented Y Z I eZ r hr hcodim
      (standardProjectiveLineScalingAction Base) g ω NZ hNZ (A 2) (hA 2)
      (L 2) (φQ 2) (eQ 2) (hQ 2) (hunitQ 2) db (jQ 2) (hjQ 2) (hjdeg 2)
      ℓY hℓY ℓYt hℓYt τA z a Q b)
  (ops : @LaurentConeBulkOperators Acoef[Y,I,r,hr,hcodim,g,ω,ℓY,hℓY,ℓYt,hℓYt,db] _ _ τA _ _ db z a Q b)
  (sYt : ParameterSubstitutionData Y Z I eZ r hr hcodim g ω NZ hNZ
      ℓY hℓY hiY ℓYt hℓYt hiYt db grading 𝒜 F
      (IsLaurentCoefficientMap.ofBlowup
        (X := Y) (I := I) (r := r) (hr := hr) (hcodim := hcodim) (g := g) (ω := ω)
        (ℓX := ℓY) (hℓX := hℓY) (hiX := hiY) (ℓXt := ℓYt) (hℓXt := hℓYt) (hiXt := hiYt)
        (d := db) (A 1) (hA 1) (A 0) (hA 0)
        (L 1) (φQ 1) (eQ 1) (hQ 1) (hunitQ 1) (jQ 1) (hjQ 1) (hjdeg 1)
        (L 0) (φQ 0) (eQ 0) (hQ 0) (hunitQ 0) (jQ 0) (hjQ 0) (hjdeg 0)))
  (hsYt : sYt.1.1 = fun i => b (jQ 0 i))
  (D : IritaniDecompositionData Y Z I eZ r hr hcodim g ω NZ hNZ ℓY hℓY hiY ℓYt hℓYt hiYt db
      grading 𝒜 F gKir hKir (A 1) (hA 1) (A 0) (hA 0)
      (L 1) (φQ 1) (eQ 1) (hQ 1) (hunitQ 1) (jQ 1) (hjQ 1) (hjdeg 1)
      (L 0) (φQ 0) (eQ 0) (hQ 0) (hunitQ 0) (jQ 0) (hjQ 0) (hjdeg 0)
      (A 2) (hA 2) (L 2) (φQ 2) (eQ 2) (hQ 2) (hunitQ 2) (jQ 2) (hjQ 2) (hjdeg 2) hg hstruct)
  (hXY : IritaniXYFreeClause Y Z I eZ r hr hcodim g ω NZ hNZ ℓY hℓY hiY ℓYt hℓYt hiYt db
      grading 𝒜 F gKir hKir (A 1) (hA 1) (A 0) (hA 0)
      (L 1) (φQ 1) (eQ 1) (hQ 1) (hunitQ 1) (jQ 1) (hjQ 1) (hjdeg 1)
      (L 0) (φQ 0) (eQ 0) (hQ 0) (hunitQ 0) (jQ 0) (hjQ 0) (hjdeg 0)
      (A 2) (hA 2) (L 2) (φQ 2) (eQ 2) (hQ 2) (hunitQ 2) (jQ 2) (hjQ 2) (hjdeg 2)
      τA z a Q b hpres ops hg hstruct D)
  (H : ∀ w, Finset (Fin (L w + 1)))
  (idx : ∀ w, Fin (s w + 1) ≃ H w)
  (hidx0 : ∀ w, (idx w 0).1 = 0)
  (hidxdeg : ∀ w i, eQ w (idx w i).1 = deg w i)
  (hidxφ : ∀ w i, (quantumPoincareBasis (Varieties[Y,Z,I,r,hr,hcodim] w) (φQ w)).1 (idx w i).1 =
      complexPointULiftToBetti (Varieties[Y,Z,I,r,hr,hcodim] w).over (φ w i).val)
  (σ₀ : Acoef[Y,I,r,hr,hcodim,g,ω,ℓY,hℓY,ℓYt,hℓYt,db] →ₐ[ℂ] Acoef[Y,I,r,hr,hcodim,g,ω,ℓY,hℓY,ℓYt,hℓYt,db])
  (N : ℕ) (hN : 0 < N) (hdiv : (if Even r then r - 1 else 2 * (r - 1)) ∣ N)
  (hFixed :
    letI : TopologicalSpace Acoef[Y,I,r,hr,hcodim,g,ω,ℓY,hℓY,ℓYt,hℓYt,db] := τA
    letI := (blowupLaurent ℂ (r : ℤ)).2.1
    letI := (blowupLaurent ℂ (r : ℤ)).2.2.1
    let tc := blowupTargetCompletion (K := ℂ) ℂ Y.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) g ω db
    IsHodgeRestrictedDecomposition (T := Acoef[Y,I,r,hr,hcodim,g,ω,ℓY,hℓY,ℓYt,hℓYt,db]) (L := (blowupLaurent ℂ (r : ℤ)).1)
      (m := r - 1) ops tc.2.2.2
      ((fun {A B : AlgCat ℂ} (i : A ≅ B) => (i.toAlgEquiv : A ≃ₐ[ℂ] B)) (eqToIso (blowupTargetCompletion_eq (K := ℂ) ℂ Y.over I r hr hcodim
        (standardProjectiveLineScalingAction Base) g ω ℓY hℓY ℓYt hℓYt db)))
      (quantumPoincareBasis Blowup[Y,I,r,hr,hcodim] (φQ 0)).1 (quantumPoincareBasis Y (φQ 1)).1
      (quantumPoincareBasis Z (φQ 2)).1 (H 0) (H 1) (H 2) (jQ 0) σ₀
      D.1.1.1 (fun j => (D.2.1 j).1.1) D.2.2.1)
  (heven : ∀ i : Fin (s 0 + 1), Even (db (jQ 0 (idx 0 i).1)))
  (τ : Fin (s 1 + 1) → MvPowerSeries (Fin (s 0 + 1)) NovikovLaurent[Y,A 1])
  (ς : Fin (r - 1) → Fin (s 2 + 1) → MvPowerSeries (Fin (s 0 + 1)) NovikovLaurent[Y,A 1])
  (cy : Fin (m 1) → ℂ) (cz : Fin (r - 1) → Fin (m 2) → ℂ)
  (pairing : ∀ w, Fin (m w) → Effective[Varieties[Y,Z,I,r,hr,hcodim] w] →+ ℂ)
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
        (ς j ∘ bulkIdx) (ς j ∘ divIdx) (cz j) (ψz j)))

include hsYt hXY hidx0 hidxdeg hidxφ hN hdiv hFixed in
include hPairing hParameters hSource in
set_option cleanup.letToHave false in
/-- The entries of the restricted Euler multiplication of the blowup have the translated entries of
its ambient Euler matrix as Novikov images. -/
theorem translatedEulerSourceEntries
    (hσ₀ : @IsBulkFreeSubstitution Acoef[Y,I,r,hr,hcodim,g,ω,ℓY,hℓY,ℓYt,hℓYt,db]
      _ _ τA _ _ db z a Q b ops σ₀
      (fun k => if ∃ α ∉ H 0, jQ 0 α = k then 0 else b k)) :
    letI := (blowupLaurent ℂ (r : ℤ)).2.1
    letI := (blowupLaurent ℂ (r : ℤ)).2.2.1
    let 𝔸 := Acoef[Y,I,r,hr,hcodim,g,ω,ℓY,hℓY,ℓYt,hℓYt,db]
    let W := Blowup[Y,I,r,hr,hcodim]
    let HC := ⨁ j : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint W.over)) j
    let e : Module.Basis (Fin (L 0 + 1)) ℂ HC := (quantumPoincareBasis W (φQ 0)).1
    let tc := blowupTargetCompletion (K := ℂ) ℂ Y.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) g ω db
    let toCompletion := (eqToIso (blowupTargetCompletion_eq (K := ℂ)
      ℂ Y.over I r hr hcodim (standardProjectiveLineScalingAction Base) g ω ℓY hℓY ℓYt hℓYt db)).toAlgEquiv
    let 𝔰 := ramificationIndex (r : ℤ) (Int.ofNat_le.mpr hr)
    let lc : ℤ → (blowupLaurent ℂ (r : ℤ)).1 →ₗ[ℂ] ℂ :=
      fun k => (blowupLaurent ℂ (r : ℤ)).2.2.2.2.1.2.2 0 k
    let emb : Effective[Y] →+ ((oneCycleGroup Y.over.left ⧸
      (⨅ U : InvertibleSheaf Y.over.left, (oneCyclePairing Y.over.hom U).ker)) ×
      (Fin 3 → ℤ)) :=
      (AddMonoidHom.inl _ (Fin 3 → ℤ)).comp (effectiveNumericalCurveClasses Y.structureMap).subtype
    let energy := energyOnEffectiveNumericalClasses Y.structureMap (A 1)
    let bulkCoord (i : Fin (s 0 + 1)) := jQ 0 (idx 0 i).1
    let Euler := TensorProduct.comm ℂ HC 𝔸 (pullbackEulerField 𝔸
      (DirectSum.of _ 2 (complexifiedTangentChernClass W) : HC) e (eQ 0) sYt.1.1)
    ∀ l j, IsNovikovImage (QW := tc.1) (degM := tc.2.1) (wt := tc.2.2.1) (d := db)
      tc.2.2.2 lc (N / 𝔰) emb energy bulkCoord heven
      (toCompletion (σ₀ ((e.baseChange 𝔸).repr (sYt.1.2 Euler ((1 : 𝔸) ⊗ₜ[ℂ] e j)) l)))
      (ψt (translatedEulerAmbientMatrixChosen W (A 0) (hA 0) (s 0) (m 0)
        (hms 0) (φ 0) (deg 0) (hφ 0) (hunit 0) (hdeg2 0) (hdeg 0)
        (L 0) (φQ 0) (eQ 0) (hQ 0) l j)) := by
  intro 𝔸 W HC e tc toCompletion 𝔰 lc emb energy bulkCoord Euler
  let := (blowupLaurent ℂ (r : ℤ)).2.1
  let := (blowupLaurent ℂ (r : ℤ)).2.2.1
  have hi : Function.Injective emb := fun x y h => Subtype.ext (congrArg Prod.fst h)
  have hbulk : Function.Injective bulkCoord := fun i j h =>
    (idx 0).injective (Subtype.ext (hjQ 0 h))
  have hd : 𝔰 ∣ N := by
    rw [ramificationIndex_eq_ite r hr] at hdiv
    exact hdiv
  have hm : 0 < N / 𝔰 := by
    refine Nat.div_pos (Nat.le_of_dvd hN hd) ?_
    change 0 < ramificationIndex (r : ℤ) (Int.ofNat_le.mpr hr)
    rw [← ramificationIndex_eq_ite r hr]
    split <;> omega
  obtain ⟨ρ, hρ, G, hG, hK, hL⟩ := blowupNovikovGraph_exists Y I r hr hcodim g ω
    ℓY hℓY ℓYt hℓYt db grading 𝒜 F hstruct (N / 𝔰) hm bulkCoord hbulk heven energy emb hi
  have params := translatedEulerParameterImages Y Z I r hr hcodim A hA L φQ s eZ g ω NZ hNZ
    ℓY hℓY hiY ℓYt hℓYt hiYt db grading 𝒜 F hstruct gKir hKir hg eQ hQ hunitQ jQ hjQ hjdeg
    τA z a Q b hpres ops sYt hsYt D hXY H idx σ₀ N hFixed heven
    (MY := Effective[Y]) energy emb id (fun _ => rfl) τ ς hParameters hσ₀
    ρ hρ hi hbulk hm G hG
  have hmem (β : Effective[Y]) : ∃ c : tc.1, c.val = emb β := by
    refine ⟨⟨(β.val, 0), ?_⟩, rfl⟩
    dsimp only [tc]
    rw [blowupTargetCompletion_monoid, (equivariantCurveLattice_independent Y I r hr hcodim g gKir).2.1]
    exact masterFourierBaseOrder_mem_qw Y I r hr hcodim gKir β
  have hpos := positiveEnergyOnEffectiveNumericalClasses Y (A 1)
    (smoothProjectiveComplexVariety_isGrothendieckProjective Y) (hA 1)
  have desc := translatedEulerCurveImages Y Z I eZ r hr hcodim g ω NZ hNZ
    ℓY hℓY hiY ℓYt hℓYt hiYt db gKir (A 1) (hA 1) (A 0) (hA 0)
    (L 1) (φQ 1) (eQ 1) (hQ 1) (hunitQ 1) (jQ 1) (hjQ 1) (hjdeg 1)
    (L 0) (φQ 0) (eQ 0) (hQ 0) (hunitQ 0) (jQ 0) (hjQ 0) (hjdeg 0)
    (A 2) (hA 2) (L 2) (φQ 2) (eQ 2) (hQ 2) (hunitQ 2) (jQ 2) (hjQ 2) (hjdeg 2) hg
    N hN hdiv bulkCoord hbulk heven (MY := Effective[Y]) energy emb hi id (fun _ => rfl) ρ hρ hmem G hG
  let ret : Fin (s 0 + 1) ↪ Fin (L 0 + 1) :=
    ⟨fun i => (idx 0 i).val, fun _ _ h => (idx 0).injective (Subtype.ext h)⟩
  intro l j
  refine params.1 _ _ (novikovGraph_substitutionEntry Y Z I eZ r hr hcodim g ω NZ hNZ
    ℓY hℓY hiY ℓYt hℓYt hiYt db grading 𝒜 F W (A 0) (hA 0)
    (s 0) (m 0) (hms 0) (φ 0) (deg 0) (hφ 0) (hunit 0) (hdeg2 0) (hdeg 0)
    (L 0) (φQ 0) (eQ 0) (hQ 0) (hunitQ 0) ret (hidx0 0) (hidxdeg 0) (hidxφ 0)
    sYt (pairing 0) (hPairing 0) energy hpos G hK hL _ _ 0 MvPowerSeries.X
    ψt hSource params.2.1.1 params.2.1.2 desc.1 l j)

include hsYt hXY hidx0 hidxdeg hidxφ hN hdiv hFixed in
include hPairing hParameters hBase in
set_option cleanup.letToHave false in
/-- The entries of the restricted Euler multiplication of the base have the translated entries of
its ambient Euler matrix as Novikov images. -/
theorem translatedEulerBaseEntries
    (hσ₀ : @IsBulkFreeSubstitution Acoef[Y,I,r,hr,hcodim,g,ω,ℓY,hℓY,ℓYt,hℓYt,db]
      _ _ τA _ _ db z a Q b ops σ₀
      (fun k => if ∃ α ∉ H 0, jQ 0 α = k then 0 else b k)) :
    letI := (blowupLaurent ℂ (r : ℤ)).2.1
    letI := (blowupLaurent ℂ (r : ℤ)).2.2.1
    let 𝔸 := Acoef[Y,I,r,hr,hcodim,g,ω,ℓY,hℓY,ℓYt,hℓYt,db]
    let W := Y
    let HC := ⨁ j : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint W.over)) j
    let e : Module.Basis (Fin (L 1 + 1)) ℂ HC := (quantumPoincareBasis W (φQ 1)).1
    let tc := blowupTargetCompletion (K := ℂ) ℂ Y.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) g ω db
    let toCompletion := (eqToIso (blowupTargetCompletion_eq (K := ℂ)
      ℂ Y.over I r hr hcodim (standardProjectiveLineScalingAction Base) g ω ℓY hℓY ℓYt hℓYt db)).toAlgEquiv
    let 𝔰 := ramificationIndex (r : ℤ) (Int.ofNat_le.mpr hr)
    let lc : ℤ → (blowupLaurent ℂ (r : ℤ)).1 →ₗ[ℂ] ℂ :=
      fun k => (blowupLaurent ℂ (r : ℤ)).2.2.2.2.1.2.2 0 k
    let emb : Effective[Y] →+ ((oneCycleGroup Y.over.left ⧸
      (⨅ U : InvertibleSheaf Y.over.left, (oneCyclePairing Y.over.hom U).ker)) ×
      (Fin 3 → ℤ)) :=
      (AddMonoidHom.inl _ (Fin 3 → ℤ)).comp (effectiveNumericalCurveClasses Y.structureMap).subtype
    let energy := energyOnEffectiveNumericalClasses Y.structureMap (A 1)
    let bulkCoord (i : Fin (s 0 + 1)) := jQ 0 (idx 0 i).1
    let Euler := TensorProduct.comm ℂ HC 𝔸 (pullbackEulerField 𝔸
      (DirectSum.of _ 2 (complexifiedTangentChernClass W) : HC) e (eQ 1) D.1.1.1)
    ∀ l j, IsNovikovImage (QW := tc.1) (degM := tc.2.1) (wt := tc.2.2.1) (d := db)
      tc.2.2.2 lc (N / 𝔰) emb energy bulkCoord heven
      (toCompletion (σ₀ ((e.baseChange 𝔸).repr (D.1.1.2 Euler ((1 : 𝔸) ⊗ₜ[ℂ] e j)) l)))
      ((ψy.comp (Subring.inclusion EulerRings[Y,A 1,hA 1,s 1,m 1,hms 1,hdeg 1].finiteHomogeneous_le_polynomial)) (translatedEulerAmbientMatrixChosen W (A 1) (hA 1) (s 1) (m 1)
        (hms 1) (φ 1) (deg 1) (hφ 1) (hunit 1) (hdeg2 1) (hdeg 1)
        (L 1) (φQ 1) (eQ 1) (hQ 1) l j)) := by
  intro 𝔸 W HC e tc toCompletion 𝔰 lc emb energy bulkCoord Euler
  let := (blowupLaurent ℂ (r : ℤ)).2.1
  let := (blowupLaurent ℂ (r : ℤ)).2.2.1
  have hi : Function.Injective emb := fun x y h => Subtype.ext (congrArg Prod.fst h)
  have hbulk : Function.Injective bulkCoord := fun i j h =>
    (idx 0).injective (Subtype.ext (hjQ 0 h))
  have hd : 𝔰 ∣ N := by
    rw [ramificationIndex_eq_ite r hr] at hdiv
    exact hdiv
  have hm : 0 < N / 𝔰 := by
    refine Nat.div_pos (Nat.le_of_dvd hN hd) ?_
    change 0 < ramificationIndex (r : ℤ) (Int.ofNat_le.mpr hr)
    rw [← ramificationIndex_eq_ite r hr]
    split <;> omega
  obtain ⟨ρ, hρ, G, hG, hK, hL⟩ := blowupNovikovGraph_exists Y I r hr hcodim g ω
    ℓY hℓY ℓYt hℓYt db grading 𝒜 F hstruct (N / 𝔰) hm bulkCoord hbulk heven energy emb hi
  have params := translatedEulerParameterImages Y Z I r hr hcodim A hA L φQ s eZ g ω NZ hNZ
    ℓY hℓY hiY ℓYt hℓYt hiYt db grading 𝒜 F hstruct gKir hKir hg eQ hQ hunitQ jQ hjQ hjdeg
    τA z a Q b hpres ops sYt hsYt D hXY H idx σ₀ N hFixed heven
    (MY := Effective[Y]) energy emb id (fun _ => rfl) τ ς hParameters hσ₀
    ρ hρ hi hbulk hm G hG
  have hmem (β : Effective[Y]) : ∃ c : tc.1, c.val = emb β := by
    refine ⟨⟨(β.val, 0), ?_⟩, rfl⟩
    dsimp only [tc]
    rw [blowupTargetCompletion_monoid, (equivariantCurveLattice_independent Y I r hr hcodim g gKir).2.1]
    exact masterFourierBaseOrder_mem_qw Y I r hr hcodim gKir β
  have hpos := positiveEnergyOnEffectiveNumericalClasses Y (A 1)
    (smoothProjectiveComplexVariety_isGrothendieckProjective Y) (hA 1)
  have desc := translatedEulerCurveImages Y Z I eZ r hr hcodim g ω NZ hNZ
    ℓY hℓY hiY ℓYt hℓYt hiYt db gKir (A 1) (hA 1) (A 0) (hA 0)
    (L 1) (φQ 1) (eQ 1) (hQ 1) (hunitQ 1) (jQ 1) (hjQ 1) (hjdeg 1)
    (L 0) (φQ 0) (eQ 0) (hQ 0) (hunitQ 0) (jQ 0) (hjQ 0) (hjdeg 0)
    (A 2) (hA 2) (L 2) (φQ 2) (eQ 2) (hQ 2) (hunitQ 2) (jQ 2) (hjQ 2) (hjdeg 2) hg
    N hN hdiv bulkCoord hbulk heven (MY := Effective[Y]) energy emb hi id (fun _ => rfl) ρ hρ hmem G hG
  let ret : Fin (s 1 + 1) ↪ Fin (L 1 + 1) :=
    ⟨fun i => (idx 1 i).val, fun _ _ h => (idx 1).injective (Subtype.ext h)⟩
  intro l j
  refine params.1 _ _ (novikovGraph_substitutionEntry Y Z I eZ r hr hcodim g ω NZ hNZ
    ℓY hℓY hiY ℓYt hℓYt hiYt db grading 𝒜 F W (A 1) (hA 1)
    (s 1) (m 1) (hms 1) (φ 1) (deg 1) (hφ 1) (hunit 1) (hdeg2 1) (hdeg 1)
    (L 1) (φQ 1) (eQ 1) (hQ 1) (hunitQ 1) ret (hidx0 1) (hidxdeg 1) (hidxφ 1)
    D.1 (pairing 1) (hPairing 1) energy hpos G hK hL _ _ cy τ
    (ψy.comp (Subring.inclusion EulerRings[Y,A 1,hA 1,s 1,m 1,hms 1,hdeg 1].finiteHomogeneous_le_polynomial))
    (IsTranslatedEulerCoefficientMap.restrictSubring EulerRings[Y,A 1,hA 1,s 1,m 1,hms 1,hdeg 1].finiteHomogeneous_le_polynomial hBase)
    params.2.2.1 params.2.2.2.1 desc.2.1 l j)

include hsYt hXY hidx0 hidxdeg hidxφ hN hdiv hFixed in
include hPairing hParameters hCenter in
set_option cleanup.letToHave false in
/-- The entries of the restricted Euler multiplication of each center branch have the translated
entries of the ambient Euler matrix of the center as Novikov images. -/
theorem translatedEulerCenterEntries
    (hσ₀ : @IsBulkFreeSubstitution Acoef[Y,I,r,hr,hcodim,g,ω,ℓY,hℓY,ℓYt,hℓYt,db]
      _ _ τA _ _ db z a Q b ops σ₀
      (fun k => if ∃ α ∉ H 0, jQ 0 α = k then 0 else b k)) (j₀ : Fin (r - 1)) :
    letI := (blowupLaurent ℂ (r : ℤ)).2.1
    letI := (blowupLaurent ℂ (r : ℤ)).2.2.1
    let 𝔸 := Acoef[Y,I,r,hr,hcodim,g,ω,ℓY,hℓY,ℓYt,hℓYt,db]
    let W := Z
    let HC := ⨁ j : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint W.over)) j
    let e : Module.Basis (Fin (L 2 + 1)) ℂ HC := (quantumPoincareBasis W (φQ 2)).1
    let tc := blowupTargetCompletion (K := ℂ) ℂ Y.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) g ω db
    let toCompletion := (eqToIso (blowupTargetCompletion_eq (K := ℂ)
      ℂ Y.over I r hr hcodim (standardProjectiveLineScalingAction Base) g ω ℓY hℓY ℓYt hℓYt db)).toAlgEquiv
    let 𝔰 := ramificationIndex (r : ℤ) (Int.ofNat_le.mpr hr)
    let lc : ℤ → (blowupLaurent ℂ (r : ℤ)).1 →ₗ[ℂ] ℂ :=
      fun k => (blowupLaurent ℂ (r : ℤ)).2.2.2.2.1.2.2 0 k
    let emb : Effective[Y] →+ ((oneCycleGroup Y.over.left ⧸
      (⨅ U : InvertibleSheaf Y.over.left, (oneCyclePairing Y.over.hom U).ker)) ×
      (Fin 3 → ℤ)) :=
      (AddMonoidHom.inl _ (Fin 3 → ℤ)).comp (effectiveNumericalCurveClasses Y.structureMap).subtype
    let energy := energyOnEffectiveNumericalClasses Y.structureMap (A 1)
    let bulkCoord (i : Fin (s 0 + 1)) := jQ 0 (idx 0 i).1
    let Euler := TensorProduct.comm ℂ HC 𝔸 (pullbackEulerField 𝔸
      (DirectSum.of _ 2 (complexifiedTangentChernClass W) : HC) e (eQ 2) (D.2.1 j₀).1.1)
    ∀ l j, IsNovikovImage (QW := tc.1) (degM := tc.2.1) (wt := tc.2.2.1) (d := db)
      tc.2.2.2 lc (N / 𝔰) emb energy bulkCoord heven
      (toCompletion (σ₀ ((e.baseChange 𝔸).repr ((D.2.1 j₀).1.2 Euler ((1 : 𝔸) ⊗ₜ[ℂ] e j)) l)))
      (((ψz j₀).comp (Subring.inclusion EulerRings[Z,A 2,hA 2,s 2,m 2,hms 2,hdeg 2].finiteHomogeneous_le_polynomial)) (translatedEulerAmbientMatrixChosen W (A 2) (hA 2) (s 2) (m 2)
        (hms 2) (φ 2) (deg 2) (hφ 2) (hunit 2) (hdeg2 2) (hdeg 2)
        (L 2) (φQ 2) (eQ 2) (hQ 2) l j)) := by
  intro 𝔸 W HC e tc toCompletion 𝔰 lc emb energy bulkCoord Euler
  let := (blowupLaurent ℂ (r : ℤ)).2.1
  let := (blowupLaurent ℂ (r : ℤ)).2.2.1
  have hi : Function.Injective emb := fun x y h => Subtype.ext (congrArg Prod.fst h)
  have hbulk : Function.Injective bulkCoord := fun i j h =>
    (idx 0).injective (Subtype.ext (hjQ 0 h))
  have hd : 𝔰 ∣ N := by
    rw [ramificationIndex_eq_ite r hr] at hdiv
    exact hdiv
  have hm : 0 < N / 𝔰 := by
    refine Nat.div_pos (Nat.le_of_dvd hN hd) ?_
    change 0 < ramificationIndex (r : ℤ) (Int.ofNat_le.mpr hr)
    rw [← ramificationIndex_eq_ite r hr]
    split <;> omega
  obtain ⟨ρ, hρ, G, hG, hK, hL⟩ := blowupNovikovGraph_exists Y I r hr hcodim g ω
    ℓY hℓY ℓYt hℓYt db grading 𝒜 F hstruct (N / 𝔰) hm bulkCoord hbulk heven energy emb hi
  have params := translatedEulerParameterImages Y Z I r hr hcodim A hA L φQ s eZ g ω NZ hNZ
    ℓY hℓY hiY ℓYt hℓYt hiYt db grading 𝒜 F hstruct gKir hKir hg eQ hQ hunitQ jQ hjQ hjdeg
    τA z a Q b hpres ops sYt hsYt D hXY H idx σ₀ N hFixed heven
    (MY := Effective[Y]) energy emb id (fun _ => rfl) τ ς hParameters hσ₀
    ρ hρ hi hbulk hm G hG
  have hmem (β : Effective[Y]) : ∃ c : tc.1, c.val = emb β := by
    refine ⟨⟨(β.val, 0), ?_⟩, rfl⟩
    dsimp only [tc]
    rw [blowupTargetCompletion_monoid, (equivariantCurveLattice_independent Y I r hr hcodim g gKir).2.1]
    exact masterFourierBaseOrder_mem_qw Y I r hr hcodim gKir β
  have hpos := positiveEnergyOnEffectiveNumericalClasses Y (A 1)
    (smoothProjectiveComplexVariety_isGrothendieckProjective Y) (hA 1)
  have desc := translatedEulerCurveImages Y Z I eZ r hr hcodim g ω NZ hNZ
    ℓY hℓY hiY ℓYt hℓYt hiYt db gKir (A 1) (hA 1) (A 0) (hA 0)
    (L 1) (φQ 1) (eQ 1) (hQ 1) (hunitQ 1) (jQ 1) (hjQ 1) (hjdeg 1)
    (L 0) (φQ 0) (eQ 0) (hQ 0) (hunitQ 0) (jQ 0) (hjQ 0) (hjdeg 0)
    (A 2) (hA 2) (L 2) (φQ 2) (eQ 2) (hQ 2) (hunitQ 2) (jQ 2) (hjQ 2) (hjdeg 2) hg
    N hN hdiv bulkCoord hbulk heven (MY := Effective[Y]) energy emb hi id (fun _ => rfl) ρ hρ hmem G hG
  let ret : Fin (s 2 + 1) ↪ Fin (L 2 + 1) :=
    ⟨fun i => (idx 2 i).val, fun _ _ h => (idx 2).injective (Subtype.ext h)⟩
  intro l j
  refine params.1 _ _ (novikovGraph_substitutionEntry Y Z I eZ r hr hcodim g ω NZ hNZ
    ℓY hℓY hiY ℓYt hℓYt hiYt db grading 𝒜 F W (A 2) (hA 2)
    (s 2) (m 2) (hms 2) (φ 2) (deg 2) (hφ 2) (hunit 2) (hdeg2 2) (hdeg 2)
    (L 2) (φQ 2) (eQ 2) (hQ 2) (hunitQ 2) ret (hidx0 2) (hidxdeg 2) (hidxφ 2)
    (D.2.1 j₀) (pairing 2) (hPairing 2) energy hpos G hK hL _ _ (cz j₀) (ς j₀)
    ((ψz j₀).comp (Subring.inclusion EulerRings[Z,A 2,hA 2,s 2,m 2,hms 2,hdeg 2].finiteHomogeneous_le_polynomial))
    (IsTranslatedEulerCoefficientMap.restrictSubring EulerRings[Z,A 2,hA 2,s 2,m 2,hms 2,hdeg 2].finiteHomogeneous_le_polynomial (hCenter j₀))
    (params.2.2.2.2.1 j₀) (params.2.2.2.2.2 j₀) desc.2.2 l j)

include hsYt hXY hidx0 hidxdeg hidxφ hN hdiv hFixed in
include hPairing hParameters hSource in
set_option cleanup.letToHave false in
/-- The Euler multiplication matrix of the blowup is carried entrywise to the common Laurent
Novikov ring, where it preserves the Hodge classes and the Hodge weight-two space. -/
theorem translatedEulerMatrices_source
    (hσ₀ : @IsBulkFreeSubstitution Acoef[Y,I,r,hr,hcodim,g,ω,ℓY,hℓY,ℓYt,hℓYt,db]
      _ _ τA _ _ db z a Q b ops σ₀
      (fun k => if ∃ α ∉ H 0, jQ 0 α = k then 0 else b k)) :
    let W := Varieties[Y,Z,I,r,hr,hcodim]
    let B := NovikovLaurent[Y,A 1]
    letI : CommRing B := TauCeti.NovikovSeries.instCommRing
    let S := MvPowerSeries (Fin (s 0 + 1)) B
    letI : CommRing S := MvPowerSeries.instCommRing
    letI : AddCommMonoid S := (inferInstance : Semiring S).toAddCommMonoid
    letI : SMul ℂ S := Algebra.toSMul
    letI : Module ℂ S := Algebra.toModule (R := ℂ) (A := S)
    letI : SMulCommClass ℂ S S := Algebra.to_smulCommClass (R := ℂ) (A := S)
    let 𝔸 := Acoef[Y,I,r,hr,hcodim,g,ω,ℓY,hℓY,ℓYt,hℓYt,db]
    let HC (w : Fin 3) := ⨁ j : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint (W w).over)) j
    let e (w : Fin 3) : Module.Basis (Fin (L w + 1)) ℂ (HC w) :=
      (quantumPoincareBasis (W w) (φQ w)).1
    let rings (w : Fin 3) := EulerRings[W w,A w,hA w,s w,m w,hms w,hdeg w]
    letI := (blowupLaurent ℂ (r : ℤ)).2.1
    letI := (blowupLaurent ℂ (r : ℤ)).2.2.1
    let tc := blowupTargetCompletion (K := ℂ) ℂ Y.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) g ω db
    let toCompletion := ((fun {U V : AlgCat ℂ} (i : U ≅ V) =>
        (i.toAlgEquiv : U ≃ₐ[ℂ] V)) (eqToIso (blowupTargetCompletion_eq (K := ℂ)
      ℂ Y.over I r hr hcodim (standardProjectiveLineScalingAction Base) g ω ℓY hℓY ℓYt hℓYt db)))
    let 𝔰 := ramificationIndex (r : ℤ) (Int.ofNat_le.mpr hr)
    let lc : ℤ → (blowupLaurent ℂ (r : ℤ)).1 →ₗ[ℂ] ℂ :=
      fun k => (blowupLaurent ℂ (r : ℤ)).2.2.2.2.1.2.2 0 k
    let emb : Effective[Y] →+ ((oneCycleGroup Y.over.left ⧸
      (⨅ U : InvertibleSheaf Y.over.left, (oneCyclePairing Y.over.hom U).ker)) ×
      (Fin 3 → ℤ)) :=
      (AddMonoidHom.inl _ (Fin 3 → ℤ)).comp (effectiveNumericalCurveClasses Y.structureMap).subtype
    let energy := energyOnEffectiveNumericalClasses Y.structureMap (A 1)
    let bulkCoord (i : Fin (s 0 + 1)) := jQ 0 (idx 0 i).1
    let compare (w : Fin 3) (ψ : (rings w).finiteHomogeneous →+* S)
        (t : Fin (L w + 1) → 𝔸)
        (star : (𝔸 ⊗[ℂ] HC w) →+ (𝔸 ⊗[ℂ] HC w) →+ (𝔸 ⊗[ℂ] HC w)) : Prop :=
      let c₁ : HC w := DirectSum.of _ 2 (complexifiedTangentChernClass (W w))
      let Euler := TensorProduct.comm ℂ (HC w) 𝔸 (pullbackEulerField 𝔸 c₁ (e w) (eQ w) t)
      let κ := restrictedQuantumEulerOperator (W w) (A w) (hA w) (s w) (m w) (hms w)
        (φ w) (deg w) (hφ w) (hunit w) (hdeg2 w) (hdeg w) (L w) (e w)
      let represents (M : Matrix (Fin (L w + 1)) (Fin (L w + 1)) S) :=
        ∀ l j, IsNovikovImage (QW := tc.1) (degM := tc.2.1) (wt := tc.2.2.1) (d := db)
          tc.2.2.2 lc (N / 𝔰) emb energy bulkCoord heven
          (toCompletion (σ₀ (((e w).baseChange 𝔸).repr
            (star Euler ((1 : 𝔸) ⊗ₜ[ℂ] e w j)) l))) (M l j)
      (∃ M, represents M) ∧ ∀ M, represents M →
        let E : Module.End S (S ⊗[ℂ] HC w) := Matrix.toLin ((e w).baseChange S) ((e w).baseChange S) M
        ∀ (weightTwo : Bool) (J : Type) [Fintype J],
          let U := if weightTwo then (hodgeClassSpaces (W w)).1.2
            else (hodgeClassSpaces (W w)).1.1
          ∀ (basis : Module.Basis J ℂ U) (K : Matrix J J (rings w).finiteHomogeneous),
            let toV := complexPointULiftToBetti (W w).over
            let v := fun j => toV (basis j).val
            let embed := LinearMap.lTensor S (toV.toLinearMap.comp U.subtype)
            IsScalarExtensionMatrix (k := ℂ) κ v (fun l j => (K l j).val) →
              (∀ j, E ((1 : S) ⊗ₜ[ℂ] v j) = ∑ l, ψ (K l j) ⊗ₜ[ℂ] v l) ∧
              (∀ x ∈ LinearMap.range embed, E x ∈ LinearMap.range embed) ∧
              ∃ F : (S ⊗[ℂ] U) →ₗ[S] (S ⊗[ℂ] U),
                (∀ x, E (embed x) = embed (F x)) ∧
                (∀ l j, ((basis.baseChange S).repr (F (basis.baseChange S j)) l) = ψ (K l j))
    compare 0 ψt sYt.1.1 sYt.1.2 := by
  intro W B S 𝔸 HC e rings tc toCompletion 𝔰 lc emb energy bulkCoord compare
  exact translatedEulerCompare_of_novikovImage (W 0) (A 0) (hA 0) (s 0) (m 0) (hms 0)
      (φ 0) (deg 0) (hφ 0) (hunit 0) (hdeg2 0) (hdeg 0) (L 0) (φQ 0) (eQ 0) (hQ 0)
      Y (A 1) ψt hSource tc.2.2.2 𝔸 toCompletion σ₀ lc (N / 𝔰) emb bulkCoord heven
      sYt.1.1 sYt.1.2
      (translatedEulerSourceEntries Y Z I r hr hcodim A hA L φQ s m hms φ deg hφ hunit hdeg2 hdeg ψt
      eZ g ω NZ hNZ ℓY hℓY hiY ℓYt hℓYt hiYt db grading 𝒜 F hstruct gKir hKir hg eQ hQ hunitQ jQ hjQ hjdeg
      τA z a Q b hpres ops sYt hsYt D hXY H idx hidx0 hidxdeg hidxφ σ₀ N hN hdiv hFixed heven
      τ ς  pairing hPairing hParameters hSource hσ₀)

include hsYt hXY hidx0 hidxdeg hidxφ hN hdiv hFixed in
include hPairing hParameters hBase in
set_option cleanup.letToHave false in
/-- The Euler multiplication matrix of the base is carried entrywise to the common Laurent
Novikov ring, where it preserves the Hodge classes and the Hodge weight-two space. -/
theorem translatedEulerMatrices_base
    (hσ₀ : @IsBulkFreeSubstitution Acoef[Y,I,r,hr,hcodim,g,ω,ℓY,hℓY,ℓYt,hℓYt,db]
      _ _ τA _ _ db z a Q b ops σ₀
      (fun k => if ∃ α ∉ H 0, jQ 0 α = k then 0 else b k)) :
    let W := Varieties[Y,Z,I,r,hr,hcodim]
    let B := NovikovLaurent[Y,A 1]
    letI : CommRing B := TauCeti.NovikovSeries.instCommRing
    let S := MvPowerSeries (Fin (s 0 + 1)) B
    letI : CommRing S := MvPowerSeries.instCommRing
    letI : AddCommMonoid S := (inferInstance : Semiring S).toAddCommMonoid
    letI : SMul ℂ S := Algebra.toSMul
    letI : Module ℂ S := Algebra.toModule (R := ℂ) (A := S)
    letI : SMulCommClass ℂ S S := Algebra.to_smulCommClass (R := ℂ) (A := S)
    let 𝔸 := Acoef[Y,I,r,hr,hcodim,g,ω,ℓY,hℓY,ℓYt,hℓYt,db]
    let HC (w : Fin 3) := ⨁ j : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint (W w).over)) j
    let e (w : Fin 3) : Module.Basis (Fin (L w + 1)) ℂ (HC w) :=
      (quantumPoincareBasis (W w) (φQ w)).1
    let rings (w : Fin 3) := EulerRings[W w,A w,hA w,s w,m w,hms w,hdeg w]
    letI := (blowupLaurent ℂ (r : ℤ)).2.1
    letI := (blowupLaurent ℂ (r : ℤ)).2.2.1
    let tc := blowupTargetCompletion (K := ℂ) ℂ Y.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) g ω db
    let toCompletion := ((fun {U V : AlgCat ℂ} (i : U ≅ V) =>
        (i.toAlgEquiv : U ≃ₐ[ℂ] V)) (eqToIso (blowupTargetCompletion_eq (K := ℂ)
      ℂ Y.over I r hr hcodim (standardProjectiveLineScalingAction Base) g ω ℓY hℓY ℓYt hℓYt db)))
    let 𝔰 := ramificationIndex (r : ℤ) (Int.ofNat_le.mpr hr)
    let lc : ℤ → (blowupLaurent ℂ (r : ℤ)).1 →ₗ[ℂ] ℂ :=
      fun k => (blowupLaurent ℂ (r : ℤ)).2.2.2.2.1.2.2 0 k
    let emb : Effective[Y] →+ ((oneCycleGroup Y.over.left ⧸
      (⨅ U : InvertibleSheaf Y.over.left, (oneCyclePairing Y.over.hom U).ker)) ×
      (Fin 3 → ℤ)) :=
      (AddMonoidHom.inl _ (Fin 3 → ℤ)).comp (effectiveNumericalCurveClasses Y.structureMap).subtype
    let energy := energyOnEffectiveNumericalClasses Y.structureMap (A 1)
    let bulkCoord (i : Fin (s 0 + 1)) := jQ 0 (idx 0 i).1
    let compare (w : Fin 3) (ψ : (rings w).finiteHomogeneous →+* S)
        (t : Fin (L w + 1) → 𝔸)
        (star : (𝔸 ⊗[ℂ] HC w) →+ (𝔸 ⊗[ℂ] HC w) →+ (𝔸 ⊗[ℂ] HC w)) : Prop :=
      let c₁ : HC w := DirectSum.of _ 2 (complexifiedTangentChernClass (W w))
      let Euler := TensorProduct.comm ℂ (HC w) 𝔸 (pullbackEulerField 𝔸 c₁ (e w) (eQ w) t)
      let κ := restrictedQuantumEulerOperator (W w) (A w) (hA w) (s w) (m w) (hms w)
        (φ w) (deg w) (hφ w) (hunit w) (hdeg2 w) (hdeg w) (L w) (e w)
      let represents (M : Matrix (Fin (L w + 1)) (Fin (L w + 1)) S) :=
        ∀ l j, IsNovikovImage (QW := tc.1) (degM := tc.2.1) (wt := tc.2.2.1) (d := db)
          tc.2.2.2 lc (N / 𝔰) emb energy bulkCoord heven
          (toCompletion (σ₀ (((e w).baseChange 𝔸).repr
            (star Euler ((1 : 𝔸) ⊗ₜ[ℂ] e w j)) l))) (M l j)
      (∃ M, represents M) ∧ ∀ M, represents M →
        let E : Module.End S (S ⊗[ℂ] HC w) := Matrix.toLin ((e w).baseChange S) ((e w).baseChange S) M
        ∀ (weightTwo : Bool) (J : Type) [Fintype J],
          let U := if weightTwo then (hodgeClassSpaces (W w)).1.2
            else (hodgeClassSpaces (W w)).1.1
          ∀ (basis : Module.Basis J ℂ U) (K : Matrix J J (rings w).finiteHomogeneous),
            let toV := complexPointULiftToBetti (W w).over
            let v := fun j => toV (basis j).val
            let embed := LinearMap.lTensor S (toV.toLinearMap.comp U.subtype)
            IsScalarExtensionMatrix (k := ℂ) κ v (fun l j => (K l j).val) →
              (∀ j, E ((1 : S) ⊗ₜ[ℂ] v j) = ∑ l, ψ (K l j) ⊗ₜ[ℂ] v l) ∧
              (∀ x ∈ LinearMap.range embed, E x ∈ LinearMap.range embed) ∧
              ∃ F : (S ⊗[ℂ] U) →ₗ[S] (S ⊗[ℂ] U),
                (∀ x, E (embed x) = embed (F x)) ∧
                (∀ l j, ((basis.baseChange S).repr (F (basis.baseChange S j)) l) = ψ (K l j))
    compare 1 (ψy.comp (Subring.inclusion (rings 1).finiteHomogeneous_le_polynomial))
      D.1.1.1 D.1.1.2 := by
  intro W B S 𝔸 HC e rings tc toCompletion 𝔰 lc emb energy bulkCoord compare
  exact translatedEulerCompare_of_novikovImage_polynomial (W 1) (A 1) (hA 1) (s 1) (m 1) (hms 1)
      (φ 1) (deg 1) (hφ 1) (hunit 1) (hdeg2 1) (hdeg 1) (L 1) (φQ 1) (eQ 1) (hQ 1)
      Y (A 1) ψy hBase tc.2.2.2 𝔸 toCompletion σ₀ lc (N / 𝔰) emb bulkCoord heven
      D.1.1.1 D.1.1.2
      (translatedEulerBaseEntries Y Z I r hr hcodim A hA L φQ s m hms φ deg hφ hunit hdeg2 hdeg ψy
      eZ g ω NZ hNZ ℓY hℓY hiY ℓYt hℓYt hiYt db grading 𝒜 F hstruct gKir hKir hg eQ hQ hunitQ jQ hjQ hjdeg
      τA z a Q b hpres ops sYt hsYt D hXY H idx hidx0 hidxdeg hidxφ σ₀ N hN hdiv hFixed heven
      τ ς cy pairing hPairing hParameters hBase hσ₀)

include hsYt hXY hidx0 hidxdeg hidxφ hN hdiv hFixed in
include hPairing hParameters hCenter in
set_option cleanup.letToHave false in
/-- The Euler multiplication matrix of each center branch is carried entrywise to the common
Laurent Novikov ring, where it preserves the Hodge classes and the Hodge weight-two space. -/
theorem translatedEulerMatrices_center
    (hσ₀ : @IsBulkFreeSubstitution Acoef[Y,I,r,hr,hcodim,g,ω,ℓY,hℓY,ℓYt,hℓYt,db]
      _ _ τA _ _ db z a Q b ops σ₀
      (fun k => if ∃ α ∉ H 0, jQ 0 α = k then 0 else b k)) (j : Fin (r - 1)) :
    let W := Varieties[Y,Z,I,r,hr,hcodim]
    let B := NovikovLaurent[Y,A 1]
    letI : CommRing B := TauCeti.NovikovSeries.instCommRing
    let S := MvPowerSeries (Fin (s 0 + 1)) B
    letI : CommRing S := MvPowerSeries.instCommRing
    letI : AddCommMonoid S := (inferInstance : Semiring S).toAddCommMonoid
    letI : SMul ℂ S := Algebra.toSMul
    letI : Module ℂ S := Algebra.toModule (R := ℂ) (A := S)
    letI : SMulCommClass ℂ S S := Algebra.to_smulCommClass (R := ℂ) (A := S)
    let 𝔸 := Acoef[Y,I,r,hr,hcodim,g,ω,ℓY,hℓY,ℓYt,hℓYt,db]
    let HC (w : Fin 3) := ⨁ j : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint (W w).over)) j
    let e (w : Fin 3) : Module.Basis (Fin (L w + 1)) ℂ (HC w) :=
      (quantumPoincareBasis (W w) (φQ w)).1
    let rings (w : Fin 3) := EulerRings[W w,A w,hA w,s w,m w,hms w,hdeg w]
    letI := (blowupLaurent ℂ (r : ℤ)).2.1
    letI := (blowupLaurent ℂ (r : ℤ)).2.2.1
    let tc := blowupTargetCompletion (K := ℂ) ℂ Y.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) g ω db
    let toCompletion := ((fun {U V : AlgCat ℂ} (i : U ≅ V) =>
        (i.toAlgEquiv : U ≃ₐ[ℂ] V)) (eqToIso (blowupTargetCompletion_eq (K := ℂ)
      ℂ Y.over I r hr hcodim (standardProjectiveLineScalingAction Base) g ω ℓY hℓY ℓYt hℓYt db)))
    let 𝔰 := ramificationIndex (r : ℤ) (Int.ofNat_le.mpr hr)
    let lc : ℤ → (blowupLaurent ℂ (r : ℤ)).1 →ₗ[ℂ] ℂ :=
      fun k => (blowupLaurent ℂ (r : ℤ)).2.2.2.2.1.2.2 0 k
    let emb : Effective[Y] →+ ((oneCycleGroup Y.over.left ⧸
      (⨅ U : InvertibleSheaf Y.over.left, (oneCyclePairing Y.over.hom U).ker)) ×
      (Fin 3 → ℤ)) :=
      (AddMonoidHom.inl _ (Fin 3 → ℤ)).comp (effectiveNumericalCurveClasses Y.structureMap).subtype
    let energy := energyOnEffectiveNumericalClasses Y.structureMap (A 1)
    let bulkCoord (i : Fin (s 0 + 1)) := jQ 0 (idx 0 i).1
    let compare (w : Fin 3) (ψ : (rings w).finiteHomogeneous →+* S)
        (t : Fin (L w + 1) → 𝔸)
        (star : (𝔸 ⊗[ℂ] HC w) →+ (𝔸 ⊗[ℂ] HC w) →+ (𝔸 ⊗[ℂ] HC w)) : Prop :=
      let c₁ : HC w := DirectSum.of _ 2 (complexifiedTangentChernClass (W w))
      let Euler := TensorProduct.comm ℂ (HC w) 𝔸 (pullbackEulerField 𝔸 c₁ (e w) (eQ w) t)
      let κ := restrictedQuantumEulerOperator (W w) (A w) (hA w) (s w) (m w) (hms w)
        (φ w) (deg w) (hφ w) (hunit w) (hdeg2 w) (hdeg w) (L w) (e w)
      let represents (M : Matrix (Fin (L w + 1)) (Fin (L w + 1)) S) :=
        ∀ l j, IsNovikovImage (QW := tc.1) (degM := tc.2.1) (wt := tc.2.2.1) (d := db)
          tc.2.2.2 lc (N / 𝔰) emb energy bulkCoord heven
          (toCompletion (σ₀ (((e w).baseChange 𝔸).repr
            (star Euler ((1 : 𝔸) ⊗ₜ[ℂ] e w j)) l))) (M l j)
      (∃ M, represents M) ∧ ∀ M, represents M →
        let E : Module.End S (S ⊗[ℂ] HC w) := Matrix.toLin ((e w).baseChange S) ((e w).baseChange S) M
        ∀ (weightTwo : Bool) (J : Type) [Fintype J],
          let U := if weightTwo then (hodgeClassSpaces (W w)).1.2
            else (hodgeClassSpaces (W w)).1.1
          ∀ (basis : Module.Basis J ℂ U) (K : Matrix J J (rings w).finiteHomogeneous),
            let toV := complexPointULiftToBetti (W w).over
            let v := fun j => toV (basis j).val
            let embed := LinearMap.lTensor S (toV.toLinearMap.comp U.subtype)
            IsScalarExtensionMatrix (k := ℂ) κ v (fun l j => (K l j).val) →
              (∀ j, E ((1 : S) ⊗ₜ[ℂ] v j) = ∑ l, ψ (K l j) ⊗ₜ[ℂ] v l) ∧
              (∀ x ∈ LinearMap.range embed, E x ∈ LinearMap.range embed) ∧
              ∃ F : (S ⊗[ℂ] U) →ₗ[S] (S ⊗[ℂ] U),
                (∀ x, E (embed x) = embed (F x)) ∧
                (∀ l j, ((basis.baseChange S).repr (F (basis.baseChange S j)) l) = ψ (K l j))
    compare 2 ((ψz j).comp (Subring.inclusion (rings 2).finiteHomogeneous_le_polynomial))
      (D.2.1 j).1.1 (D.2.1 j).1.2 := by
  intro W B S 𝔸 HC e rings tc toCompletion 𝔰 lc emb energy bulkCoord compare
  exact translatedEulerCompare_of_novikovImage_polynomial (W 2) (A 2) (hA 2) (s 2) (m 2) (hms 2)
      (φ 2) (deg 2) (hφ 2) (hunit 2) (hdeg2 2) (hdeg 2) (L 2) (φQ 2) (eQ 2) (hQ 2)
      Y (A 1) (ψz j) (hCenter j) tc.2.2.2 𝔸 toCompletion σ₀ lc (N / 𝔰) emb bulkCoord heven
      (D.2.1 j).1.1 (D.2.1 j).1.2
      (translatedEulerCenterEntries Y Z I r hr hcodim A hA L φQ s m hms φ deg hφ hunit hdeg2 hdeg ψz
      eZ g ω NZ hNZ ℓY hℓY hiY ℓYt hℓYt hiYt db grading 𝒜 F hstruct gKir hKir hg eQ hQ hunitQ jQ hjQ hjdeg
      τA z a Q b hpres ops sYt hsYt D hXY H idx hidx0 hidxdeg hidxφ σ₀ N hN hdiv hFixed heven
      τ ς cz pairing hPairing hParameters hCenter hσ₀ j)

end

end HodgeAtoms
