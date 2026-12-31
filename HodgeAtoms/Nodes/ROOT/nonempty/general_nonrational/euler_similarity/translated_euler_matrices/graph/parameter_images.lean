module

public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Scheme.BlowUp.BlowUpAlong
public import Mathlib.LinearAlgebra.Charpoly.ToMatrix
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.base_map_injective.base_submersion.coefficient_landing.novikov_image
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.coefficient_rings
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

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.xy_free_clause.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_fixed_decomposition.blowup_target_completion_wt_facts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_resultant.specialization_images.base_image.initial_base_operator.hodge_restricted.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fourier_connection_intertwining.base_fourier_maps.child1.blowup_target_completion.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.translated_euler_matrices.graph.coordinate_support
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.translated_euler_matrices.graph.center_coordinates.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.translated_euler_matrices.graph.retained_image

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.translated_euler_matrices.graph.parameter_family

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.translated_euler_matrices.graph.presented_source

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

attribute [local irreducible] degreewiseBulkCoordinateCompletion degreewiseCompletionCanonicalMap
  natBulkGenerator
attribute [local irreducible] blowupCoefficientRings actualZBulkSeriesRing
attribute [local irreducible] admissibleSubstitution quantumPoincareBasis
attribute [local irreducible] admissibleParameterPullback Scheme.IdealSheafData.blowUp
attribute [local irreducible] equivariantCurveLattice laurentQuantumModules

attribute [local irreducible] oneCycleGroup blowupLaurent
attribute [local irreducible] coneBulkCoefficient IsNovikovImage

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
  (s : Fin 3 → ℕ)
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
  (σ₀ : Acoef[Y,I,r,hr,hcodim,g,ω,ℓY,hℓY,ℓYt,hℓYt,db] →ₐ[ℂ] Acoef[Y,I,r,hr,hcodim,g,ω,ℓY,hℓY,ℓYt,hℓYt,db])
  (N : ℕ)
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
  {MY : Type} [AddCommMonoid MY] (energy : MY →+ ℝ)
  (emb : MY →+ ((oneCycleGroup Y.over.left ⧸
    (⨅ U : InvertibleSheaf Y.over.left, (oneCyclePairing Y.over.hom U).ker)) × (Fin 3 → ℤ)))
  (liftBase : Effective[Y] → MY) (hLift : ∀ d, emb (liftBase d) = (d.val, 0))
  (τ : Fin (s 1 + 1) → MvPowerSeries (Fin (s 0 + 1)) (TauCeti.NovikovSeries (LaurentSeries ℂ) MY energy))
  (ς : Fin (r - 1) → Fin (s 2 + 1) → MvPowerSeries (Fin (s 0 + 1)) (TauCeti.NovikovSeries (LaurentSeries ℂ) MY energy))
  (hParameters :
    letI := (blowupLaurent ℂ (r : ℤ)).2.1
    letI := (blowupLaurent ℂ (r : ℤ)).2.2.1
    let tc := blowupTargetCompletion (K := ℂ) ℂ Y.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) g ω db
    let e := ((fun {A B : AlgCat ℂ} (i : A ≅ B) => (i.toAlgEquiv : A ≃ₐ[ℂ] B)) (eqToIso (blowupTargetCompletion_eq (K := ℂ) ℂ Y.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) g ω ℓY hℓY ℓYt hℓYt db)))
    let lc : ℤ → (blowupLaurent ℂ (r : ℤ)).1 →ₗ[ℂ] ℂ :=
      fun k => (blowupLaurent ℂ (r : ℤ)).2.2.2.2.1.2.2 0 k
    let 𝔰 := ramificationIndex (r : ℤ) (Int.ofNat_le.mpr hr)
    let bulkCoord (i : Fin (s 0 + 1)) := jQ 0 (idx 0 i).1
    (∀ i, IsNovikovImage (QW := tc.1) (degM := tc.2.1) (wt := tc.2.2.1) (d := db)
        tc.2.2.2 lc (N / 𝔰) emb energy bulkCoord heven
        (e (σ₀ (D.1.1.1 (idx 1 i).1))) (τ i)) ∧
      (∀ j i, IsNovikovImage (QW := tc.1) (degM := tc.2.1) (wt := tc.2.2.1) (d := db)
        tc.2.2.2 lc (N / 𝔰) emb energy bulkCoord heven
        (e ((D.2.1 j).1.1 (idx 2 i).1)) (ς j i)))
include hsYt hXY hFixed hLift hParameters in
set_option cleanup.letToHave false in
/-- The source, base and center parameters have the prescribed images in the Novikov graph,
and restriction by the bulk substitution preserves its coefficient readings. -/
theorem translatedEulerParameterImages
    (hσ₀ : @IsBulkFreeSubstitution Acoef[Y,I,r,hr,hcodim,g,ω,ℓY,hℓY,ℓYt,hℓYt,db]
      _ _ τA _ _ db z a Q b ops σ₀
      (fun k => if ∃ α ∉ H 0, jQ 0 α = k then 0 else b k)) :
    let B := (TauCeti.NovikovSeries (LaurentSeries ℂ) MY energy)
    letI : CommRing B := TauCeti.NovikovSeries.instCommRing
    let S := MvPowerSeries (Fin (s 0 + 1)) B
    letI : CommRing S := MvPowerSeries.instCommRing
    letI : AddCommMonoid S := (inferInstance : Semiring S).toAddCommMonoid
    letI : SMul ℂ S := Algebra.toSMul
    letI : Module ℂ S := Algebra.toModule (R := ℂ) (A := S)
    letI : SMulCommClass ℂ S S := Algebra.to_smulCommClass (R := ℂ) (A := S)
    let 𝔸 := Acoef[Y,I,r,hr,hcodim,g,ω,ℓY,hℓY,ℓYt,hℓYt,db]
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
    let bulkCoord (i : Fin (s 0 + 1)) := jQ 0 (idx 0 i).1
    let ret (w : Fin 3) : Fin (s w + 1) ↪ Fin (L w + 1) :=
      ⟨fun i => (idx w i).val, fun _ _ h => (idx w).injective (Subtype.ext h)⟩
    let mon (J : Fin (s 0 + 1) →₀ ℕ) := J.mapDomain (fun i => (⟨bulkCoord i, heven i⟩ :
    {a : {n : ℕ // 0 < n} // Even (db a)}))

    ∀ (ρ : (blowupLaurent ℂ (r : ℤ)).1 →+* LaurentSeries ℂ),
      (∀ y k, (ρ y).coeff k = if (↑(N / 𝔰) : ℤ) ∣ k then lc (k / ↑(N / 𝔰)) y else 0) →
      Function.Injective emb → Function.Injective bulkCoord → 0 < N / 𝔰 →
      ∀ G : Subalgebra ℂ (𝔸 × S),
      (∀ x y, (x,y) ∈ G ↔
        (∀ (c : tc.1) (J : Fin (s 0 + 1) →₀ ℕ), (∀ β, c.val ≠ emb β) →
          ρ (coneBulkCoefficient (d := db) tc.2.2.2 c (mon J, ∅) (toCompletion x)) = 0) ∧
          IsNovikovImage (QW := tc.1) (degM := tc.2.1) (wt := tc.2.2.1) (d := db)
          tc.2.2.2 lc (N / 𝔰) emb energy bulkCoord heven (toCompletion x) y) →
      (∀ (x : 𝔸) (y : S), (x,y) ∈ G →
        IsNovikovImage (QW := tc.1) (degM := tc.2.1) (wt := tc.2.2.1) (d := db)
          tc.2.2.2 lc (N / 𝔰) emb energy bulkCoord heven (toCompletion (σ₀ x)) y) ∧
      ((∀ i, (sYt.1.1 (ret 0 i), MvPowerSeries.X i) ∈ G) ∧
        (∀ i, i ∉ Set.range (ret 0) → (sYt.1.1 i, 0) ∈ G)) ∧
      (∀ i, (D.1.1.1 (ret 1 i), τ i) ∈ G) ∧
      (∀ i, i ∉ Set.range (ret 1) → (D.1.1.1 i, 0) ∈ G) ∧
      (∀ j i, ((D.2.1 j).1.1 (ret 2 i), ς j i) ∈ G) ∧
      (∀ j i, i ∉ Set.range (ret 2) → ((D.2.1 j).1.1 i, 0) ∈ G) := by
  intro B S 𝔸 tc toCompletion 𝔰 lc bulkCoord ret mon ρ hρ hi hbulk hm G hG
  let := (blowupLaurent ℂ (r : ℤ)).2.1
  let := (blowupLaurent ℂ (r : ℤ)).2.2.1
  let : TopologicalSpace 𝔸 := τA
  let : CommRing B := TauCeti.NovikovSeries.instCommRing
  let : CommRing S := MvPowerSeries.instCommRing
  let : AddCommMonoid S := (inferInstance : Semiring S).toAddCommMonoid
  let : SMul ℂ S := Algebra.toSMul
  let : Module ℂ S := Algebra.toModule (R := ℂ) (A := S)
  let : SMulCommClass ℂ S S := Algebra.to_smulCommClass (R := ℂ) (A := S)
  have off (w : Fin 3) (l : Fin (L w + 1)) (hl : l ∉ Set.range (ret w)) : l ∉ H w := by
    intro h
    exact hl ⟨(idx w).symm ⟨l, h⟩, congrArg Subtype.val ((idx w).apply_symm_apply ⟨l, h⟩)⟩
  have hgen := centerLaurentPresentedBulkCoordinate_eq Y Z I eZ r hr hcodim g ω NZ hNZ
    ℓY hℓY ℓYt hℓYt db (A 2) (hA 2) (L 2) (φQ 2) (eQ 2) (hQ 2) (hunitQ 2)
    (jQ 2) (hjQ 2) (hjdeg 2) τA z a Q b hpres
  have hsrc := novikovGraph_presentedSource (GS := (blowupLaurent ℂ (r : ℤ)).2.2.2.1)
    (A := 𝔸) (MY := MY) (σ := Fin (s 0 + 1)) (QW := tc.1) (degM := tc.2.1) (wt := tc.2.2.1)
    (d := db) tc.2.2.2 toCompletion lc (N / 𝔰) ρ hρ emb hi energy bulkCoord heven G hG hm
    (ret 0) sYt.1.1 b (jQ 0) (hjQ 0) hgen hsYt hbulk (fun _ => rfl)
  have hoff (c : tc.1) (hc : ¬ ∃ β, c.val = emb β) :
      ¬ ∃ d : Effective[Y], c.val = (d.val, 0) := by
    rintro ⟨d, hd⟩
    exact hc ⟨liftBase d, hd.trans (hLift d).symm⟩
  have hxy := (IritaniXYFreeClause_iff Y Z I eZ r hr hcodim g ω NZ hNZ ℓY hℓY hiY ℓYt hℓYt hiYt db
    grading 𝒜 F gKir hKir (A 1) (hA 1) (A 0) (hA 0)
    (L 1) (φQ 1) (eQ 1) (hQ 1) (hunitQ 1) (jQ 1) (hjQ 1) (hjdeg 1)
    (L 0) (φQ 0) (eQ 0) (hQ 0) (hunitQ 0) (jQ 0) (hjQ 0) (hjdeg 0)
    (A 2) (hA 2) (L 2) (φQ 2) (eQ 2) (hQ 2) (hunitQ 2) (jQ 2) (hjQ 2) (hjdeg 2)
    τA z a Q b hpres ops hg hstruct D).mp hXY
  have hc := (blowupTargetCompletion_wt_facts Y Z I eZ r hr hcodim g ω NZ hNZ
    ℓY hℓY ℓYt hℓYt db (A 2) (hA 2) (L 2) (φQ 2) (eQ 2) (hQ 2) (hunitQ 2)
    (jQ 2) (hjQ 2) (hjdeg 2) τA z a Q b hpres).2
  have hsupport := eulerSupport_of_coordinateDerivations Y I r hr hcodim g ω db gKir hg
    Acoef[Y,I,r,hr,hcodim,g,ω,ℓY,hℓY,ℓYt,hℓYt,db] τA z a Q b hc (blowupTargetCompletion_eq (K := ℂ) ℂ Y.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) g ω ℓY hℓY ℓYt hℓYt db) ops
  have hrestrict := retainedNovikovImage Y Z I eZ r hr hcodim g ω NZ hNZ ℓY hℓY ℓYt hℓYt db
    (A 2) (hA 2) (L 2) (φQ 2) (eQ 2) (hQ 2) (hunitQ 2) (jQ 2) (hjQ 2) (hjdeg 2)
    τA z a Q b hpres ops (H 0) (idx 0) (jQ 0) (hjQ 0) heven σ₀ hσ₀ emb energy (N / 𝔰)
  have hy (i : Fin (L 1 + 1)) := hsupport (D.1.1.1 i) (fun χ hχ => (hxy χ hχ).1 i)
  have hz (j : Fin (r-1)) (i : Fin (L 2 + 1)) :=
    hsupport ((D.2.1 j).1.1 i) (fun χ hχ => (hxy χ hχ).2.1 j i)
  have fam {J K : Type} (inc : J ↪ K) := novikovGraph_parameterFamily (GS := (blowupLaurent ℂ (r : ℤ)).2.2.2.1)
    (A := 𝔸) (MY := MY) (σ := Fin (s 0 + 1)) (QW := tc.1)
    (degM := tc.2.1) (wt := tc.2.2.1) (d := db) tc.2.2.2 toCompletion lc (N / 𝔰)
    ρ hρ emb energy bulkCoord heven G hG σ₀ hrestrict inc
  have base := fam (ret 1) D.1.1.1 τ
    (fun i c h J k => hy i c (hoff c h) (mon J, ∅) 0 k) hParameters.1
    (fun i hi => IsHodgeRestrictedDecomposition.kill_of_not_mem hFixed i (off 1 i hi))
  have center (j : Fin (r-1)) := fam (ret 2) (D.2.1 j).1.1 (ς j)
    (fun i c h J k => hz j i c (hoff c h) (mon J, ∅) 0 k)
    (fun i => (hrestrict _ _).mpr (hParameters.2 j i))
    (fun i hi => IsHodgeRestrictedDecomposition.kill_center_of_not_mem hFixed j i (off 2 i hi))
  exact ⟨fun x y h => (hrestrict x y).mpr ((hG x y).mp h).2, hsrc, base.1, base.2,
    fun j => (center j).1, fun j => (center j).2⟩

end
end HodgeAtoms
