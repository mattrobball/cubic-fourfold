module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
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

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.translated_euler_matrices
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_fixed_decomposition.restricted_decomposition.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.v1.final_assembly
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.v1.hodge_euler_matrix_exists

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped DirectSum TensorProduct Classical MonObj AlgebraicGeometry BigOperators
open HodgeAtoms.TwistInvariance

namespace HodgeAtoms

open scoped Matrix in
/-- A square matrix becomes, after a base change to one power series ring, similar to a block diagonal
matrix with a base block and `k` copies of a centre block, and the characteristic polynomials
satisfy the corresponding product identity. -/
private noncomputable abbrev EulerBlockForm {n : ℕ} {NY : Type} [AddCommMonoid NY] {eY : NY →+ ℝ}
    {Rt Ry Rz : Type} [CommRing Rt] [CommRing Ry] [CommRing Rz] {k : ℕ}
    {JH0 JH1 JH2 : Type} [Fintype JH0] [DecidableEq JH0]
    [Fintype JH1] [DecidableEq JH1] [Fintype JH2] [DecidableEq JH2]
    (M0 : Matrix JH0 JH0 Rt) (M1 : Matrix JH1 JH1 Ry) (M2 : Matrix JH2 JH2 Rz)
    (ψt : Rt →+* MvPowerSeries (Fin n) (TauCeti.NovikovSeries (LaurentSeries ℂ) NY eY))
    (ψy : Ry →+* MvPowerSeries (Fin n) (TauCeti.NovikovSeries (LaurentSeries ℂ) NY eY))
    (ψz : Fin k → Rz →+* MvPowerSeries (Fin n) (TauCeti.NovikovSeries (LaurentSeries ℂ) NY eY)) :
    Prop :=
  let B := TauCeti.NovikovSeries (LaurentSeries ℂ) NY eY
  letI : CommRing B := TauCeti.NovikovSeries.instCommRing
  let S := MvPowerSeries (Fin n) B
  letI : CommRing S := MvPowerSeries.instCommRing
  (∃ e : (JH0 → S) ≃ₗ[S] ((JH1 ⊕ (JH2 × Fin k)) → S),
      e.conj (M0.map ψt).mulVecLin =
        (Matrix.fromBlocks (M1.map ψy) 0 0
          (Matrix.blockDiagonal fun j => M2.map (ψz j))).mulVecLin) ∧
    M0.charpoly.map ψt = M1.charpoly.map ψy * (∏ j, M2.charpoly.map (ψz j))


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
/-- A transparent name for the two compatibility equations for a finite homogeneous
Euler matrix on either the complexified rational Hodge classes or the weight-two space.
The equations identify its operator and characteristic polynomial after inclusion. -/
noncomputable abbrev IsHodgeEulerMatrix
    (X : SmoothProjectiveComplexVariety) (A : InvertibleSheaf X.scheme)
    (hA : IsAmple X.scheme A) (s m : ℕ) (hms : m ≤ s)
    (φ : Module.Basis (Fin (s + 1)) ℂ (hodgeClassSpaces X).1.1)
    (deg : Fin (s + 1) → ℕ)
    (hφ : ∀ j, ∃ (p : ℕ)
      (u : HodgeStructure.Pure.hodgeClasses p (pureHodgeStructureDegree X p)),
      deg j = 2 * p ∧
        (φ j).val = DirectSum.of _ (2 * p) ((complexCoefficients X.analyticPoint (2 * p)).1.1 u))
    (hunit : (φ 0).val = DirectSum.of _ 0
      (((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) 0).mapIso
        (singularCochainULiftIso ℂ (TopCat.of X.analyticPoint)).1).inv.hom
          (TopCat.singularCohomologyZeroOne (k := ℂ) (TopCat.of X.analyticPoint))))
    (hdeg2 : ∀ i : Fin (s + 1), 1 ≤ i.val → i.val ≤ m → deg i = 2)
    (hdeg : ∀ i : Fin (s + 1), m < i.val → ∃ k : ℕ, 2 ≤ k ∧ deg i = 2 * k)
    (L : ℕ)
    (e : Module.Basis (Fin (L + 1)) ℂ
      (⨁ j : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint X.over)) j))
    (weightTwo : Bool) {JH : Type} [Fintype JH] [DecidableEq JH]
    (basis : Module.Basis JH ℂ
      (show Submodule ℂ _ from
        if weightTwo then (hodgeClassSpaces X).1.2 else (hodgeClassSpaces X).1.1))
    (M : Matrix JH JH (EulerRings[X,A,hA,s,m,hms,hdeg]).finiteHomogeneous) : Prop :=
  let HC := ⨁ j : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint X.over)) j
  let completed := TauCeti.NovikovSeries (MvPowerSeries (Option {i : Fin (s + 1) // m < i.val}) ℂ)
    Effective[X] (energyOnEffectiveNumericalClasses X.structureMap A)
  let R := (EulerRings[X,A,hA,s,m,hms,hdeg]).finiteHomogeneous
  let κ := restrictedQuantumEulerOperator X A hA s m hms φ deg hφ hunit hdeg2 hdeg L e
  let κ' := scalarFirstEulerOperator X A hA s m hms φ deg hφ hunit hdeg2 hdeg L e
  let hκ := scalarFirstEulerOperator_invariant X A hA s m hms φ deg hφ hunit hdeg2 hdeg L e
  let invariantSpace : {U : Submodule ℂ HC //
      ∀ x ∈ U.baseChange completed, κ' x ∈ U.baseChange completed} :=
    if weightTwo then ⟨(transportedHodgeSpaces X).2, hκ.2⟩
    else ⟨(transportedHodgeSpaces X).1, hκ.1⟩
  letI : FiniteDimensional ℂ HC := Module.Finite.of_basis e
  IsScalarExtensionMatrix (k := ℂ) κ (fun j => complexPointULiftToBetti X.over (basis j).val)
    (M.map R.subtype) ∧
  M.charpoly.map R.subtype =
    baseChangeCharpoly (K := ℂ) (R := completed) (V := HC)
      invariantSpace.val κ' invariantSpace.property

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

set_option cleanup.letToHave false in
/-- The block similarity and characteristic-polynomial identity on the specified Hodge
subspace over the common coefficient ring. The choice `false` gives the complexified
rational Hodge classes, and `true` gives the Hodge weight-two space. The restricted
matrices lift the intrinsic Euler operators and polynomials. The abbreviation is a
transparent name for this quantified comparison. -/
noncomputable abbrev HodgeEulerBlockFactorization
    (_eZ : Z.over ≅ Over.mk (I.subschemeι ≫ Y.over.hom)) (weightTwo : Bool) : Prop :=
  let W := Varieties[Y,Z,I,r,hr,hcodim]
  let B := NovikovLaurent[Y,A 1]
  letI : CommRing B := TauCeti.NovikovSeries.instCommRing
  let S := MvPowerSeries (Fin (s 0 + 1)) B
  letI : CommRing S := MvPowerSeries.instCommRing
  let J := Fin (r - 1)
  let rings (w : Fin 3) := EulerRings[W w,A w,hA w,s w,m w,hms w,hdeg w]
  let R (w : Fin 3) := (rings w).finiteHomogeneous
  let inc (w : Fin 3) := Subring.inclusion (rings w).finiteHomogeneous_le_polynomial
  let ψyR := ψy.comp (inc 1)
  let ψzR := fun j => (ψz j).comp (inc 2)
  let subspace (w : Fin 3) :=
    if weightTwo then (hodgeClassSpaces (W w)).1.2 else (hodgeClassSpaces (W w)).1.1
  ∀ (JH : Fin 3 → Type) [∀ w, Fintype (JH w)] [∀ w, DecidableEq (JH w)]
    (basis : ∀ w, Module.Basis (JH w) ℂ (subspace w)),
    ∃ M : ∀ w, Matrix (JH w) (JH w) (R w),
      (∀ w, IsHodgeEulerMatrix (W w) (A w) (hA w) (s w) (m w) (hms w)
        (φ w) (deg w) (hφ w) (hunit w) (hdeg2 w) (hdeg w) (L w)
        (quantumPoincareBasis (W w) (φQ w)).1 weightTwo (basis w) (M w)) ∧
      (∃ e : (JH 0 → S) ≃ₗ[S] ((JH 1 ⊕ (JH 2 × J)) → S),
        e.conj ((M 0).map ψt).mulVecLin =
          (Matrix.fromBlocks ((M 1).map ψyR) 0 0
            (Matrix.blockDiagonal fun j => (M 2).map (ψzR j))).mulVecLin) ∧
      (M 0).charpoly.map ψt =
        (M 1).charpoly.map ψyR * (∏ j, (M 2).charpoly.map (ψzR j))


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
  (hb : ∀ i, b i ∈ grading (2 - (db i : ℤ), (db i : ZMod 2)))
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
  (hConn : IritaniConnectionClause Y Z I eZ r hr hcodim g ω NZ hNZ ℓY hℓY hiY ℓYt hℓYt hiYt db
      grading 𝒜 F gKir hKir (A 1) (hA 1) (A 0) (hA 0)
      (L 1) (φQ 1) (eQ 1) (hQ 1) (hunitQ 1) (jQ 1) (hjQ 1) (hjdeg 1)
      (L 0) (φQ 0) (eQ 0) (hQ 0) (hunitQ 0) (jQ 0) (hjQ 0) (hjdeg 0)
      (A 2) (hA 2) (L 2) (φQ 2) (eQ 2) (hQ 2) (hunitQ 2) (jQ 2) (hjQ 2) (hjdeg 2)
      τA z a Q b hpres ops hb sYt hg hstruct D)
  (hXY : IritaniXYFreeClause Y Z I eZ r hr hcodim g ω NZ hNZ ℓY hℓY hiY ℓYt hℓYt hiYt db
      grading 𝒜 F gKir hKir (A 1) (hA 1) (A 0) (hA 0)
      (L 1) (φQ 1) (eQ 1) (hQ 1) (hunitQ 1) (jQ 1) (hjQ 1) (hjdeg 1)
      (L 0) (φQ 0) (eQ 0) (hQ 0) (hunitQ 0) (jQ 0) (hjQ 0) (hjdeg 0)
      (A 2) (hA 2) (L 2) (φQ 2) (eQ 2) (hQ 2) (hunitQ 2) (jQ 2) (hjQ 2) (hjdeg 2)
      τA z a Q b hpres ops hg hstruct D)
  (n : ℕ) (hn : SmoothOfRelativeDimension n Y.over.hom)
  (hnZ : SmoothOfRelativeDimension (n - r) (I.subschemeι ≫ Y.over.hom)) (hrn : r ≤ n)
  (hEquiv : IritaniHodgeEquivariance Y Z I eZ r hr hcodim g ω NZ hNZ ℓY hℓY hiY ℓYt hℓYt hiYt db
      grading 𝒜 F gKir hKir (A 1) (hA 1) (A 0) (hA 0)
      (L 1) (φQ 1) (eQ 1) (hQ 1) (hunitQ 1) (jQ 1) (hjQ 1) (hjdeg 1)
      (L 0) (φQ 0) (eQ 0) (hQ 0) (hunitQ 0) (jQ 0) (hjQ 0) (hjdeg 0)
      (A 2) (hA 2) (L 2) (φQ 2) (eQ 2) (hQ 2) (hunitQ 2) (jQ 2) (hjQ 2) (hjdeg 2)
      τA z a Q b ops n hn hnZ hrn hg hstruct D)
  (H : ∀ w, Finset (Fin (L w + 1)))
  (hH : ∀ w, IsHodgeAdaptedBasis (Varieties[Y,Z,I,r,hr,hcodim] w) (φQ w) (H w))
  (idx : ∀ w, Fin (s w + 1) ≃ H w)
  (hidx0 : ∀ w, (idx w 0).1 = 0)
  (hidxdeg : ∀ w i, eQ w (idx w i).1 = deg w i)
  (hidxφ : ∀ w i, (quantumPoincareBasis (Varieties[Y,Z,I,r,hr,hcodim] w) (φQ w)).1 (idx w i).1 =
      complexPointULiftToBetti (Varieties[Y,Z,I,r,hr,hcodim] w).over (φ w i).val)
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
        (ς j ∘ bulkIdx) (ς j ∘ divIdx) (cz j) (ψz j)))

attribute [-instance] Subring.toCommRing in
open scoped Matrix in
/-- The block form for three members of one family of coefficient rings, with the ring structures
as they are found on the concrete Euler rings. -/
private def EulerBlockFormOfRings {n k : ℕ} {NY : Type} [AddCommMonoid NY] {eY : NY →+ ℝ}
    {I N : Fin 3 → Type} [∀ w, Fintype (I w)] [∀ w, AddCommMonoid (N w)]
    {en : ∀ w, N w →+ ℝ} {cd : ∀ w, N w →+ ℤ} {vw : ∀ w, I w → ℤ}
    (rings : ∀ w, CoefficientRingsData (N w) (I w) ℂ (en w) (cd w) (vw w))
    {JH : Fin 3 → Type} [∀ w, Fintype (JH w)] [∀ w, DecidableEq (JH w)]
    (M : ∀ w, Matrix (JH w) (JH w) (rings w).finiteHomogeneous)
    (ψt : @RingHom (rings 0).finiteHomogeneous (MvPowerSeries (Fin n) (TauCeti.NovikovSeries (LaurentSeries ℂ) NY eY))
      (SubringClass.toNonAssocRing (rings 0).finiteHomogeneous).toNonAssocSemiring _)
    (ψy : @RingHom (rings 1).finiteHomogeneous (MvPowerSeries (Fin n) (TauCeti.NovikovSeries (LaurentSeries ℂ) NY eY))
      (SubringClass.toNonAssocRing (rings 1).finiteHomogeneous).toNonAssocSemiring _)
    (ψz : Fin k → @RingHom (rings 2).finiteHomogeneous (MvPowerSeries (Fin n) (TauCeti.NovikovSeries (LaurentSeries ℂ) NY eY))
      (SubringClass.toNonAssocRing (rings 2).finiteHomogeneous).toNonAssocSemiring _) : Prop :=
    let B := TauCeti.NovikovSeries (LaurentSeries ℂ) NY eY
    letI : CommRing B := TauCeti.NovikovSeries.instCommRing
    let S := MvPowerSeries (Fin n) B
    letI : CommRing S := MvPowerSeries.instCommRing
    let J := Fin k
    (∃ e : (JH 0 → S) ≃ₗ[S] ((JH 1 ⊕ (JH 2 × J)) → S),
        e.conj ((M 0).map ψt).mulVecLin =
          (Matrix.fromBlocks ((M 1).map ψy) 0 0
            (Matrix.blockDiagonal fun j => (M 2).map (ψz j))).mulVecLin) ∧
      (M 0).charpoly.map ψt =
        (M 1).charpoly.map ψy * (∏ j, (M 2).charpoly.map (ψz j))

set_option cleanup.letToHave false in
/-- The block form for matrices of the restricted Euler operators of the blowup, the base and the centre. -/
private noncomputable abbrev HodgeEulerBlockForm
    (JH : Fin 3 → Type) [∀ w, Fintype (JH w)] [∀ w, DecidableEq (JH w)]
    (M : ∀ w, Matrix (JH w) (JH w)
      (EulerRings[(Varieties[Y,Z,I,r,hr,hcodim] w),A w,hA w,s w,m w,hms w,hdeg w]).finiteHomogeneous) : Prop :=
  let W := Varieties[Y,Z,I,r,hr,hcodim]
  let rings (w : Fin 3) := EulerRings[W w,A w,hA w,s w,m w,hms w,hdeg w]
  let inc (w : Fin 3) := Subring.inclusion (rings w).finiteHomogeneous_le_polynomial
  let ψyR := ψy.comp (inc 1)
  let ψzR := fun j => (ψz j).comp (inc 2)
  EulerBlockFormOfRings (n := s 0 + 1) (NY := Effective[Y]) (eY := energyOnEffectiveNumericalClasses Y.structureMap (A 1)) (k := r - 1)
    rings M ψt ψyR ψzR

set_option cleanup.letToHave false in
/-- The block form gives the block form for the family of the three Euler coefficient rings. -/
private theorem eulerBlockFormOfRings_of_blockForm
    (JH : Fin 3 → Type) [∀ w, Fintype (JH w)] [∀ w, DecidableEq (JH w)]
    (M : ∀ w, Matrix (JH w) (JH w)
      (EulerRings[(Varieties[Y,Z,I,r,hr,hcodim] w),A w,hA w,s w,m w,hms w,hdeg w]).finiteHomogeneous)
    (h : let W := Varieties[Y,Z,I,r,hr,hcodim]
    let rings (w : Fin 3) := EulerRings[W w,A w,hA w,s w,m w,hms w,hdeg w]
    let inc (w : Fin 3) := Subring.inclusion (rings w).finiteHomogeneous_le_polynomial
    let ψyR := ψy.comp (inc 1)
    let ψzR := fun j => (ψz j).comp (inc 2)
    EulerBlockForm (n := s 0 + 1) (NY := Effective[Y]) (eY := energyOnEffectiveNumericalClasses Y.structureMap (A 1)) (k := r - 1)
        (M 0) (M 1) (M 2) ψt ψyR ψzR) :
    let W := Varieties[Y,Z,I,r,hr,hcodim]
    let rings (w : Fin 3) := EulerRings[W w,A w,hA w,s w,m w,hms w,hdeg w]
    let inc (w : Fin 3) := Subring.inclusion (rings w).finiteHomogeneous_le_polynomial
    let ψyR := ψy.comp (inc 1)
    let ψzR := fun j => (ψz j).comp (inc 2)
    EulerBlockFormOfRings (n := s 0 + 1) (NY := Effective[Y]) (eY := energyOnEffectiveNumericalClasses Y.structureMap (A 1)) (k := r - 1)
      rings M ψt ψyR ψzR := h

set_option cleanup.letToHave false in
/-- The block form gives the block form for matrices of the restricted Euler operators. -/
private theorem hodgeEulerBlockForm_of_blockForm
    (JH : Fin 3 → Type) [∀ w, Fintype (JH w)] [∀ w, DecidableEq (JH w)]
    (M : ∀ w, Matrix (JH w) (JH w)
      (EulerRings[(Varieties[Y,Z,I,r,hr,hcodim] w),A w,hA w,s w,m w,hms w,hdeg w]).finiteHomogeneous)
    (h : let W := Varieties[Y,Z,I,r,hr,hcodim]
    let rings (w : Fin 3) := EulerRings[W w,A w,hA w,s w,m w,hms w,hdeg w]
    let inc (w : Fin 3) := Subring.inclusion (rings w).finiteHomogeneous_le_polynomial
    let ψyR := ψy.comp (inc 1)
    let ψzR := fun j => (ψz j).comp (inc 2)
    EulerBlockForm (n := s 0 + 1) (NY := Effective[Y]) (eY := energyOnEffectiveNumericalClasses Y.structureMap (A 1)) (k := r - 1)
        (M 0) (M 1) (M 2) ψt ψyR ψzR) :
    HodgeEulerBlockForm (Y := Y) (Z := Z) (I := I) (r := r) (hr := hr) (hcodim := hcodim) (A := A) (hA := hA)
      (s := s) (m := m) (hms := hms) (deg := deg) (hdeg := hdeg) (ψt := ψt) (ψy := ψy) (ψz := ψz) JH M := by
  have k := eulerBlockFormOfRings_of_blockForm (JH := JH) (M := M) (Y := Y) (Z := Z) (I := I) (r := r) (hr := hr) (hcodim := hcodim) (A := A) (hA := hA)
      (s := s) (m := m) (hms := hms) (deg := deg) (hdeg := hdeg) (ψt := ψt) (ψy := ψy) (ψz := ψz) h
  exact k

include hsYt hConn hXY hEquiv hH hidx0 hidxdeg hidxφ hN hdiv hRam hFixed in
include hPairing hParameters hSource hBase hCenter hInjectiveT hInjectiveY in
set_option linter.unusedSectionVars false in
set_option cleanup.letToHave false in
/-- Matrices of the restricted Euler operators have the block form: they are carried to the matrices of the
translated operators, to which the comparison of the decomposition applies. -/
private theorem eulerBlockForm_of_matrices (weightTwo : Bool)
    (JH : Fin 3 → Type) [∀ w, Fintype (JH w)] [∀ w, DecidableEq (JH w)]
    (basis : ∀ w, Module.Basis (JH w) ℂ
      ↥(if weightTwo then (hodgeClassSpaces (Varieties[Y,Z,I,r,hr,hcodim] w)).1.2
        else (hodgeClassSpaces (Varieties[Y,Z,I,r,hr,hcodim] w)).1.1))
    (M : ∀ w, Matrix (JH w) (JH w)
      (EulerRings[(Varieties[Y,Z,I,r,hr,hcodim] w),A w,hA w,s w,m w,hms w,hdeg w]).finiteHomogeneous)
    (hM : ∀ w, IsHodgeEulerMatrix (Varieties[Y,Z,I,r,hr,hcodim] w) (A w) (hA w) (s w) (m w) (hms w)
        (φ w) (deg w) (hφ w) (hunit w) (hdeg2 w) (hdeg w) (L w)
        (quantumPoincareBasis (Varieties[Y,Z,I,r,hr,hcodim] w) (φQ w)).1 weightTwo (basis w) (M w)) :
    let W := Varieties[Y,Z,I,r,hr,hcodim]
    let rings (w : Fin 3) := EulerRings[W w,A w,hA w,s w,m w,hms w,hdeg w]
    let inc (w : Fin 3) := Subring.inclusion (rings w).finiteHomogeneous_le_polynomial
    let ψyR := ψy.comp (inc 1)
    let ψzR := fun j => (ψz j).comp (inc 2)
    EulerBlockForm (n := s 0 + 1) (NY := Effective[Y]) (eY := energyOnEffectiveNumericalClasses Y.structureMap (A 1)) (k := r - 1)
        (M 0) (M 1) (M 2) ψt ψyR ψzR := by
  intro W rings inc ψyR ψzR
  have hσ₀ : @IsBulkFreeSubstitution Acoef[Y,I,r,hr,hcodim,g,ω,ℓY,hℓY,ℓYt,hℓYt,db]
      _ _ τA _ _ db z a Q b ops σ₀ (fun k => if ∃ α ∉ H 0, jQ 0 α = k then 0 else b k) := by
    convert hFixed.bulkFreeSubstitution
  have T := translatedEulerMatrices (Y := Y) (Z := Z) (I := I) (r := r) (hr := hr)
    (hcodim := hcodim) (A := A) (hA := hA) (L := L) (φQ := φQ) (s := s) (m := m) (hms := hms)
    (φ := φ) (deg := deg) (hφ := hφ) (hunit := hunit) (hdeg2 := hdeg2) (hdeg := hdeg)
    (ψt := ψt) (ψy := ψy) (ψz := ψz) (eZ := eZ) (hsYt := hsYt) (hConn := hConn) (hXY := hXY)
    (hEquiv := hEquiv) (hH := hH) (hidx0 := hidx0) (hidxdeg := hidxdeg) (hidxφ := hidxφ)
    (hN := hN) (hdiv := hdiv) (hRam := hRam) (hFixed := hFixed) (hPairing := hPairing)
    (hParameters := hParameters) (hSource := hSource) (hBase := hBase) (hCenter := hCenter)
    (hInjectiveT := hInjectiveT) (hInjectiveY := hInjectiveY) (hσ₀ := hσ₀)
  -- The arguments are given in stages, so that the rings are known before the ring maps.
  have p1 := eulerSimilarity_novikov_of_columns Y Z I eZ r hr hcodim g ω NZ hNZ ℓY hℓY hiY ℓYt hℓYt hiYt
    db grading 𝒜 F hstruct gKir hKir hg (A 0) (hA 0) (A 1) (hA 1) (A 2) (hA 2)
    (L 0) (φQ 0) (eQ 0) (hQ 0) (hunitQ 0) (jQ 0) (hjQ 0) (hjdeg 0)
    (L 1) (φQ 1) (eQ 1) (hQ 1) (hunitQ 1) (jQ 1) (hjQ 1) (hjdeg 1)
    (L 2) (φQ 2) (eQ 2) (hQ 2) (hunitQ 2) (jQ 2) (hjQ 2) (hjdeg 2)
    τA z a Q b hpres ops hb sYt hsYt D hConn hXY n hn hnZ hrn hEquiv (s 0) (s 1) (s 2)
    (φ 0) (φ 1) (φ 2) (H 0) (H 1) (H 2) (hH 0) (idx 0) (idx 1) (idx 2)
    (hidxφ 0) (hidxφ 1) (hidxφ 2)
  have p2 := @p1 σ₀ N hN hdiv heven hFixed
  have p3 := p2 (weightTwo := weightTwo) (basis0 := basis 0) (basis1 := basis 1) (basis2 := basis 2)
    (M0 := M 0) (M1 := M 1) (M2 := M 2)
  have p5 := p3 ψt (ψy.comp (Subring.inclusion (EulerRings[(Varieties[Y,Z,I,r,hr,hcodim] 1),A 1,hA 1,s 1,m 1,hms 1,hdeg 1]).finiteHomogeneous_le_polynomial)) (fun j => (ψz j).comp (Subring.inclusion (EulerRings[(Varieties[Y,Z,I,r,hr,hcodim] 2),A 2,hA 2,s 2,m 2,hms 2,hdeg 2]).finiteHomogeneous_le_polynomial))
  have q0 := fun M₀ h => (T.1.2 M₀ h weightTwo (JH 0) (basis 0) (M 0) (hM 0).1).1
  have q1 := fun M₁ h => (T.2.1.2 M₁ h weightTwo (JH 1) (basis 1) (M 1) (hM 1).1).1
  have q2 := fun k M₂ h => ((T.2.2 k).2 M₂ h weightTwo (JH 2) (basis 2) (M 2) (hM 2).1).1
  have p6 := p5 ⟨q0, q1, q2⟩
  exact p6

set_option cleanup.letToHave false in
/-- The block form for all matrices of the restricted Euler operators gives the block factorization. -/
private theorem hodgeEulerBlockFactorization_of_blockForm (weightTwo : Bool)
    (H : ∀ (JH : Fin 3 → Type) [∀ w, Fintype (JH w)] [∀ w, DecidableEq (JH w)]
    (basis : ∀ w, Module.Basis (JH w) ℂ
      ↥(if weightTwo then (hodgeClassSpaces (Varieties[Y,Z,I,r,hr,hcodim] w)).1.2
        else (hodgeClassSpaces (Varieties[Y,Z,I,r,hr,hcodim] w)).1.1))
    (M : ∀ w, Matrix (JH w) (JH w)
      (EulerRings[(Varieties[Y,Z,I,r,hr,hcodim] w),A w,hA w,s w,m w,hms w,hdeg w]).finiteHomogeneous)
    (_hM : ∀ w, IsHodgeEulerMatrix (Varieties[Y,Z,I,r,hr,hcodim] w) (A w) (hA w) (s w) (m w) (hms w)
        (φ w) (deg w) (hφ w) (hunit w) (hdeg2 w) (hdeg w) (L w)
        (quantumPoincareBasis (Varieties[Y,Z,I,r,hr,hcodim] w) (φQ w)).1 weightTwo (basis w) (M w)),
      HodgeEulerBlockForm (Y := Y) (Z := Z) (I := I) (r := r) (hr := hr) (hcodim := hcodim) (A := A) (hA := hA)
      (s := s) (m := m) (hms := hms) (deg := deg) (hdeg := hdeg) (ψt := ψt) (ψy := ψy) (ψz := ψz) JH M) :
    HodgeEulerBlockFactorization (_eZ := eZ) (weightTwo := weightTwo)
      (Y := Y) (Z := Z) (I := I) (r := r) (hr := hr) (hcodim := hcodim)
      (A := A) (hA := hA) (L := L) (φQ := φQ)
      (s := s) (m := m) (hms := hms) (φ := φ) (deg := deg)
      (hφ := hφ) (hunit := hunit) (hdeg2 := hdeg2) (hdeg := hdeg)
      (ψt := ψt) (ψy := ψy) (ψz := ψz) := by
  intro JH _ _ basis
  have hM := fun w => hodgeEulerMatrix_exists (Varieties[Y,Z,I,r,hr,hcodim] w) (A w) (hA w) (s w)
    (m w) (hms w) (φ w) (deg w) (hφ w) (hunit w) (hdeg2 w) (hdeg w) (L w)
    (quantumPoincareBasis (Varieties[Y,Z,I,r,hr,hcodim] w) (φQ w)).1 weightTwo (basis w)
  choose M hM using hM
  refine ⟨M, hM, ?_⟩
  exact H JH basis M hM

include hsYt hConn hXY hEquiv hH hidx0 hidxdeg hidxφ hN hdiv hRam hFixed in
include hPairing hParameters hSource hBase hCenter hInjectiveT hInjectiveY in
set_option linter.unusedSectionVars false in
set_option cleanup.letToHave false in
/-- The comparison of the restricted Euler matrices of the blowup, the base and the center branches,
for the rational Hodge classes or for the Hodge weight-two space. -/
private theorem hodgeEulerBlockFactorization_of_iritani (weightTwo : Bool) :
    HodgeEulerBlockFactorization (_eZ := eZ) (weightTwo := weightTwo)
      (Y := Y) (Z := Z) (I := I) (r := r) (hr := hr) (hcodim := hcodim)
      (A := A) (hA := hA) (L := L) (φQ := φQ)
      (s := s) (m := m) (hms := hms) (φ := φ) (deg := deg)
      (hφ := hφ) (hunit := hunit) (hdeg2 := hdeg2) (hdeg := hdeg)
      (ψt := ψt) (ψy := ψy) (ψz := ψz) :=
  hodgeEulerBlockFactorization_of_blockForm (weightTwo := weightTwo) (eZ := eZ) (Y := Y) (Z := Z) (I := I) (r := r) (hr := hr) (hcodim := hcodim)
    (A := A) (hA := hA) (L := L) (φQ := φQ) (s := s) (m := m) (hms := hms) (φ := φ) (deg := deg)
    (hφ := hφ) (hunit := hunit) (hdeg2 := hdeg2) (hdeg := hdeg) (ψt := ψt) (ψy := ψy) (ψz := ψz)
    fun JH _ _ basis M hM => hodgeEulerBlockForm_of_blockForm (JH := JH) (M := M) (Y := Y) (Z := Z) (I := I) (r := r) (hr := hr) (hcodim := hcodim) (A := A) (hA := hA)
      (s := s) (m := m) (hms := hms) (deg := deg) (hdeg := hdeg) (ψt := ψt) (ψy := ψy) (ψz := ψz)
    (eulerBlockForm_of_matrices (weightTwo := weightTwo) (JH := JH) (basis := basis) (M := M) (hM := hM)
    (Y := Y) (Z := Z) (I := I) (r := r) (hr := hr) (hcodim := hcodim) (A := A) (hA := hA) (L := L) (φQ := φQ) (s := s)
    (m := m) (hms := hms) (φ := φ) (deg := deg) (hφ := hφ) (hunit := hunit) (hdeg2 := hdeg2) (hdeg := hdeg) (ψt := ψt) (ψy := ψy) (ψz := ψz) (eZ := eZ)
    (hsYt := hsYt) (hConn := hConn) (hXY := hXY) (hEquiv := hEquiv) (hH := hH) (hidx0 := hidx0) (hidxdeg := hidxdeg) (hidxφ := hidxφ)
    (hN := hN) (hdiv := hdiv) (hRam := hRam) (hFixed := hFixed) (hPairing := hPairing) (hParameters := hParameters)
    (hSource := hSource) (hBase := hBase) (hCenter := hCenter) (hInjectiveT := hInjectiveT) (hInjectiveY := hInjectiveY))

include hsYt hConn hXY hEquiv hH hidx0 hidxdeg hidxφ hN hdiv hRam hFixed in
include hPairing hParameters hSource hBase hCenter hInjectiveT hInjectiveY in
set_option linter.unusedSectionVars false in
set_option cleanup.letToHave false in
/-- For one Iritani comparison and its actual coefficient maps, the restricted Euler operators
on the blowup have a base block and one block for each center branch over the common
Hodge-parameter ring. This holds on the rational Hodge
class space after complexification and on the Hodge weight-two space, in any complex bases.
The Laurent uniformizer is `𝔮^(-1/N)`. The exceptional and normal degrees contribute
uniformizer exponents `N * (D · β)` and `(N / (r - 1)) * (ρ · δ)`, respectively.
The characteristic polynomials of the restricted matrices lift the ones used in the
triple-root property, and their images satisfy the corresponding product identities. -/
@[blueprint "ROOT.nonempty.general_nonrational.euler_similarity.v1"]
theorem eulerSimilarity :
    let comparison := fun weightTwo => HodgeEulerBlockFactorization (_eZ := eZ) (weightTwo := weightTwo)
      (Y := Y) (Z := Z) (I := I) (r := r) (hr := hr) (hcodim := hcodim)
      (A := A) (hA := hA) (L := L) (φQ := φQ)
      (s := s) (m := m) (hms := hms) (φ := φ) (deg := deg)
      (hφ := hφ) (hunit := hunit) (hdeg2 := hdeg2) (hdeg := hdeg)
      (ψt := ψt) (ψy := ψy) (ψz := ψz)
    comparison false ∧ comparison true := by
  have k0 := hodgeEulerBlockFactorization_of_iritani (weightTwo := false)
    (Y := Y) (Z := Z) (I := I) (r := r) (hr := hr) (hcodim := hcodim) (A := A) (hA := hA) (L := L) (φQ := φQ) (s := s)
    (m := m) (hms := hms) (φ := φ) (deg := deg) (hφ := hφ) (hunit := hunit) (hdeg2 := hdeg2) (hdeg := hdeg) (ψt := ψt) (ψy := ψy) (ψz := ψz) (eZ := eZ)
    (hsYt := hsYt) (hConn := hConn) (hXY := hXY) (hEquiv := hEquiv) (hH := hH) (hidx0 := hidx0) (hidxdeg := hidxdeg) (hidxφ := hidxφ)
    (hN := hN) (hdiv := hdiv) (hRam := hRam) (hFixed := hFixed) (hPairing := hPairing) (hParameters := hParameters)
    (hSource := hSource) (hBase := hBase) (hCenter := hCenter) (hInjectiveT := hInjectiveT) (hInjectiveY := hInjectiveY)
  have k1 := hodgeEulerBlockFactorization_of_iritani (weightTwo := true)
    (Y := Y) (Z := Z) (I := I) (r := r) (hr := hr) (hcodim := hcodim) (A := A) (hA := hA) (L := L) (φQ := φQ) (s := s)
    (m := m) (hms := hms) (φ := φ) (deg := deg) (hφ := hφ) (hunit := hunit) (hdeg2 := hdeg2) (hdeg := hdeg) (ψt := ψt) (ψy := ψy) (ψz := ψz) (eZ := eZ)
    (hsYt := hsYt) (hConn := hConn) (hXY := hXY) (hEquiv := hEquiv) (hH := hH) (hidx0 := hidx0) (hidxdeg := hidxdeg) (hidxφ := hidxφ)
    (hN := hN) (hdiv := hdiv) (hRam := hRam) (hFixed := hFixed) (hPairing := hPairing) (hParameters := hParameters)
    (hSource := hSource) (hBase := hBase) (hCenter := hCenter) (hInjectiveT := hInjectiveT) (hInjectiveY := hInjectiveY)
  exact ⟨k0, k1⟩

end

end HodgeAtoms
