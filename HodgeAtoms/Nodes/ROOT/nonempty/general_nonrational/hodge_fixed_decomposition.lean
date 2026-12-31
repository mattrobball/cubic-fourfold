module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.jacobian_clause
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_graded_completion.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.hodge_matrix_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_fixed_decomposition.equivariant_core
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_fixed_decomposition.hodge_column
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_fixed_decomposition.hodge_fixed_supported
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_fixed_decomposition.decomposition_fixed_supported
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_fixed_decomposition.decomposition_hodge_column
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_fixed_decomposition.zero_restriction_invariant
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_fixed_decomposition.blowup_target_completion_wt_facts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_fixed_decomposition.jacobian_restriction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_fixed_decomposition.formal_inversion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_fixed_decomposition.presented_coordinates
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_fixed_decomposition.blowup_target_completion_wt_finite
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_fixed_decomposition.zero_restriction_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_zero_restriction_public.coneBulkZeroRestriction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_restrictions.hodge_weight_spaces

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_generators.api
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.equivariance_clause_public.IritaniHodgeEquivariance
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient_public.coneBulkCoefficient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.curve_energy_and_cone_filtrations
import Hironaka.Algebra.Local.PowerSeriesRegular
import Mathlib.Data.Sum.Interval
public import Mathlib.Order.CompletePartialOrder
import Mathlib.RingTheory.MvPowerSeries.Substitution
import Mathlib.RingTheory.PowerSeries.Ideal

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped DirectSum TensorProduct Classical MonObj AlgebraicGeometry Manifold
open HodgeAtoms.TwistInvariance

namespace HodgeAtoms

open BlowupCoefficientRings CurveEnergyAndConeFiltrations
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
local notation "Zover[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "W[" X "," I "]" => masterBlowup X I
local notation "Hℂ[" Y "]" => ⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint (Y).over)) n


/-- A basis `φ` of `H^*(Y;ℚ)` is adapted to the rational Hodge classes along `S`: `φ i` is a
Hodge class (`1 ⊗ φ i ∈ ⊕_p H^(p,p)`) exactly for `i ∈ S`, and every rational Hodge class lies in
the span of `φ '' S`. -/
def IsHodgeAdaptedBasis (Y : SmoothProjectiveComplexVariety) {J : Type}
    (φ : Module.Basis J ℚ (⨁ k : ℕ, (Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) k : Type))) (S : Finset J) : Prop :=
  (∀ i, i ∈ S ↔ (1 : ℂ) ⊗ₜ[ℚ] φ i ∈
    ⨆ p : ℤ, (smoothProjectiveBettiHodgeStructure Y.over).piece (p, p)) ∧
  ∀ v : (⨁ k : ℕ, (Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) k : Type)), (1 : ℂ) ⊗ₜ[ℚ] v ∈
    ⨆ p : ℤ, (smoothProjectiveBettiHodgeStructure Y.over).piece (p, p) →
      v ∈ Submodule.span ℚ (φ '' S)

set_option cleanup.letToHave false in
/-- The Hodge restriction of `(τ, ς, Ψ)` in the presented cone-bulk completion. After the
bulk-free substitution `σ₀`, the off-Hodge target coordinates vanish. Read the remaining
coordinates on the even Hodge slice by retaining exactly the coefficients in those bulk
variables. Their linear coefficients at curve class zero give the Hodge Jacobian. Over the
Novikov coefficient ring, substitution in the target coordinates centered at the image of the
source origin has a two-sided formal substitution inverse. The coefficient-linear `Ψ` and its
inverse after `σ₀` preserve the indicated Hodge supports. -/
def IsHodgeRestrictedDecomposition {T L V VX VZ : Type} [Ring T] [Algebra ℂ T]
    [TopologicalSpace T] [CommRing L] [Algebra ℂ L]
    {C : Type} [AddCommMonoid C] {d : {k : ℕ // 0 < k} → ℕ}
    {z a : T} {Q : C → T} {b : {k : ℕ // 0 < k} → T}
    (ops : LaurentConeBulkOperators T C d z a Q b)
    {gradeL : ℤ → Submodule ℂ L} {degC : C →+ ℤ} {wt : C →+ ℝ}
    (data : ConeBulkCompletionData ℂ L gradeL C degC wt d)
    (e : T ≃ₐ[ℂ] coneBulkCompletedAlgebra data)
    [AddCommGroup V] [Module ℂ V] [AddCommGroup VX] [Module ℂ VX]
    [AddCommGroup VZ] [Module ℂ VZ] {J JX JZ : Type} {m : ℕ}
    (c : Module.Basis J ℂ V) (cX : Module.Basis JX ℂ VX) (cZ : Module.Basis JZ ℂ VZ)
    (S : Finset J) (SX : Finset JX) (SZ : Finset JZ)
    (jb : J → {k : ℕ // 0 < k}) (σ₀ : T →ₐ[ℂ] T)
    (τc : JX → T) (ςc : Fin m → JZ → T)
    (Ψ : V ⊗[ℂ] T ≃ₗ[ℂ] (VX ⊗[ℂ] T) × (Fin m → VZ ⊗[ℂ] T)) : Prop :=
  let B := TauCeti.NovikovSeries L C wt
  let Out := SX ⊕ (Fin m × SZ)
  let coord : Out → T := Sum.elim (fun i => τc i) (fun p => ςc p.1 p.2)
  Function.Injective jb ∧ (∀ q : C, q ≠ 0 → 0 < wt q) ∧
  (∀ q, e (Q q) = degreewiseCompletionCanonicalMap data.quotData
    (((1 : L) ⊗ₜ[ℂ] AddMonoidAlgebra.single q (1 : ℂ)) ⊗ₜ[ℂ] 1)) ∧
  (∀ k, e (b k) = degreewiseCompletionCanonicalMap data.quotData
    (((1 : L) ⊗ₜ[ℂ] 1) ⊗ₜ[ℂ] natBulkGenerator ℂ d k)) ∧
  IsBulkFreeSubstitution ops σ₀ (fun k => if ∃ α ∉ S, jb α = k then 0 else b k) ∧
  (∀ i ∉ SX, σ₀ (τc i) = 0) ∧ (∀ j, ∀ l ∉ SZ, σ₀ (ςc j l) = 0) ∧
  (∃ (heven : ∀ α : S, Even (d (jb α))) (f : Out → MvPowerSeries S B),
    let idx (α : S) : {k : {n : ℕ // 0 < n} // Even (d k)} := ⟨jb α, heven α⟩
    (∀ i I q, (MvPowerSeries.coeff I (f i)).coeff q =
      coneBulkCoefficient data q (I.mapDomain idx, ∅) (e (σ₀ (coord i)))) ∧
    Function.Bijective (fun v : S → L => fun i : Out =>
      ∑ α : S, (MvPowerSeries.coeff (Finsupp.single α 1) (f i)).coeff 0 * v α) ∧
    let forward := fun i => f i - MvPowerSeries.C (MvPowerSeries.constantCoeff (f i))
    ∃ (hforward : MvPowerSeries.HasSubst forward) (inverse : S → MvPowerSeries Out B)
      (hinverse : MvPowerSeries.HasSubst inverse),
      (∀ α, MvPowerSeries.constantCoeff (inverse α) = 0) ∧
      (MvPowerSeries.substAlgHom (R := B) hforward).comp
        (MvPowerSeries.substAlgHom (R := B) hinverse) = AlgHom.id B _ ∧
      (MvPowerSeries.substAlgHom (R := B) hinverse).comp
        (MvPowerSeries.substAlgHom (R := B) hforward) = AlgHom.id B _) ∧
  (∀ (f : T) (y : V ⊗[ℂ] T), Ψ (LinearMap.lTensor _ (LinearMap.mulLeft ℂ f) y) =
    (LinearMap.lTensor _ (LinearMap.mulLeft ℂ f) (Ψ y).1,
      fun j => LinearMap.lTensor _ (LinearMap.mulLeft ℂ f) ((Ψ y).2 j))) ∧
  (∀ y, IsBasisSupported c S y →
    IsBasisSupported cX SX (LinearMap.lTensor VX σ₀.toLinearMap (Ψ y).1) ∧
      ∀ j, IsBasisSupported cZ SZ (LinearMap.lTensor VZ σ₀.toLinearMap ((Ψ y).2 j))) ∧
  ∀ w : (VX ⊗[ℂ] T) × (Fin m → VZ ⊗[ℂ] T),
    IsBasisSupported cX SX w.1 → (∀ j, IsBasisSupported cZ SZ (w.2 j)) →
      IsBasisSupported c S (LinearMap.lTensor V σ₀.toLinearMap (Ψ.symm w))

private theorem hodgeAdapted_even_degree
    (Y : SmoothProjectiveComplexVariety) {J : Type}
    (φ : Module.Basis J ℚ (DirectSum ℕ (fun n =>
      Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) n)))
    (e : J → ℕ) (hφ : ∀ i, ∃ a, φ i = DirectSum.of _ (e i) a)
    (S : Finset J) (hS : IsHodgeAdaptedBasis Y φ S) :
    ∀ α : S, Even (e α.1) := by
  intro α
  obtain ⟨a0, ha0⟩ := hφ α.1
  have hmem : (1 : ℂ) ⊗ₜ[ℚ] φ α.1 ∈
      ⨆ p : ℤ, (smoothProjectiveBettiHodgeStructure Y.over).piece (p, p) :=
    (hS.1 α.1).1 α.2
  have hws := (hodgeWeightSpaces Y).1
  let T := TopCat.of Y.analyticPoint
  let H : Type := ⨁ k : ℕ, (Singular.Cohomology ℚ T k : Type)
  let HC : ℕ → Type := fun k =>
    (TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
      (ModuleCat.of ℂ (ULift.{0} ℂ)) k).obj (Opposite.op T)
  let _ : ∀ n, Module ℚ (HC n) := fun n => Module.compHom (HC n) (algebraMap ℚ ℂ)
  let d := TopologicalSpace.dim Y.scheme
  let _ : IsManifold 𝓘(ℝ, Fin d → ℂ) (⊤ : WithTop ℕ∞) Y.analyticPoint :=
    IsManifold.restrictScalars ℝ
      (inferInstance : IsManifold 𝓘(ℂ, Fin d → ℂ) (⊤ : WithTop ℕ∞) Y.analyticPoint)
  let liftRational := DirectSum.congrLinearEquiv fun k : ℕ =>
    let rawToTauCeti :=
      (HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) k).mapIso
        (bettiHcCochainIso ℚ T).symm
    rawToTauCeti.toLinearEquiv.trans
      (actualComplexPointSingularCohomologyULiftIso Y.over ℚ k).symm.toLinearEquiv
  let eH : (ℂ ⊗[ℚ] H) ≃ₗ[ℂ] DirectSum ℕ HC :=
    (liftRational.baseChange ℚ ℂ _ _).trans
      (smoothProjectiveTotalBettiCoefficientComparison Y.over).1
  have heH_mem : eH ((1 : ℂ) ⊗ₜ[ℚ] φ α.1) ∈
      ⨆ n : ℕ, Submodule.map (DirectSum.lof ℂ ℕ HC (n + n))
        (hodgeComponentULift (E := Fin d → ℂ) Y.analyticPoint n n) := by
    have hle : (⨆ p : ℤ, (smoothProjectiveBettiHodgeStructure Y.over).piece (p, p)).map
        eH.toLinearMap ≤
        ⨆ n : ℕ, Submodule.map (DirectSum.lof ℂ ℕ HC (n + n))
          (hodgeComponentULift (E := Fin d → ℂ) Y.analyticPoint n n) := by
      rw [Submodule.map_iSup]
      refine iSup_le fun p => ?_
      rw [hws p p]
      split_ifs with hp
      · exact le_iSup (fun n : ℕ => Submodule.map (DirectSum.lof ℂ ℕ HC (n + n))
          (hodgeComponentULift (E := Fin d → ℂ) Y.analyticPoint n n)) p.toNat
      · exact bot_le
    exact hle ⟨_, hmem, rfl⟩
  let evenSub : Submodule ℂ (DirectSum ℕ HC) :=
    { carrier := {y | ∀ k : ℕ, ¬ Even k → y k = 0}
      add_mem' := fun h1 h2 k hk => by rw [DirectSum.add_apply, h1 k hk, h2 k hk, add_zero]
      zero_mem' := fun k _ => rfl
      smul_mem' := fun c _ h k hk => by rw [DirectSum.smul_apply, h k hk, smul_zero] }
  have hodd_le : (⨆ n : ℕ, Submodule.map (DirectSum.lof ℂ ℕ HC (n + n))
      (hodgeComponentULift (E := Fin d → ℂ) Y.analyticPoint n n)) ≤ evenSub := by
    refine iSup_le fun n => ?_
    rintro _ ⟨u, -, rfl⟩ k hk
    exact DirectSum.of_eq_of_ne (n + n) k u fun hkn => hk (hkn ▸ ⟨n, rfl⟩)
  by_contra hne
  have hcomp_self : eH ((1 : ℂ) ⊗ₜ[ℚ] φ α.1) (e α.1) = 0 :=
    hodd_le heH_mem (e α.1) hne
  have hcomp_eq : eH ((1 : ℂ) ⊗ₜ[ℚ] φ α.1) =
      DirectSum.lof ℂ ℕ HC (e α.1)
        ((@complexCoefficients.{0} (ComplexPoint Y.over) inferInstance (e α.1)).1.1
          ((liftRational (φ α.1)) (e α.1))) := by
    change (smoothProjectiveTotalBettiCoefficientComparison Y.over).1
      ((1 : ℂ) ⊗ₜ[ℚ] liftRational (φ α.1)) = _
    rw [(smoothProjectiveTotalBettiCoefficientComparison Y.over).2, one_smul]
    have hlr : liftRational (φ α.1) =
        DirectSum.lof ℚ ℕ _ (e α.1) ((liftRational (φ α.1)) (e α.1)) := by
      rw [ha0]
      let F : ∀ k : ℕ, (Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) k : Type) ≃ₗ[ℚ]
          ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℚ (ULift.{0} ℚ)) ℚ
            (ModuleCat.of ℚ (ULift.{0} ℚ)) k).obj (Opposite.op T)) := fun k =>
        ((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) k).mapIso
          (bettiHcCochainIso ℚ T).symm).toLinearEquiv.trans
            (actualComplexPointSingularCohomologyULiftIso Y.over ℚ k).symm.toLinearEquiv
      change DirectSum.congrLinearEquiv F
          (DirectSum.lof ℚ ℕ (fun k => (Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) k : Type)) (e α.1) a0) =
        DirectSum.lof ℚ ℕ _ (e α.1)
          ((DirectSum.congrLinearEquiv F
            (DirectSum.lof ℚ ℕ (fun k => (Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) k : Type)) (e α.1) a0)) (e α.1))
      rw [DirectSum.coe_congrLinearEquiv, DirectSum.lmap_lof, DirectSum.lof_eq_of,
        DirectSum.of_eq_same, DirectSum.lof_eq_of]
    conv_lhs => rw [hlr]
    rw [DirectSum.lmap_lof]
    rfl
  have heH_zero : eH ((1 : ℂ) ⊗ₜ[ℚ] φ α.1) = 0 := by
    ext k
    by_cases hk : k = e α.1
    · subst hk; exact hcomp_self
    · rw [hcomp_eq]
      exact DirectSum.of_eq_of_ne (e α.1) k _ hk
  have ht_zero : (1 : ℂ) ⊗ₜ[ℚ] φ α.1 = 0 := eH.injective (heH_zero.trans eH.map_zero.symm)
  obtain ⟨f, hf⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap ℚ ℂ)
    (LinearMap.ker_eq_bot.mpr (FaithfulSMul.algebraMap_injective ℚ ℂ))
  have hf1 : f (1 : ℂ) = 1 := by
    have := LinearMap.congr_fun hf (1 : ℚ)
    simpa using this
  have hφ0 : φ α.1 = 0 := by
    have := congrArg (fun x => TensorProduct.lid ℚ H (LinearMap.rTensor H f x)) ht_zero
    simpa [hf1] using this
  exact φ.ne_zero α.1 hφ0

/-- The classes picked out by a Hodge adapted basis have even degree. -/
theorem hodgeAdaptedBasis_even_degree
    (Y : SmoothProjectiveComplexVariety) {J : Type}
    (φ : Module.Basis J ℚ (DirectSum ℕ (fun n =>
      Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) n)))
    (e : J → ℕ) (hφ : ∀ i, ∃ a, φ i = DirectSum.of _ (e i) a)
    (S : Finset J) (hS : IsHodgeAdaptedBasis Y φ S) :
    ∀ α : S, Even (e α.1) :=
  hodgeAdapted_even_degree Y φ e hφ S hS

section

attribute [local irreducible] blowupCoefficientRings actualZBulkSeriesRing
attribute [local irreducible] Scheme.IdealSheafData.blowUp
attribute [local irreducible] admissibleSubstitution quantumPoincareBasis
attribute [local irreducible] admissibleParameterPullback smoothCenterBlowupVariety
attribute [local irreducible] oneCycleGroup
attribute [local irreducible] laurentQuantumModules


attribute [local irreducible] degreewiseCompletionCanonicalMap degreewiseBulkCoordinateCompletion
  laurentConeBulkGenerators natBulkGenerator in
set_option cleanup.letToHave false in
/-- The bulk coordinates of the center Laurent presentation map to the canonical generators
of the blowup target completion. -/
@[blueprint "center_laurent_presented_bulk_coordinate_eq"]
theorem centerLaurentPresentedBulkCoordinate_eq
    (X Z : SmoothProjectiveComplexVariety)
    (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (eZ : Z.over ≅ Over.mk (I.subschemeι ≫ X.over.hom))
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I)
    (ω : AmpleRealDivisorClass DeformationCenter[X.over,I].blowUp)
    (N : FiniteLocallyFreeSheaf.FixedRank Z.scheme r)
    (hN : Nonempty (N.1.obj ≅ SheafOfModules.dual
      (Scheme.Hom.conormal (eZ.hom.left ≫ I.subschemeι)).obj))
    (ℓX : ((oneCycleGroup X.over.left ⧸
      (⨅ L : InvertibleSheaf X.over.left, (oneCyclePairing X.over.hom L).ker)) ×
        (Fin 3 → ℤ)) →+ ℝ)
    (hℓX : ∀ x ∈ (equivariantCurveLattice ℂ X.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) g).2.1.2.1, x ≠ 0 → 0 < ℓX x)
    (ℓXt : ((oneCycleGroup X.over.left ⧸
      (⨅ L : InvertibleSheaf X.over.left, (oneCyclePairing X.over.hom L).ker)) ×
        (Fin 3 → ℤ)) →+ ℝ)
    (hℓXt : ∀ x ∈ (equivariantCurveLattice ℂ X.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) g).2.1.2.2, x ≠ 0 → 0 < ℓXt x)
    (db : {a : ℕ // 0 < a} → ℕ)
    (AZ : InvertibleSheaf Z.scheme) (hAZ : IsAmple Z.scheme AZ)
    (LZ : ℕ) (φZ : Module.Basis (Fin (LZ + 1)) ℚ (DirectSum ℕ (fun n =>
      Singular.Cohomology ℚ (TopCat.of (ComplexPoint Z.over)) n)))
    (eC : Fin (LZ + 1) → ℕ) (hφZ : ∀ i, ∃ a, φZ i = DirectSum.of _ (eC i) a)
    (hunitZ : φZ 0 = DirectSum.of _ 0 (Singular.cohomologyUnitZero ℚ
      (TopCat.of (ComplexPoint Z.over))))
    (jZ : Fin (LZ + 1) → {a : ℕ // 0 < a}) (hjZ : Function.Injective jZ)
    (hdZ : ∀ i, db (jZ i) = eC i)
    (τA : TopologicalSpace (blowupCoefficientRings (K := ℂ) ℂ X.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) g ω ℓX hℓX ℓXt hℓXt db).2.2.2.1)
    (z a : (blowupCoefficientRings (K := ℂ) ℂ X.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) g ω ℓX hℓX ℓXt hℓXt db).2.2.2.1)
    (Q : (equivariantCurveLattice ℂ X.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) g).2.1.1 →
      (blowupCoefficientRings (K := ℂ) ℂ X.over I r hr hcodim
        (standardProjectiveLineScalingAction Base) g ω ℓX hℓX ℓXt hℓXt db).2.2.2.1)
    (b : {k : ℕ // 0 < k} → (blowupCoefficientRings (K := ℂ) ℂ X.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) g ω ℓX hℓX ℓXt hℓXt db).2.2.2.1)
    (hpres : CenterLaurentOperatorsPresented X Z I eZ r hr hcodim
      (standardProjectiveLineScalingAction Base) g ω N hN AZ hAZ LZ φZ eC hφZ hunitZ
      db jZ hjZ hdZ ℓX hℓX ℓXt hℓXt τA z a Q b) :
    let tc := blowupTargetCompletion (K := ℂ) ℂ X.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) g ω db
    let e := (eqToIso (blowupTargetCompletion_eq (K := ℂ) ℂ X.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) g ω ℓX hℓX ℓXt hℓXt db)).toAlgEquiv
    let image {degA : ℤ} (L : LaurentGradedCompletionData ℂ 2 degA)
        (M : Type) [AddCommMonoid M] (deg : M →+ ℤ) (wt : M →+ ℝ)
        (data : @ConeBulkCompletionData ℂ inferInstance L.1 L.2.1 L.2.2.1
          L.2.2.2.1 M inferInstance deg wt db)
        (k : {i : ℕ // 0 < i}) :=
      letI : CommRing L.1 := L.2.1
      letI : Algebra ℂ L.1 := L.2.2.1
      degreewiseCompletionCanonicalMap (ConeBulkCompletionData.quotientData data)
        (((1 : L.1) ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ M)) ⊗ₜ[ℂ] natBulkGenerator ℂ db k)
    ∀ k, e (b k) = image (blowupLaurent ℂ (r : ℤ)) tc.1 tc.2.1 tc.2.2.1 tc.2.2.2 k := by
  intro tc e image k
  have hcoords := (blowupTargetCompletion_wt_facts X Z I eZ r hr hcodim g ω N hN
    ℓX hℓX ℓXt hℓXt db AZ hAZ LZ φZ eC hφZ hunitZ jZ hjZ hdZ τA z a Q b hpres).2
  have transport {A D : AlgCat ℂ} (h : A = D)
      {f : {i : ℕ // 0 < i} → A} {g : {i : ℕ // 0 < i} → D} (hfg : HEq f g) :
      (eqToIso h).toAlgEquiv (f k) = g k := by
    cases h
    exact congrFun (eq_of_heq hfg) k
  have coordinate {degA : ℤ} {L : LaurentGradedCompletionData ℂ 2 degA}
      {M : Type} [AddCommMonoid M] {deg : M →+ ℤ} {wt : M →+ ℝ}
      {data : @ConeBulkCompletionData ℂ inferInstance L.1 L.2.1 L.2.2.1
        L.2.2.2.1 M inferInstance deg wt db}
      {A : AlgCat ℂ} {τ : TopologicalSpace A} {z a : A} {Q : M → A}
      {b : {i : ℕ // 0 < i} → A}
      (hc : LaurentConeBulkCoordinatesOn degA L M deg wt db data A τ z a Q b)
      (completionEq : A = @coneBulkCompletedAlgebra ℂ inferInstance L.1 L.2.1 L.2.2.1
        L.2.2.2.1 M inferInstance deg wt db data) :
      (eqToIso completionEq).toAlgEquiv (b k) = image L M deg wt data k := by
    have bulkCoordinatesEq : HEq b (laurentConeBulkGenerators degA L M deg wt db data).2.2.2 :=
      hc.2.2.2.2.2
    have hbulk := transport completionEq bulkCoordinatesEq
    conv_rhs =>
      unfold image
      delta ConeBulkCompletionData.quotientData
    rw [← laurentConeBulkGenerators_bulk degA L M deg wt db data k]
    exact hbulk
  have canonicalEq := blowupTargetCompletion_eq (K := ℂ) ℂ X.over I r hr hcodim
    (standardProjectiveLineScalingAction Base) g ω ℓX hℓX ℓXt hℓXt db
  have hcoordinate := coordinate (L := blowupLaurent ℂ (r : ℤ))
    (M := tc.1) (deg := tc.2.1) (wt := tc.2.2.1) (data := tc.2.2.2) hcoords canonicalEq
  -- The canonical equality proof determines this cast by proof irrelevance.
  exact hcoordinate


end

set_option cleanup.letToHave false in
/-- The Hodge restriction from a presentation: if `A` is presented as the completed Laurent
cone-and-bulk algebra over scalars with positive curve weights, and the restriction `ρ` to
`Q = b = 0` has a bijective Hodge Jacobian block, then the support statements for `(τ, ς, Ψ)`
after `σ₀` give the full Hodge restriction, with its formal inverse. -/
private theorem isHodgeRestrictedDecomposition_of_presentation
    (degA : ℤ) (hdegA : degA < 0) (laur : LaurentGradedCompletionData ℂ 2 degA)
    (hlaur : laur = laurentGradedCompletion ℂ 2 (by decide) degA hdegA)
    {C : Type} [AddCommMonoid C] (degC : C →+ ℤ) (wt : C →+ ℝ)
    (hwt_pos : ∀ q : C, q ≠ 0 → 0 < wt q)
    (hwt_fin : ∀ R : ℝ, {q : C | wt q ≤ R}.Finite)
    {d : {k : ℕ // 0 < k} → ℕ}
    (data : @ConeBulkCompletionData ℂ inferInstance laur.1 laur.2.1 laur.2.2.1
      laur.2.2.2.1 C inferInstance degC wt d)
    {A : AlgCat.{0} ℂ} (hA : A = @coneBulkCompletedAlgebra ℂ inferInstance laur.1
      laur.2.1 laur.2.2.1 laur.2.2.2.1 C inferInstance degC wt d data)
    {τ : TopologicalSpace A} {z a : A} {Q : C → A} {b : {k : ℕ // 0 < k} → A}
    (hcoords : LaurentConeBulkCoordinatesOn degA laur C degC wt d data A τ z a Q b)
    (ops : @LaurentConeBulkOperators A _ _ τ C _ d z a Q b)
    {V VX VZ : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup VX] [Module ℂ VX]
    [AddCommGroup VZ] [Module ℂ VZ] {J JX JZ : Type} {m : ℕ}
    (c : Module.Basis J ℂ V) (cX : Module.Basis JX ℂ VX) (cZ : Module.Basis JZ ℂ VZ)
    (S : Finset J) (SX : Finset JX) (SZ : Finset JZ)
    (jb : J → {k : ℕ // 0 < k}) (hjb : Function.Injective jb)
    (heven : ∀ α : S, Even (d (jb α))) (σ₀ : A →ₐ[ℂ] A)
    (hσ₀ : @IsBulkFreeSubstitution A _ _ τ _ _ d z a Q b ops σ₀
      (fun k => if ∃ α ∉ S, jb α = k then 0 else b k))
    (τc : JX → A) (ςc : Fin m → JZ → A)
    (Ψ : V ⊗[ℂ] A ≃ₗ[ℂ] (VX ⊗[ℂ] A) × (Fin m → VZ ⊗[ℂ] A))
    (ρ : A → laur.1)
    (hρ : letI : CommRing laur.1 := laur.2.1
      letI : Algebra ℂ laur.1 := laur.2.2.1
      ∀ y : A, ρ y = coneBulkZeroRestrictionOfEq data hA y)
    (hX : ∀ i ∉ SX, σ₀ (τc i) = 0) (hZ : ∀ j, ∀ l ∉ SZ, σ₀ (ςc j l) = 0)
    (hJ : letI : CommRing laur.1 := laur.2.1
      Function.Bijective (fun v : S → laur.1 =>
        ((fun i : SX => ∑ α : S, ρ (ops.bulkDerivative (jb α) (τc i)) * v α,
          fun j' (l : SZ) => ∑ α : S, ρ (ops.bulkDerivative (jb α) (ςc j' l)) * v α) :
          (SX → laur.1) × (Fin m → SZ → laur.1))))
    (hΨ : ∀ (f : A) (y : V ⊗[ℂ] A), Ψ (LinearMap.lTensor _ (LinearMap.mulLeft ℂ f) y) =
      (LinearMap.lTensor _ (LinearMap.mulLeft ℂ f) (Ψ y).1,
        fun j => LinearMap.lTensor _ (LinearMap.mulLeft ℂ f) ((Ψ y).2 j)))
    (hsupp : ∀ y, IsBasisSupported c S y →
      IsBasisSupported cX SX (LinearMap.lTensor VX σ₀.toLinearMap (Ψ y).1) ∧
        ∀ j, IsBasisSupported cZ SZ (LinearMap.lTensor VZ σ₀.toLinearMap ((Ψ y).2 j)))
    (hsymm : ∀ w : (VX ⊗[ℂ] A) × (Fin m → VZ ⊗[ℂ] A),
      IsBasisSupported cX SX w.1 → (∀ j, IsBasisSupported cZ SZ (w.2 j)) →
        IsBasisSupported c S (LinearMap.lTensor V σ₀.toLinearMap (Ψ.symm w))) :
    letI := τ
    letI : CommRing laur.1 := laur.2.1
    letI : Algebra ℂ laur.1 := laur.2.2.1
    IsHodgeRestrictedDecomposition ops data (eqToIso hA).toAlgEquiv c cX cZ S SX SZ jb σ₀
      τc ςc Ψ := by
  let _ : TopologicalSpace A := τ
  let _ : CommRing laur.1 := laur.2.1
  let _ : Algebra ℂ laur.1 := laur.2.2.1
  have hQb := hcoords.curve_and_bulk hA
  simp only [hρ, coneBulkZeroRestrictionOfEq_def] at hJ
  have hfinv := hodgeFixed_formalInversion degA hdegA laur hlaur degC wt hwt_pos hwt_fin data
    ops hcoords (eqToIso hA).toAlgEquiv (fun _ => rfl) jb hjb S SX SZ heven σ₀ hσ₀ τc ςc hJ
  exact ⟨hjb, hwt_pos, hQb.1, hQb.2, hσ₀, hX, hZ, ⟨heven, hfinv⟩, hΨ, hsupp, hsymm⟩

section

attribute [local irreducible] blowupCoefficientRings actualZBulkSeriesRing
attribute [local irreducible] Scheme.IdealSheafData.blowUp
attribute [local irreducible] admissibleSubstitution quantumPoincareBasis
attribute [local irreducible] admissibleParameterPullback smoothCenterBlowupVariety
attribute [local irreducible] oneCycleGroup
attribute [local irreducible] equivariantCurveLattice laurentQuantumModules

variable (X Z : SmoothProjectiveComplexVariety)
  (I : X.scheme.IdealSheafData)
  [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
  (eZ : Z.over ≅ Over.mk (I.subschemeι ≫ X.over.hom))
  (r : ℕ) (hr : 2 ≤ r)
  (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
    (m : ℕ∞) = Order.coheight z ∧
    ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
  (g : degenerationGeometry X.over I)
  (ω : AmpleRealDivisorClass DeformationCenter[X.over,I].blowUp)
  (N : FiniteLocallyFreeSheaf.FixedRank Z.scheme r)
  (hN : Nonempty (N.1.obj ≅ SheafOfModules.dual
    (Scheme.Hom.conormal (eZ.hom.left ≫ I.subschemeι)).obj))
  (ℓX : ((oneCycleGroup X.over.left ⧸
    (⨅ L : InvertibleSheaf X.over.left, (oneCyclePairing X.over.hom L).ker)) ×
      (Fin 3 → ℤ)) →+ ℝ)
  (hℓX : ∀ x ∈ (equivariantCurveLattice ℂ X.over I r hr hcodim
    (standardProjectiveLineScalingAction Base) g).2.1.2.1, x ≠ 0 → 0 < ℓX x)
  (hiX : ℓX ∈ @interior _
    (TopologicalSpace.induced (fun f : _ →+ ℝ => (f : _ → ℝ)) inferInstance)
    {f | ∀ c : (equivariantCurveLattice ℂ X.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) g).2.1.2.1, 0 ≤ f c.val})
  (ℓXt : ((oneCycleGroup X.over.left ⧸
    (⨅ L : InvertibleSheaf X.over.left, (oneCyclePairing X.over.hom L).ker)) ×
      (Fin 3 → ℤ)) →+ ℝ)
  (hℓXt : ∀ x ∈ (equivariantCurveLattice ℂ X.over I r hr hcodim
    (standardProjectiveLineScalingAction Base) g).2.1.2.2, x ≠ 0 → 0 < ℓXt x)
  (hiXt : ℓXt ∈ @interior _
    (TopologicalSpace.induced (fun f : _ →+ ℝ => (f : _ → ℝ)) inferInstance)
    {f | ∀ c : (equivariantCurveLattice ℂ X.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) g).2.1.2.2, 0 ≤ f c.val})
  (db : {a : ℕ // 0 < a} → ℕ)

local notation "𝔸" => (blowupCoefficientRings (K := ℂ) ℂ X.over I r hr hcodim
  (standardProjectiveLineScalingAction Base) g ω ℓX hℓX ℓXt hℓXt db).2.2.2.1

local notation "X̃" => smoothCenterBlowupVariety X I r hr hcodim

set_option cleanup.letToHave false in
/-- Iritani's notes, Corollary 11 (arXiv:2604.10028v2): for ANY decomposition data `D` over `𝔸`
satisfying the Jacobian clause (7) of `iritani_decomposition` and `Hod_X̃(ℂ)`-equivariant
(`IritaniHodgeEquivariance`, T2), with bases `φ_X̃, φ_X, φ_Z` adapted to the rational Hodge classes
along `S_X̃, S_X, S_Z`, and for any bulk-free substitution `σ₀` of `𝔸` for `ops` restricting the
parameter `τ̃` to the Hodge classes (`b_(jXt α) ↦ 0` for `α ∉ S_X̃`, every other `b_k` fixed, and
the bulk-free part `ℂ[z]((a))[[Q_W]]` fixed; `IsBulkFreeSubstitution`): (i) the
formal map `τ̃ ↦ (τ(τ̃), ς_j(τ̃))` restricts to the Hodge classes, with invertible Hodge Jacobian
at `Q = τ̃ = 0` and a two-sided formal substitution inverse in the Hodge coordinates centered at the
image of the source origin; (ii) `Ψ|_τ̃` restricts to an isomorphism of Hodge parts. -/
@[blueprint "ROOT.nonempty.general_nonrational.hodge_fixed_decomposition"]
theorem hodgeFixedDecomposition
    (grading : ℤ × ZMod 2 → Submodule ℂ 𝔸) [GradedRing grading]
    [SupercommutativeAlgebra 𝔸 grading]
    (𝒜 : ZMod 2 → Submodule ℂ 𝔸) [GradedAlgebra 𝒜]
    (F : ℕ → Ideal 𝔸)
    (gKir : degenerationGeometry X.over I
      ⟨Ttor, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (hKir : DegenerationHyperplaneClasses gKir)
    (hg : g = masterDegenerationGeometryStandard gKir)
    (AX : InvertibleSheaf X.scheme) (hAX : IsAmple X.scheme AX)
    (AXt : InvertibleSheaf (X̃).scheme) (hAXt : IsAmple (X̃).scheme AXt)
    (LX : ℕ) (φX : Module.Basis (Fin (LX + 1)) ℚ (DirectSum ℕ (fun n =>
      Singular.Cohomology ℚ (TopCat.of (ComplexPoint X.over)) n)))
    (eX : Fin (LX + 1) → ℕ) (hφX : ∀ i, ∃ a, φX i = DirectSum.of _ (eX i) a)
    (hunitX : φX 0 = DirectSum.of _ 0 (Singular.cohomologyUnitZero ℚ
      (TopCat.of (ComplexPoint X.over))))
    (jX : Fin (LX + 1) → {a : ℕ // 0 < a}) (hjX : Function.Injective jX)
    (hdegreeX : ∀ i, db (jX i) = eX i)
    (LXt : ℕ) (φXt : Module.Basis (Fin (LXt + 1)) ℚ (DirectSum ℕ (fun n =>
      Singular.Cohomology ℚ (TopCat.of (ComplexPoint (X̃).over)) n)))
    (eXt : Fin (LXt + 1) → ℕ) (hφXt : ∀ i, ∃ a, φXt i = DirectSum.of _ (eXt i) a)
    (hunitXt : φXt 0 = DirectSum.of _ 0 (Singular.cohomologyUnitZero ℚ
      (TopCat.of (ComplexPoint (X̃).over))))
    (jXt : Fin (LXt + 1) → {a : ℕ // 0 < a}) (hjXt : Function.Injective jXt)
    (hdegreeXt : ∀ i, db (jXt i) = eXt i)
    (AZ : InvertibleSheaf Z.scheme) (hAZ : IsAmple Z.scheme AZ)
    (LZ : ℕ) (φZ : Module.Basis (Fin (LZ + 1)) ℚ (DirectSum ℕ (fun n =>
      Singular.Cohomology ℚ (TopCat.of (ComplexPoint Z.over)) n)))
    (eC : Fin (LZ + 1) → ℕ) (hφZ : ∀ i, ∃ a, φZ i = DirectSum.of _ (eC i) a)
    (hunitZ : φZ 0 = DirectSum.of _ 0 (Singular.cohomologyUnitZero ℚ
      (TopCat.of (ComplexPoint Z.over))))
    (jZ : Fin (LZ + 1) → {a : ℕ // 0 < a}) (hjZ : Function.Injective jZ)
    (hdZ : ∀ i, db (jZ i) = eC i)
    (τA : TopologicalSpace 𝔸) (z a : 𝔸)
    (Q : (equivariantCurveLattice ℂ X.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) g).2.1.1 → 𝔸)
    (b : {k : ℕ // 0 < k} → 𝔸)
    (hpres : CenterLaurentOperatorsPresented X Z I eZ r hr hcodim
      (standardProjectiveLineScalingAction Base) g ω N hN AZ hAZ LZ φZ eC hφZ hunitZ
      db jZ hjZ hdZ ℓX hℓX ℓXt hℓXt τA z a Q b)
    (ops : @LaurentConeBulkOperators 𝔸 _ _ τA _ _ db z a Q b)
    (hb : ∀ k, b k ∈ grading (2 - (db k : ℤ), (db k : ZMod 2)))
    (n : ℕ) (hn : SmoothOfRelativeDimension n X.over.hom)
    (hnZ : SmoothOfRelativeDimension (n - r) (I.subschemeι ≫ X.over.hom)) (hrn : r ≤ n)
    (hstruct : IsActualConeBulkStructure (blowupTargetCompletion (K := ℂ) ℂ X.over I r hr hcodim
    (standardProjectiveLineScalingAction Base) g ω db).2.2.2
      ((fun {A B : AlgCat ℂ} (i : A ≅ B) => (i.toAlgEquiv : A ≃ₐ[ℂ] B))
        (eqToIso (blowupTargetCompletion_eq (K := ℂ) ℂ X.over I r hr hcodim
          (standardProjectiveLineScalingAction Base) g ω ℓX hℓX ℓXt hℓXt db))) grading 𝒜 F)
    (D : IritaniDecompositionData X Z I eZ r hr hcodim g ω N hN ℓX hℓX hiX ℓXt hℓXt hiXt db grading 𝒜 F gKir hKir AX hAX AXt hAXt LX φX eX hφX hunitX jX hjX hdegreeX
      LXt φXt eXt hφXt hunitXt jXt hjXt hdegreeXt AZ hAZ LZ φZ eC hφZ hunitZ jZ hjZ hdZ hg hstruct)
    (hJ : IritaniJacobianClause X Z I eZ r hr hcodim g ω N hN ℓX hℓX hiX ℓXt hℓXt hiXt db grading 𝒜 F gKir hKir AX hAX AXt hAXt LX φX eX hφX hunitX jX hjX hdegreeX
      LXt φXt eXt hφXt hunitXt jXt hjXt hdegreeXt AZ hAZ LZ φZ eC hφZ hunitZ jZ hjZ hdZ τA z a Q b hpres ops hg hstruct D)
    (hH : IritaniHodgeEquivariance X Z I eZ r hr hcodim g ω N hN ℓX hℓX hiX ℓXt hℓXt hiXt db grading 𝒜 F gKir hKir AX hAX AXt hAXt LX φX eX hφX hunitX jX hjX hdegreeX
      LXt φXt eXt hφXt hunitXt jXt hjXt hdegreeXt AZ hAZ LZ φZ eC hφZ hunitZ jZ hjZ hdZ τA z a Q b ops n hn hnZ hrn hg hstruct D)
    (SXt : Finset (Fin (LXt + 1))) (SX : Finset (Fin (LX + 1))) (SZ : Finset (Fin (LZ + 1)))
    (hSXt : IsHodgeAdaptedBasis X̃ φXt SXt) (hSX : IsHodgeAdaptedBasis X φX SX)
    (hSZ : IsHodgeAdaptedBasis Z φZ SZ)
    (σ₀ : 𝔸 →ₐ[ℂ] 𝔸)
    (hσ₀ : @IsBulkFreeSubstitution 𝔸 _ _ τA _ _ db z a Q b ops σ₀
      (fun k => if ∃ α ∉ SXt, jXt α = k then 0 else b k)) :
    letI := τA
    letI := (blowupLaurent ℂ (r : ℤ)).2.1
    letI := (blowupLaurent ℂ (r : ℤ)).2.2.1
    let tc := blowupTargetCompletion (K := ℂ) ℂ X.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) g ω db
    IsHodgeRestrictedDecomposition (m := r - 1) ops tc.2.2.2
      ((fun {A B : AlgCat ℂ} (i : A ≅ B) => (i.toAlgEquiv : A ≃ₐ[ℂ] B))
        (eqToIso (blowupTargetCompletion_eq (K := ℂ) ℂ X.over I r hr hcodim
          (standardProjectiveLineScalingAction Base) g ω ℓX hℓX ℓXt hℓXt db)))
      (quantumPoincareBasis X̃ φXt).1 (quantumPoincareBasis X φX).1 (quantumPoincareBasis Z φZ).1
      SXt SX SZ jXt σ₀ D.1.1.1 (fun j => (D.2.1 j).1.1) D.2.2.1 := by
  classical
  rename_i iInt iSm iGr iSc iGa
  have hch := @hodgeFixed_jacobianRestriction X Z I iInt iSm eZ r hr hcodim g ω N hN
    ℓX hℓX hiX ℓXt hℓXt hiXt db grading iGr iSc 𝒜 iGa F hstruct gKir hKir hg AX hAX AXt hAXt LX φX eX hφX
    hunitX jX hjX hdegreeX LXt φXt eXt hφXt hunitXt jXt hjXt hdegreeXt AZ hAZ LZ φZ eC hφZ hunitZ
    jZ hjZ hdZ τA z a Q b hpres ops D hJ
  refine Exists.elim hch (fun ρl hρl' => ?_)
  have hρl := hρl'.1
  have hJρ := hρl'.2
  let : TopologicalSpace 𝔸 := τA
  let : FiniteDimensional ℚ (⨁ k : ℕ,
      (Singular.Cohomology ℚ (TopCat.of (ComplexPoint X̃.over)) k : Type)) :=
    (componentwiseBettiHodgeFacts X̃.over).1
  have hcore := hodgeFixed_equivariantCore (L := (blowupLaurent ℂ (r : ℤ)).1) ops ρl
    (quantumPoincareBasis X̃ φXt).1 (quantumPoincareBasis X φX).1 (quantumPoincareBasis Z φZ).1
    jXt hjXt SXt SX SZ D.1.1.1 (fun j => (D.2.1 j).1.1) D.2.2.1 D.2.2.property
    (@smoothProjectiveHodgeGroupMatrices
      (⨁ k : ℕ, (Singular.Cohomology ℚ (TopCat.of (ComplexPoint X̃.over)) k : Type))
      _ _ (componentwiseBettiHodgeFacts X̃.over).1
      (smoothProjectiveBettiHodgeStructure X̃.over) (Fin (LXt + 1)) inferInstance inferInstance φXt)
    (fun M MX MZ => IsDecompositionIntertwining φXt φX φZ
      (blowupDecompositionComponents X Z I eZ r hr hcodim n hn hnZ hrn).1
      (blowupDecompositionComponents X Z I eZ r hr hcodim n hn hnZ hrn).2 M MX MZ)
    hH
    (fun M hM β α h => by
      rw [hdegreeXt, hdegreeXt]
      exact smoothProjectiveHodgeGroupMatrices_degree X̃ φXt eXt hφXt hM h)
    (fun M hM α hα β =>
      smoothProjectiveHodgeGroupMatrices_hodge_column _ (smoothProjectiveBettiHodgeStructure X̃.over)
        φXt hM ((hSXt.1 α).1 hα) β)
    (fun M hM MX MZ hint =>
      decomposition_hodge_column X Z I eZ r hr hcodim n hn hnZ hrn φXt φX φZ SX SZ
        (fun i hi => (hSX.1 i).1 hi) (fun l hl => (hSZ.1 l).1 hl) hM hint)
    (fun W _ _ v w h =>
      decomposition_fixed_supported X Z I eZ r hr hcodim n hn hnZ hrn φXt φX φZ SX SZ
        hSX.2 hSZ.2 v w h)
    (fun W _ _ v h => smoothProjectiveHodgeGroupMatrices_fixed_supported X̃ φXt SXt hSXt.2 v h)
    (fun M σ hσ x => by
      rw [hρl, hρl]
      exact zeroRestriction_linearSubstitution X Z I eZ r hr hcodim g ω N hN ℓX hℓX ℓXt hℓXt db
        AZ hAZ LZ φZ eC hφZ hunitZ jZ hjZ hdZ τA z a Q b hpres ops jXt M hjXt σ hσ x)
    hJρ σ₀ hσ₀
  intro tc
  let hEq := blowupTargetCompletion_eq (K := ℂ) ℂ X.over I r hr hcodim
    (standardProjectiveLineScalingAction Base) g ω ℓX hℓX ℓXt hℓXt db
  have hfacts := @blowupTargetCompletion_wt_facts X Z I iInt iSm eZ r hr hcodim g ω N hN
    ℓX hℓX ℓXt hℓXt db AZ hAZ LZ φZ eC hφZ hunitZ jZ hjZ hdZ τA z a Q b hpres
  have heven : ∀ α : SXt, Even (db (jXt α)) := fun α =>
    (hdegreeXt α.1).symm ▸ hodgeAdapted_even_degree X̃ φXt eXt hφXt SXt hSXt α
  have hrestr := fun y : 𝔸 => (hρl y).trans
    (masterZeroRestriction_eq_ofEq X I r hr hcodim g ω ℓX hℓX ℓXt hℓXt db y)
  -- the cone of curve classes under its name in the statement
  have hpos : ∀ q : (equivariantCurveLattice ℂ X.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) g).2.1.1, q ≠ 0 → 0 < tc.2.2.1 q := hfacts.1
  have hfin : ∀ R : ℝ, {q : (equivariantCurveLattice ℂ X.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) g).2.1.1 | tc.2.2.1 q ≤ R}.Finite :=
    blowupTargetCompletion_wt_finite X I r hr hcodim g ω db
  have hcoords : LaurentConeBulkCoordinatesOn (if Even (r : ℤ) then (-2 : ℤ) else -1)
      (blowupLaurent ℂ (r : ℤ)) (equivariantCurveLattice ℂ X.over I r hr hcodim
        (standardProjectiveLineScalingAction Base) g).2.1.1 tc.2.1 tc.2.2.1 db tc.2.2.2
      𝔸 τA z a Q b := hfacts.2
  -- the same substitution, with the condition decided classically
  have hσ₁ : @IsBulkFreeSubstitution 𝔸 _ _ τA _ _ db z a Q b ops σ₀
      (fun k => @ite _ (∃ α ∉ SXt, jXt α = k) (Classical.propDecidable _) 0 (b k)) := by
    refine Eq.mp (congrArg _ (funext fun k => ?_)) hσ₀
    congr
  exact isHodgeRestrictedDecomposition_of_presentation
    (C := (equivariantCurveLattice ℂ X.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) g).2.1.1)
    (if Even (r : ℤ) then (-2 : ℤ) else -1) (by split_ifs <;> decide)
    (blowupLaurent ℂ (r : ℤ)) rfl tc.2.1 tc.2.2.1 hpos hfin tc.2.2.2 hEq hcoords ops
    (quantumPoincareBasis X̃ φXt).1 (quantumPoincareBasis X φX).1 (quantumPoincareBasis Z φZ).1
    SXt SX SZ jXt hjXt heven σ₀ hσ₁ D.1.1.1 (fun j => (D.2.1 j).1.1) D.2.2.1 ρl hrestr
    hcore.1 hcore.2.1 hcore.2.2.1 D.2.2.property hcore.2.2.2.1 hcore.2.2.2.2

end

end HodgeAtoms
