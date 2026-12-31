module

public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.connection_clause
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.parameter_laurent_support
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.homogeneity_clause
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.degree_two_clause
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_clause
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.jacobian_clause
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.xy_free_clause
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.reconstruction_link.is_value
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.kirwan_core.slice_decomposition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent
public import HodgeAtoms.Nodes.«def».iritani.kirwan_slice_series
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_kirwan_classes
public import HodgeAtoms.Nodes.«def».iritani.finite_cone_bulk_completion
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_frame
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.curve_energy_and_cone_filtrations
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fourier_connection_intertwining.base_fourier_maps.child1.lattice_independent_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fourier_connection_intertwining.base_fourier_maps.child1.blowup_target_completion.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.kirwan_core.decomposition_of_matrices.cohomology_bases
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_resultant.specialization_images.parity_helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.iritani_blowup_initial_classes_exists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.initial_clause.coordinates
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.gysin_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.euler_intertwining.child1.cone_bulk_z_coefficient_ext.laurent_separation
import HodgeAtoms.Nodes.«def».iritani.admissible_coordinate_inverse.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.descended_connection_formulas.api

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.jacobian_clause.iff.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.jacobian.clause.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.directions.xy_free
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.initial_clause.clause
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.initial_clause.origin
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.stride_conjuncts.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.directions.support
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.directions.assembly.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.descended_connection_formulas.comparison_support

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped DirectSum TensorProduct Classical MonObj AlgebraicGeometry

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


local notation "Center[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "HCat" => fun (U : TopCat) n =>
  U.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n

local notation "HT" => fun (B : TopCat) (q : ℕ) =>
  B.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q
local notation "unitClassT" => fun (B : TopCat) =>
  (B.singularCochainComplex (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ)).homologyπ 0
    (B.constSingularCocycle ℂ (𝟙 _))
local notation "KIdx(" a "," b "," r ")" => (Σ q, a q) ⊕ (Σ q, Fin (r - 1) × b q)
local notation "𝒮(" p "," e "," A ")" => TauCeti.NovikovSeries
  (TauCeti.SuperMvPowerSeries p (AlgHom.id A A)) _ e
local notation "Zsub[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)

section

private theorem clauses_naturality {T U : TopCat.{0}} (n : ℕ) (f : T ⟶ U) (x : HCat U n) :
    ((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) n).mapIso
      (bettiHcCochainIso ℂ T)).toLinearEquiv (TopCat.singularCohomologyMap f n x) =
    Singular.cohomologyMap ℂ n f
      (((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) n).mapIso
        (bettiHcCochainIso ℂ U)).toLinearEquiv x) := by
  let B (S : TopCat.{0}) (m : ℕ) : HCat S m ≃ₗ[ℂ] Singular.Cohomology ℂ S m :=
    ((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) m).mapIso
      (bettiHcCochainIso ℂ S)).toLinearEquiv
  have hBC (S : TopCat.{0}) (m : ℕ) (y : HCat S m) :
      (cochainModelComparison ℂ S m).hom (B S m y) = y :=
    (B S m).injective (bettiHcCochainIso_cochainModelComparison ℂ S m (B S m y))
  have hCB (S : TopCat.{0}) (m : ℕ) (y : Singular.Cohomology ℂ S m) :
      (B S m).symm y = (cochainModelComparison ℂ S m).hom y :=
    (B S m).injective ((B S m).apply_symm_apply y |>.trans
      (bettiHcCochainIso_cochainModelComparison ℂ S m y).symm)
  change B T n (TopCat.singularCohomologyMap f n x) = Singular.cohomologyMap ℂ n f (B U n x)
  apply (B T n).symm.injective
  rw [LinearEquiv.symm_apply_apply, hCB, complexCochainModelComparison_naturality, hBC]

private theorem clauses_bulkCoordinates {K : Type} [Fintype K]
    (db : {a : ℕ // 0 < a} → ℕ)
    (τIndex : K ↪ {a : ℕ // 0 < a}) (bulkIndex : K → {a : ℕ // 0 < a})
    (hτIndex : ∀ i, τIndex i = bulkIndex i)
    (mb : ({k : {a : ℕ // 0 < a} // Even (db k)} →₀ ℕ) ×
      Finset {k : {a : ℕ // 0 < a} // Odd (db k)}) :
    let exponent (k : {a : ℕ // 0 < a}) : ℕ :=
      if h : Even (db k) then mb.1 ⟨k, h⟩
      else if h' : Odd (db k) then if ⟨k, h'⟩ ∈ mb.2 then 1 else 0 else 0
    let mbInSlice := ∀ k, exponent k ≠ 0 → k ∈ Set.range bulkIndex
    let coordExponent : K →₀ ℕ :=
      Finsupp.onFinset Finset.univ (fun i => exponent (bulkIndex i)) (by simp)
    (mbInSlice →
      ((Finsupp.mapDomain τIndex coordExponent).subtypeDomain (fun j => Even (db j)),
        (Finsupp.mapDomain τIndex coordExponent).support.subtype (fun j => Odd (db j))) = mb) ∧
    (∀ j, Odd (db (τIndex j)) → coordExponent j ≤ 1) ∧
    (¬ mbInSlice →
      (∃ a ∈ mb.1.support, a.val ∉ Finset.univ.map τIndex) ∨
        (∃ a ∈ mb.2, a.val ∉ Finset.univ.map τIndex)) := by
  intro exponent mbInSlice coordExponent
  have hrange_eq : Set.range τIndex = Set.range bulkIndex := by
    ext k
    simp only [Set.mem_range, hτIndex]
  refine ⟨?_, ?_, ?_⟩
  · intro hmb
    have hmap (k : {a : ℕ // 0 < a}) :
        Finsupp.mapDomain τIndex coordExponent k = exponent k := by
      by_cases hk : k ∈ Set.range τIndex
      · obtain ⟨i, rfl⟩ := hk
        rw [Finsupp.mapDomain_apply_of_injective τIndex.injective,
          show coordExponent i = exponent (bulkIndex i) from Finsupp.onFinset_apply,
          ← hτIndex i]
      · have hk0 : exponent k = 0 := by
          by_contra hne
          exact hk (hrange_eq.symm ▸ hmb k hne)
        rw [Finsupp.mapDomain_of_notMem_range _ _ hk, hk0]
    apply Prod.ext
    · ext a
      rw [Finsupp.subtypeDomain_apply, hmap]
      simp only [exponent, a.property, ↓reduceDIte]
    · ext a
      simp only [Finset.mem_subtype, Finsupp.mem_support_iff]
      rw [hmap]
      simp only [exponent, a.property, Nat.not_even_iff_odd.mpr a.property, ↓reduceDIte]
      split_ifs with hmem
      · simp only [ne_eq, one_ne_zero, not_false_eq_true, hmem]
      · simp only [ne_eq, not_true_eq_false, hmem]
  · intro j hj
    rw [show coordExponent j = exponent (bulkIndex j) from Finsupp.onFinset_apply, ← hτIndex j]
    simp only [exponent, hj, Nat.not_even_iff_odd.mpr hj, ↓reduceDIte]
    split_ifs <;> omega
  · intro hmb
    change ¬ (∀ k, exponent k ≠ 0 → k ∈ Set.range bulkIndex) at hmb
    push Not at hmb
    obtain ⟨k, hkne, hk⟩ := hmb
    have hkcoords : k ∉ Finset.univ.map τIndex := by
      intro hm
      rw [Finset.mem_map] at hm
      obtain ⟨i, _, hi⟩ := hm
      exact hk ⟨i, (hτIndex i).symm.trans hi⟩
    rcases Nat.even_or_odd (db k) with heven | hodd'
    · left
      refine ⟨⟨k, heven⟩, ?_, hkcoords⟩
      rw [Finsupp.mem_support_iff]
      simpa only [exponent, heven, ↓reduceDIte] using hkne
    · right
      refine ⟨⟨k, hodd'⟩, ?_, hkcoords⟩
      by_contra hmem
      apply hkne
      simp only [exponent, hodd', Nat.not_even_iff_odd.mpr hodd', ↓reduceDIte, hmem, ↓reduceIte]

private theorem clauses_sliceTransport {α β A B C V : Type} [Fintype α] [Fintype β]
    [Ring A] [Algebra ℂ A] [Ring B] [Algebra ℂ B]
    [AddCommMonoid C] [Module ℂ C] [AddCommGroup V] [Module ℂ V]
    (e : A ≃ₐ[ℂ] B) (L : B →ₗ[ℂ] C) (ℓ : C →ₗ[ℂ] ℂ)
    (bs : Module.Basis α ℂ V)
    (u : α → A) (w : β → A) (v : β → V) (val : β → ℂ)
    (hu : ∀ l, u l = ∑ s, bs.repr (v s) l • w s)
    (hw : ∀ s, ℓ (L (e (w s))) = val s) :
    ∑ l, ℓ (L (e (u l))) • bs l = ∑ s, val s • v s := by
  let f : A →ₗ[ℂ] ℂ := ℓ.comp (L.comp e.toLinearMap)
  have hf : ∀ x, f x = ℓ (L (e x)) := fun _ => rfl
  calc
    ∑ l, ℓ (L (e (u l))) • bs l
        = ∑ l, f (u l) • bs l := rfl
    _ = ∑ l, (∑ s, bs.repr (v s) l * val s) • bs l := by
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [hu l, map_sum]
        congr 1
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [map_smul, smul_eq_mul, hf, hw s]
    _ = ∑ l, ∑ s, (bs.repr (v s) l * val s) • bs l := by
        simp only [Finset.sum_smul]
    _ = ∑ s, ∑ l, (bs.repr (v s) l * val s) • bs l :=
        Finset.sum_comm
    _ = ∑ s, val s • ∑ l, bs.repr (v s) l • bs l := by
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [mul_comm, mul_smul]
    _ = ∑ s, val s • v s := by
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [bs.sum_repr]

private theorem clauses_tensorCoordVanish {α β A B C V : Type} [Fintype α] [Fintype β]
    [Ring A] [Algebra ℂ A] [Ring B] [Algebra ℂ B]
    [AddCommMonoid C] [Module ℂ C] [AddCommGroup V] [Module ℂ V]
    (e : A ≃ₐ[ℂ] B) (L : B →ₗ[ℂ] C) (ℓ : C →ₗ[ℂ] ℂ)
    (bOld : Module.Basis α ℂ V) (bNew : Module.Basis β ℂ V)
    (x : V ⊗[ℂ] A) (val : β → A)
    (hx : x = ∑ s : β, bNew s ⊗ₜ[ℂ] val s)
    (hvan : ∀ l : α, ℓ (L (e (TensorProduct.lid ℂ A (LinearMap.rTensor A (bOld.coord l) x)))) = 0)
    (s0 : β) :
    ℓ (L (e (val s0))) = 0 := by
  have hcoord : bNew.coord s0 = ∑ l : α, bNew.repr (bOld l) s0 • bOld.coord l := by
    ext v
    have hrepr : bNew.repr v s0 = ∑ l : α, bNew.repr (bOld l) s0 * bOld.repr v l := by
      conv_lhs => rw [← bOld.sum_repr v]
      rw [map_sum, Finsupp.finsetSum_apply]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [map_smul, Finsupp.smul_apply, smul_eq_mul, mul_comm]
    rw [Module.Basis.coord_apply, hrepr, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [LinearMap.smul_apply, Module.Basis.coord_apply, smul_eq_mul]
  have hval : val s0 = TensorProduct.lid ℂ A (LinearMap.rTensor A (bNew.coord s0) x) := by
    rw [hx, map_sum, map_sum]
    symm
    rw [Finset.sum_eq_single s0]
    · simp only [LinearMap.rTensor_tmul, TensorProduct.lid_tmul, Module.Basis.coord_apply,
        Module.Basis.repr_self, Finsupp.single_eq_same, one_smul]
    · intro s _ hne
      simp only [LinearMap.rTensor_tmul, TensorProduct.lid_tmul, Module.Basis.coord_apply,
        Module.Basis.repr_self_apply, hne, ↓reduceIte, zero_smul]
    · intro hs; exact (hs (Finset.mem_univ s0)).elim
  have hsum : TensorProduct.lid ℂ A (LinearMap.rTensor A (bNew.coord s0) x) =
      ∑ l : α, bNew.repr (bOld l) s0 •
        TensorProduct.lid ℂ A (LinearMap.rTensor A (bOld.coord l) x) := by
    refine TensorProduct.inductionOn x ?_ ?_
    · intro v a
      simp only [LinearMap.rTensor_tmul, TensorProduct.lid_tmul]
      rw [hcoord, LinearMap.sum_apply, Finset.sum_smul]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [LinearMap.smul_apply, smul_eq_mul, mul_smul]
    · intro y z hy hz
      simp only [map_add, hy, hz, smul_add, Finset.sum_add_distrib]
  let f : A →ₗ[ℂ] ℂ := ℓ.comp (L.comp e.toLinearMap)
  change f (val s0) = 0
  rw [hval, hsum, map_sum]
  refine Finset.sum_eq_zero fun l _ => ?_
  rw [map_smul, smul_eq_mul, show f _ = 0 from hvan l, mul_zero]

end

section

attribute [local irreducible] blowupCoefficientRings actualZBulkSeriesRing
attribute [local irreducible] degreewiseBulkCoordinateCompletion
attribute [local irreducible] blowupTargetCompletion blowupLaurent coneBulkCoefficient
attribute [local irreducible] Scheme.IdealSheafData.blowUp
attribute [local irreducible] admissibleSubstitution quantumPoincareBasis
attribute [local irreducible] admissibleParameterPullback smoothCenterBlowupVariety
attribute [local irreducible] oneCycleGroup
attribute [local irreducible] equivariantCurveLattice laurentQuantumModules
attribute [local irreducible] HomologicalComplex.homology
attribute [local irreducible] TauCeti.singularCohomologyFunctor
attribute [local irreducible] borelCohomology
attribute [local irreducible] complexBettiToTauCeti
attribute [local irreducible] ordinaryCohomologyPullback
attribute [local irreducible] AlgebraicGeometry.Point.analyticTopology
attribute [local irreducible] AlgebraicGeometry.Point.chartTopology
attribute [local irreducible] AlgebraicGeometry.LocallyRingedSpace.comp
attribute [local irreducible] AlgebraicGeometry.LocallyRingedSpace.id
attribute [local irreducible] CategoryTheory.Limits.limit.cone
attribute [local irreducible] CategoryTheory.Limits.limit.isLimit
attribute [local irreducible] CategoryTheory.Limits.colimit.cocone
attribute [local irreducible] CategoryTheory.Limits.colimit.isColimit
set_option allowUnsafeReducibility true in
attribute [local irreducible] CategoryTheory.Limits.pullback.cone
set_option allowUnsafeReducibility true in
attribute [local irreducible] CategoryTheory.Limits.pullback.isLimit
attribute [local irreducible] CategoryTheory.Limits.BinaryFan.mk
set_option allowUnsafeReducibility true in
attribute [local irreducible] CategoryTheory.Over.cartesianMonoidalCategory
attribute [local irreducible] CategoryTheory.Over.homMk
attribute [local irreducible] CategoryTheory.Limits.cospan
attribute [local irreducible] CategoryTheory.Limits.IsLimit.pullbackConeEquivBinaryFanFunctor
attribute [local irreducible] ShortComplex.homology
attribute [local irreducible] masterCenterNormalData

variable (X : SmoothProjectiveComplexVariety)
  (I : X.scheme.IdealSheafData)
  [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
  (r : ℕ) (hr : 2 ≤ r)
  (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
    (m : ℕ∞) = Order.coheight z ∧
    ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
  (g : degenerationGeometry X.over I)
  (ω : AmpleRealDivisorClass DeformationCenter[X.over,I].blowUp)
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

local notation "cn" => masterCenterNormalData X I r hr hcodim

set_option cleanup.letToHave false in
/-- The auxiliary descent, applied to the decomposition of the finite slice: the degree-two,
initial, Jacobian and `x, y`-free clauses and the Laurent support of the parameters hold, and only
the curve classes of the base occur in the values. -/
theorem IsKirwanSliceDecomposition.clauses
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
    (jX : Fin (LX + 1) → {a : ℕ // 0 < a}) (hjX : StrictMono jX)
    (hdegreeX : ∀ i, db (jX i) = eX i)
    (LXt : ℕ) (φXt : Module.Basis (Fin (LXt + 1)) ℚ (DirectSum ℕ (fun n =>
      Singular.Cohomology ℚ (TopCat.of (ComplexPoint (X̃).over)) n)))
    (eXt : Fin (LXt + 1) → ℕ) (hφXt : ∀ i, ∃ a, φXt i = DirectSum.of _ (eXt i) a)
    (hunitXt : φXt 0 = DirectSum.of _ 0 (Singular.cohomologyUnitZero ℚ
      (TopCat.of (ComplexPoint (X̃).over))))
    (jXt : Fin (LXt + 1) → {a : ℕ // 0 < a}) (hjXt : StrictMono jXt)
    (hdegreeXt : ∀ i, db (jXt i) = eXt i)
    (AZ : InvertibleSheaf cn.1.scheme) (hAZ : IsAmple cn.1.scheme AZ)
    (LZ : ℕ) (φZ : Module.Basis (Fin (LZ + 1)) ℚ (DirectSum ℕ (fun n =>
      Singular.Cohomology ℚ (TopCat.of (ComplexPoint cn.1.over)) n)))
    (eC : Fin (LZ + 1) → ℕ) (hφZ : ∀ i, ∃ a, φZ i = DirectSum.of _ (eC i) a)
    (hunitZ : φZ 0 = DirectSum.of _ 0 (Singular.cohomologyUnitZero ℚ
      (TopCat.of (ComplexPoint cn.1.over))))
    (jZ : Fin (LZ + 1) → {a : ℕ // 0 < a}) (hjZ : StrictMono jZ)
    (hdZ : ∀ i, db (jZ i) = eC i)
    (τA : TopologicalSpace 𝔸) (z a : 𝔸)
    (Q : (equivariantCurveLattice ℂ X.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) g).2.1.1 → 𝔸)
    (b : {k : ℕ // 0 < k} → 𝔸)
    (hpres : CenterLaurentOperatorsPresented X cn.1 I cn.2.1 r hr hcodim
      (standardProjectiveLineScalingAction Base) g ω cn.2.2.2.2.2.2.1 ⟨cn.2.2.2.2.2.2.2.1⟩ AZ hAZ LZ φZ eC hφZ hunitZ
      db jZ hjZ.injective hdZ ℓX hℓX ℓXt hℓXt τA z a Q b)
    (ops : @LaurentConeBulkOperators 𝔸 _ _ τA _ _ db z a Q b)
    (hb : ∀ k, b k ∈ grading (2 - (db k : ℤ), (db k : ZMod 2)))
    (_hstruct : IsActualConeBulkStructure (blowupTargetCompletion (K := ℂ) ℂ X.over I r hr hcodim
    (standardProjectiveLineScalingAction Base) g ω db).2.2.2
      (((fun {A B : AlgCat ℂ} (i : A ≅ B) => (i.toAlgEquiv : A ≃ₐ[ℂ] B)) (eqToIso (blowupTargetCompletion_eq (K := ℂ) ℂ X.over I r hr hcodim
    (standardProjectiveLineScalingAction Base) g ω ℓX hℓX ℓXt hℓXt db)))) grading 𝒜 F)
    (ψ : Module.Basis (Fin (LXt + 1)) ℚ (DirectSum ℕ (fun n =>
      Singular.Cohomology ℚ (TopCat.of (ComplexPoint (X̃).over)) n)))
    (hψ : ∀ i, ∃ a, ψ i = DirectSum.of _ (eXt i) a)
    (hunitψ : ψ 0 = DirectSum.of _ 0 (Singular.cohomologyUnitZero ℚ
      (TopCat.of (ComplexPoint (X̃).over))))
    {ιX ιZ : ℕ → Type}
    (bX : ∀ q, Module.Basis (ιX q) ℂ (HCat (TopCat.of (ComplexPoint X.over)) q))
    (bZ : ∀ q, Module.Basis (ιZ q) ℂ (HCat (TopCat.of (ComplexPoint Center[X.over,I])) q))
    (hOneX : ∃ i, bX 0 i = TopCat.singularCohomologyZeroOne (k := ℂ)
      (TopCat.of (ComplexPoint X.over)))
    (hOneZ : ∃ i, bZ 0 i = TopCat.singularCohomologyZeroOne (k := ℂ)
      (TopCat.of (ComplexPoint Center[X.over,I])))
    [Fintype (Σ q, ιX q)] [Fintype (Σ q, ιZ q)]
    [Fintype ((Σ q, ιX q) ⊕ (Σ q, Fin (r - 1) × ιZ q))]
    [LinearOrder ((Σ q, ιX q) ⊕ (Σ q, Fin (r - 1) × ιZ q))]
    (bXt : Module.Basis ((Σ q, ιX q) ⊕ (Σ q, Fin (r - 1) × ιZ q)) ℂ
      (OrdinaryCohomologyRing (ComplexPoint (X̃).over) ℂ))
    (iXt : ((Σ q, ιX q) ⊕ (Σ q, Fin (r - 1) × ιZ q)) ≃ Fin (LXt + 1))
    (hXt : ∀ i, bXt i = finiteSliceKirwanClasses X I r hr hcodim gKir hKir bX bZ hOneX hOneZ i)
    (hmono : StrictMono iXt)
    (hdeg : ∀ i, eXt (iXt i) = Sum.elim (fun a => a.1) (fun a => 2 * a.2.1.val + a.1 + 2) i)
    (hψXt : ∀ i, DirectSum.congrLinearEquiv (fun n =>
        ((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) n).mapIso
          (bettiHcCochainIso ℂ (TopCat.of (ComplexPoint (X̃).over)))).toLinearEquiv) (bXt i) =
      (quantumPoincareBasis (X̃) ψ).1 (iXt i))
    {nW : ℕ} (frame : MasterEquivariantFrame X I gKir nW) (one : Fin nW)
    (hOne : frame.basis one = 1)
    (P : MasterFourierParameterSpace X I r hr hcodim gKir
      (fun (c : Fin nW ×ₗ ℕ) => 2 - (frame.degree c.1 : ℤ) - 2 * (c.2 : ℤ)))
    (hP : GeometricFourierUnitFactorization X I r hr hcodim gKir nW frame.basis one frame.degree P)
    (τIndex : KIdx(ιX,ιZ,r) ↪ {a : ℕ // 0 < a}) (hτIndex : ∀ i, τIndex i = jXt (iXt i))
    (V U : KIdx(ιX,ιZ,r) → 𝒮((Sum.elim (fun i => (i.1 : ZMod 2)) (fun i => (i.1 : ZMod 2)) :
        KIdx(ιX,ιZ,r) → ZMod 2),(masterEffectiveEnergy X.over I r hr hcodim gKir
        (masterOrdinaryCurveCoord_surjective X.over I r hr hcodim _ gKir) ω),LaurentSeries ℂ))
    (ΨW : Matrix (KIdx(ιX,ιZ,r)) (KIdx(ιX,ιZ,r)) 𝒮((Sum.elim (fun i => (i.1 : ZMod 2)) (fun i => (i.1 : ZMod 2)) :
        KIdx(ιX,ιZ,r) → ZMod 2),(masterEffectiveEnergy X.over I r hr hcodim gKir
        (masterOrdinaryCurveCoord_surjective X.over I r hr hcodim _ gKir) ω),
        LaurentSeries (LaurentPolynomial ℂ)))
    (hS : IsKirwanSliceSeries X I r hr hcodim gKir ω hKir bX bZ
      (hOneX.imp fun _ hi => hi.trans (TopCat.singularCohomologyZeroOne_def _))
      (hOneZ.imp fun _ hi => hi.trans (TopCat.singularCohomologyZeroOne_def _))
      frame P one hOne hP bXt V U ΨW)
    (D : IritaniDecompositionData X cn.1 I cn.2.1 r hr hcodim g ω cn.2.2.2.2.2.2.1 ⟨cn.2.2.2.2.2.2.2.1⟩ ℓX hℓX hiX ℓXt hℓXt hiXt db
      grading 𝒜 F gKir hKir AX hAX AXt hAXt LX φX eX hφX hunitX jX hjX.injective hdegreeX
      LXt ψ eXt hψ hunitψ jXt hjXt.injective hdegreeXt AZ hAZ LZ φZ eC hφZ hunitZ jZ hjZ.injective hdZ hg _hstruct)
    (t : KIdx(ιX,ιZ,r) → 𝔸) (E : KIdx(ιX,ιZ,r) → KIdx(ιX,ιZ,r) → 𝔸)
    (hD : IsKirwanSliceDecomposition X I r hr hcodim g ω ℓX hℓX hiX ℓXt hℓXt hiXt db grading 𝒜 F gKir hKir hg AX hAX AXt hAXt LX φX eX hφX hunitX jX hjX hdegreeX LXt eXt jXt hjXt hdegreeXt AZ hAZ LZ φZ eC hφZ hunitZ jZ hjZ hdZ _hstruct ψ hψ hunitψ bX bZ bXt τIndex U ΨW D t E)
    (s₁ : ParameterSubstitutionData X cn.1 I cn.2.1 r hr hcodim g ω cn.2.2.2.2.2.2.1 ⟨cn.2.2.2.2.2.2.2.1⟩ ℓX hℓX hiX ℓXt hℓXt hiXt db
        grading 𝒜 F
        (IsLaurentCoefficientMap.ofBlowup AX hAX AXt hAXt LX φX eX hφX hunitX jX hjX.injective hdegreeX
          LXt ψ eXt hψ hunitψ jXt hjXt.injective hdegreeXt))
    (hs₁ : s₁.1.1 = (fun α => b (jXt α)))
    (hconn : IritaniConnectionClause X cn.1 I cn.2.1 r hr hcodim g ω cn.2.2.2.2.2.2.1 ⟨cn.2.2.2.2.2.2.2.1⟩ ℓX hℓX hiX ℓXt hℓXt hiXt db grading 𝒜 F gKir hKir AX hAX AXt hAXt LX φX eX hφX hunitX jX hjX.injective hdegreeX
      LXt ψ eXt hψ hunitψ jXt hjXt.injective hdegreeXt AZ hAZ LZ φZ eC hφZ hunitZ jZ hjZ.injective hdZ τA z a Q b hpres ops hb s₁ hg _hstruct D)
    (hhom : IritaniHomogeneityClause X cn.1 I cn.2.1 r hr hcodim g ω cn.2.2.2.2.2.2.1 ⟨cn.2.2.2.2.2.2.2.1⟩ ℓX hℓX hiX ℓXt hℓXt hiXt db grading 𝒜 F gKir hKir AX hAX AXt hAXt LX φX eX hφX hunitX jX hjX.injective hdegreeX
      LXt ψ eXt hψ hunitψ jXt hjXt.injective hdegreeXt AZ hAZ LZ φZ eC hφZ hunitZ jZ hjZ.injective hdZ hg _hstruct D) :
    IritaniDegreeTwoClause X cn.1 I cn.2.1 r hr hcodim g ω cn.2.2.2.2.2.2.1 ⟨cn.2.2.2.2.2.2.2.1⟩ ℓX hℓX hiX ℓXt hℓXt hiXt db grading 𝒜 F gKir hKir AX hAX AXt hAXt LX φX eX hφX hunitX jX hjX.injective hdegreeX
      LXt ψ eXt hψ hunitψ jXt hjXt.injective hdegreeXt AZ hAZ LZ φZ eC hφZ hunitZ jZ hjZ.injective hdZ hg _hstruct D ∧
      IritaniInitialClause X cn.1 I cn.2.1 r hr hcodim g ω cn.2.2.2.2.2.2.1 ⟨cn.2.2.2.2.2.2.2.1⟩ ℓX hℓX hiX ℓXt hℓXt hiXt db grading 𝒜 F gKir hKir AX hAX AXt hAXt LX φX eX hφX hunitX jX hjX.injective hdegreeX
      LXt ψ eXt hψ hunitψ jXt hjXt.injective hdegreeXt AZ hAZ LZ φZ eC hφZ hunitZ jZ hjZ.injective hdZ hg _hstruct D ∧
      IritaniJacobianClause X cn.1 I cn.2.1 r hr hcodim g ω cn.2.2.2.2.2.2.1 ⟨cn.2.2.2.2.2.2.2.1⟩ ℓX hℓX hiX ℓXt hℓXt hiXt db grading 𝒜 F gKir hKir AX hAX AXt hAXt LX φX eX hφX hunitX jX hjX.injective hdegreeX
      LXt ψ eXt hψ hunitψ jXt hjXt.injective hdegreeXt AZ hAZ LZ φZ eC hφZ hunitZ jZ hjZ.injective hdZ τA z a Q b hpres ops hg _hstruct D ∧
      IritaniXYFreeClause X cn.1 I cn.2.1 r hr hcodim g ω cn.2.2.2.2.2.2.1 ⟨cn.2.2.2.2.2.2.2.1⟩ ℓX hℓX hiX ℓXt hℓXt hiXt db grading 𝒜 F gKir hKir AX hAX AXt hAXt LX φX eX hφX hunitX jX hjX.injective hdegreeX
      LXt ψ eXt hψ hunitψ jXt hjXt.injective hdegreeXt AZ hAZ LZ φZ eC hφZ hunitZ jZ hjZ.injective hdZ τA z a Q b hpres ops hg _hstruct D ∧
      IritaniParameterLaurentSupport r hr
        (blowupTargetCompletion (K := ℂ) ℂ X.over I r hr hcodim
          (standardProjectiveLineScalingAction Base) g ω db).2.2.2
        ((fun {A B : AlgCat ℂ} (i : A ≅ B) => (i.toAlgEquiv : A ≃ₐ[ℂ] B)) (eqToIso (blowupTargetCompletion_eq (K := ℂ) ℂ X.over I r hr hcodim
          (standardProjectiveLineScalingAction Base) g ω ℓX hℓX ℓXt hℓXt db)))
        D.1.1.1 (fun j => (D.2.1 j).1.1) ∧
      (let tc := blowupTargetCompletion (K := ℂ) ℂ X.over I r hr hcodim
        (standardProjectiveLineScalingAction Base) g ω db
      let eA : 𝔸 → coneBulkCompletedAlgebra tc.2.2.2 := (eqToIso (blowupTargetCompletion_eq (K := ℂ) ℂ
        X.over I r hr hcodim (standardProjectiveLineScalingAction Base) g ω ℓX hℓX ℓXt hℓXt db)).toAlgEquiv
      ∀ c : tc.1, c.val.2 ≠ 0 →
        (∀ i mb, coneBulkCoefficient tc.2.2.2 c mb (eA (t i)) = 0) ∧
        ∀ i j mb, coneBulkCoefficient tc.2.2.2 c mb (eA (E i j)) = 0) := by
  rename_i hInt hSm hGR hSC hGA hFX hFZ hFK hLO
  have _ := hφXt
  have _ := hunitXt
  have _ := hdeg
  have hD_cmem := @IsKirwanSliceDecomposition.coordinate_mem X I hInt hSm
    r hr hcodim g ω ℓX hℓX hiX ℓXt hℓXt hiXt db
    grading hGR hSC 𝒜 hGA F
    gKir hKir hg AX hAX AXt hAXt
    LX φX eX hφX hunitX jX hjX hdegreeX
    LXt eXt jXt hjXt hdegreeXt
    AZ hAZ LZ φZ eC hφZ hunitZ jZ hjZ hdZ
    _hstruct ψ hψ hunitψ ιX ιZ bX bZ hFK hLO hFX hFZ
    ⇑bXt τIndex U ΨW D t E hD
  have hD_coord := @IsKirwanSliceDecomposition.coordinate X I hInt hSm
    r hr hcodim g ω ℓX hℓX hiX ℓXt hℓXt hiXt db
    grading hGR hSC 𝒜 hGA F
    gKir hKir hg AX hAX AXt hAXt
    LX φX eX hφX hunitX jX hjX hdegreeX
    LXt eXt jXt hjXt hdegreeXt
    AZ hAZ LZ φZ eC hφZ hunitZ jZ hjZ hdZ
    _hstruct ψ hψ hunitψ ιX ιZ bX bZ hFK hLO hFX hFZ
    ⇑bXt τIndex U ΨW D t E hD
  have hD_base := @IsKirwanSliceDecomposition.base X I hInt hSm
    r hr hcodim g ω ℓX hℓX hiX ℓXt hℓXt hiXt db
    grading hGR hSC 𝒜 hGA F
    gKir hKir hg AX hAX AXt hAXt
    LX φX eX hφX hunitX jX hjX hdegreeX
    LXt eXt jXt hjXt hdegreeXt
    AZ hAZ LZ φZ eC hφZ hunitZ jZ hjZ hdZ
    _hstruct ψ hψ hunitψ ιX ιZ bX bZ hFK hLO hFX hFZ
    ⇑bXt τIndex U ΨW D t E hD
  have hD_center := @IsKirwanSliceDecomposition.center X I hInt hSm
    r hr hcodim g ω ℓX hℓX hiX ℓXt hℓXt hiXt db
    grading hGR hSC 𝒜 hGA F
    gKir hKir hg AX hAX AXt hAXt
    LX φX eX hφX hunitX jX hjX hdegreeX
    LXt eXt jXt hjXt hdegreeXt
    AZ hAZ LZ φZ eC hφZ hunitZ jZ hjZ hdZ
    _hstruct ψ hψ hunitψ ιX ιZ bX bZ hFK hLO hFX hFZ
    ⇑bXt τIndex U ΨW D t E hD
  have hD_comp := @IsKirwanSliceDecomposition.comparison X I hInt hSm
    r hr hcodim g ω ℓX hℓX hiX ℓXt hℓXt hiXt db
    grading hGR hSC 𝒜 hGA F
    gKir hKir hg AX hAX AXt hAXt
    LX φX eX hφX hunitX jX hjX hdegreeX
    LXt eXt jXt hjXt hdegreeXt
    AZ hAZ LZ φZ eC hφZ hunitZ jZ hjZ hdZ
    _hstruct ψ hψ hunitψ ιX ιZ bX bZ hFK hLO hFX hFZ
    ⇑bXt τIndex U ΨW D t E hD
  let tc := blowupTargetCompletion (K := ℂ) ℂ X.over I r hr hcodim
    (standardProjectiveLineScalingAction Base) g ω db
  let native := (equivariantCurveLattice ℂ X.over I r hr hcodim _ gKir).2.1.1
  have hcurve : tc.1 = native :=
    (blowupTargetCompletion_monoid (K := ℂ) ℂ X.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) g ω db).trans
      (equivariantCurveLattice_independent X I r hr hcodim g gKir).2.1
  let curveIndex : tc.1 ≃ native :=
    Equiv.cast (congrArg (fun M : AddSubmonoid (_ × (Fin 3 → ℤ)) => ↥M) hcurve)
  have hcurveIndex : ∀ c, (curveIndex c).val = c.val := by
    have hcast : ∀ {L : Type} [AddCommMonoid L] (M N : AddSubmonoid L) (h : M = N) (c : M),
        (Equiv.cast (congrArg (fun K : AddSubmonoid L => ↥K) h) c).val = c.val := by
      intro L _ M N h c; cases h; rfl
    intro c
    exact hcast tc.1 native hcurve c
  let toCompletion := (eqToIso (blowupTargetCompletion_eq (K := ℂ) ℂ X.over I r hr hcodim
    (standardProjectiveLineScalingAction Base) g ω ℓX hℓX ℓXt hℓXt db)).toAlgEquiv
  let : CommRing (blowupLaurent ℂ (r : ℤ)).1 := (blowupLaurent ℂ (r : ℤ)).2.1
  let : Algebra ℂ (blowupLaurent ℂ (r : ℤ)).1 := (blowupLaurent ℂ (r : ℤ)).2.2.1
  let laurCoeff := (blowupLaurent ℂ (r : ℤ)).2.2.2.2.1.2.2
  let sliceCoeff (f : 𝔸) (c : tc.1) mb (zDegree : ℕ) (aDegree : ℤ) : ℂ :=
    laurCoeff zDegree aDegree (coneBulkCoefficient tc.2.2.2 c mb (toCompletion f))
  let s := ramificationIndex (r : ℤ) (by exact_mod_cast hr)
  let stride : ℤ := (s : ℤ) / ((r - 1 : ℕ) : ℤ)
  have hstride : stride = if Even r then 1 else 2 := by
    rw [show stride = ((ramificationIndex (r : ℤ) (by exact_mod_cast hr) : ℕ) : ℤ) /
      ((r - 1 : ℕ) : ℤ) from rfl, ← ramificationIndex_eq_ite r hr]
    have hr1 : 1 ≤ r := by omega
    by_cases h : Even r
    · rw [ite_eq_left h, ite_eq_left h]
      push_cast [Nat.cast_sub hr1]
      apply Int.ediv_eq_of_eq_mul_left (by omega)
      ring
    · rw [ite_eq_right h, ite_eq_right h]
      push_cast [Nat.cast_sub hr1]
      apply Int.ediv_eq_of_eq_mul_left (by omega)
      ring
  let betti (T : TopCat) (n : ℕ) : HCat T n ≃ₗ[ℂ] Singular.Cohomology ℂ T n :=
    ((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) n).mapIso
      (bettiHcCochainIso ℂ T)).toLinearEquiv
  have hcompare (T : TopCat.{0}) (n : ℕ) (x : HCat T n) :
      (complexBettiToTauCeti T).symm (DirectSum.of _ n x) =
        DirectSum.of _ n (betti T n x) := by
    rw [← congr_bettiHcCochainIso_eq_symm, DirectSum.coe_congrLinearEquiv]
    exact DirectSum.lmap_of (fun i => (betti T i).toLinearMap) n x
  let K := KIdx(ιX,ιZ,r)
  let parity : K → ZMod 2 := Sum.elim (fun i => (i.1 : ZMod 2)) (fun i => (i.1 : ZMod 2))
  let energy := masterEffectiveEnergy X.over I r hr hcodim gKir
    (masterOrdinaryCurveCoord_surjective X.over I r hr hcodim _ gKir) ω
  let R := TauCeti.NovikovSeries
    (TauCeti.SuperMvPowerSeries parity (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ)))
    native energy
  let τ : (Σ q, ιX q) → R := fun i => U (.inl i)
  let ς : Fin (r - 1) → (Σ q, ιZ q) → R := fun j i => U (.inr ⟨i.1, j, i.2⟩)
  let bulkIndex (i : K) := jXt (iXt i)
  let exponent
      (mb : ({k : {a : ℕ // 0 < a} // Even (db k)} →₀ ℕ) ×
        Finset {k : {a : ℕ // 0 < a} // Odd (db k)})
      (k : {a : ℕ // 0 < a}) : ℕ :=
    if h : Even (db k) then mb.1 ⟨k, h⟩
    else if h' : Odd (db k) then if ⟨k, h'⟩ ∈ mb.2 then 1 else 0 else 0
  let mbInSlice mb := ∀ k, exponent mb k ≠ 0 → k ∈ Set.range bulkIndex
  let coordExponent mb : K →₀ ℕ :=
    Finsupp.onFinset Finset.univ (fun i => exponent mb (bulkIndex i)) (by simp)
  have hmonomial
      (mb : ({k : {a : ℕ // 0 < a} // Even (db k)} →₀ ℕ) ×
        Finset {k : {a : ℕ // 0 < a} // Odd (db k)}) (hmb : mbInSlice mb) :
      ((Finsupp.mapDomain τIndex (coordExponent mb)).subtypeDomain (fun j => Even (db j)),
        (Finsupp.mapDomain τIndex (coordExponent mb)).support.subtype (fun j => Odd (db j))) = mb :=
    (clauses_bulkCoordinates db τIndex bulkIndex hτIndex mb).1 hmb
  have hodd
      (mb : ({k : {a : ℕ // 0 < a} // Even (db k)} →₀ ℕ) ×
        Finset {k : {a : ℕ // 0 < a} // Odd (db k)}) :
      ∀ j, Odd (db (τIndex j)) → coordExponent mb j ≤ 1 :=
    (clauses_bulkCoordinates db τIndex bulkIndex hτIndex mb).2.1
  have houtside
      (mb : ({k : {a : ℕ // 0 < a} // Even (db k)} →₀ ℕ) ×
        Finset {k : {a : ℕ // 0 < a} // Odd (db k)}) (hmb : ¬ mbInSlice mb) :
      (∃ a ∈ mb.1.support, a.val ∉ Finset.univ.map τIndex) ∨
        (∃ a ∈ mb.2, a.val ∉ Finset.univ.map τIndex) :=
    (clauses_bulkCoordinates db τIndex bulkIndex hτIndex mb).2.2 hmb
  let nativeCoeff (f : R) (c : tc.1) mb (zDegree : ℕ) (aDegree : ℤ) : ℂ :=
    if mbInSlice mb ∧ zDegree = 0 ∧ stride ∣ aDegree then
      (((f.coeff (curveIndex c)).coeff (coordExponent mb)).coeff (aDegree / stride))
    else 0
  let targetX (i : Σ q, ιX q) : Hℂ[X] :=
    DirectSum.of _ i.1 (betti (TopCat.of (ComplexPoint X.over)) i.1 (bX i.1 i.2))
  let targetZ (i : Σ q, ιZ q) : Hℂ[cn.1] :=
    DirectSum.of _ i.1 ((Singular.cohomologyMap ℂ i.1
      (TopCat.ofHom (Point.continuousMap cn.2.1.hom)))
      (betti (TopCat.of (ComplexPoint Center[X.over,I])) i.1 (bZ i.1 i.2)))
  have htargetX (i : Σ q, ιX q) :
      (complexBettiToTauCeti (TopCat.of (ComplexPoint X.over))).symm
        (DirectSum.of _ i.1 (bX i.1 i.2)) = targetX i :=
    hcompare (TopCat.of (ComplexPoint X.over)) i.1 (bX i.1 i.2)
  have htargetZ (i : Σ q, ιZ q) :
      (complexBettiToTauCeti (TopCat.of (ComplexPoint cn.1.over))).symm
        (ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.hom)
          (DirectSum.of (fun q => HT (TopCat.of (ComplexPoint Zsub[X.over,I])) q) i.1
            (bZ i.1 i.2))) = targetZ i := by
    rw [ordinaryCohomologyPullback_of, hcompare]
    exact congrArg
      (DirectSum.of (fun q => Singular.Cohomology ℂ (TopCat.of (ComplexPoint cn.1.over)) q) i.1)
      (clauses_naturality (T := TopCat.of (ComplexPoint cn.1.over))
        (U := TopCat.of (ComplexPoint Center[X.over,I])) i.1
        (TopCat.ofHom (Point.continuousMap cn.2.1.hom)) (bZ i.1 i.2))
  have hcoeff_t : ∀ (i : KIdx(ιX,ιZ,r)) (c : tc.1)
      (mb : ({k : {a : ℕ // 0 < a} // Even (db k)} →₀ ℕ) ×
        Finset {k : {a : ℕ // 0 < a} // Odd (db k)})
      (m : ℕ) (k : ℤ),
      sliceCoeff (t i) c mb m k = nativeCoeff (U i) c mb m k := by
    intro i c mb m k
    by_cases hmb : mbInSlice mb
    · have hcoord := hD_coord i c (curveIndex c) (hcurveIndex c)
        (coordExponent mb) m k (hodd mb)
      rw [← hstride, hmonomial mb hmb] at hcoord
      exact hcoord.trans (if_congr (and_iff_right hmb).symm rfl rfl)
    · have hzero : coneBulkCoefficient tc.2.2.2 c mb (toCompletion (t i)) = 0 :=
        (mem_finiteConeBulkCompletion tc.2.2.2 (Finset.univ.map τIndex) (toCompletion (t i))).1
          (hD_cmem i) c mb (houtside mb hmb)
      exact ((congrArg (laurCoeff m k) hzero).trans (map_zero _)).trans
        (ite_eq_right (fun h => hmb h.1)).symm
  have hcoeffX : ∀ c mb m k,
      (∑ l, sliceCoeff (D.1.1.1 l) c mb m k • (quantumPoincareBasis X φX).1 l) =
        ∑ i, nativeCoeff (τ i) c mb m k • targetX i := by
    intro c mb m k
    have hu : ∀ l, D.1.1.1 l =
        ∑ s, (quantumPoincareBasis X φX).1.repr (targetX s) l • t (.inl s) := fun l =>
      (hD_base l).trans (Finset.sum_congr rfl fun s _ =>
        congrArg (fun v => (quantumPoincareBasis X φX).1.repr v l • t (.inl s)) (htargetX s))
    exact clauses_sliceTransport (A := 𝔸) (B := coneBulkCompletedAlgebra tc.2.2.2)
      (C := (blowupLaurent ℂ (r : ℤ)).1)
      toCompletion (coneBulkCoefficient tc.2.2.2 c mb) (laurCoeff m k)
      (quantumPoincareBasis X φX).1 (fun l => D.1.1.1 l) (fun s : Σ q, ιX q => t (.inl s))
      targetX (fun s : Σ q, ιX q => nativeCoeff (τ s) c mb m k) hu
      (fun s : Σ q, ιX q => hcoeff_t (.inl s) c mb m k)
  have hcoeffZ : ∀ j c mb m k,
      (∑ l, sliceCoeff ((D.2.1 j).1.1 l) c mb m k • (quantumPoincareBasis cn.1 φZ).1 l) =
        ∑ i, nativeCoeff (ς j i) c mb m k • targetZ i := by
    intro j c mb m k
    have hu : ∀ l, (D.2.1 j).1.1 l =
        ∑ s, (quantumPoincareBasis cn.1 φZ).1.repr (targetZ s) l •
          t (.inr ⟨s.1, j, s.2⟩) := fun l =>
      (hD_center j l).trans (Finset.sum_congr rfl fun s _ =>
        congrArg (fun v => (quantumPoincareBasis cn.1 φZ).1.repr v l • t (.inr ⟨s.1, j, s.2⟩))
          (htargetZ s))
    exact clauses_sliceTransport (A := 𝔸) (B := coneBulkCompletedAlgebra tc.2.2.2)
      (C := (blowupLaurent ℂ (r : ℤ)).1)
      toCompletion (coneBulkCoefficient tc.2.2.2 c mb) (laurCoeff m k)
      (quantumPoincareBasis cn.1 φZ).1 (fun l => (D.2.1 j).1.1 l)
      (fun s : Σ q, ιZ q => t (.inr ⟨s.1, j, s.2⟩)) targetZ
      (fun s : Σ q, ιZ q => nativeCoeff (ς j s) c mb m k) hu
      (fun s : Σ q, ιZ q => hcoeff_t (.inr ⟨s.1, j, s.2⟩) c mb m k)
  let fourier := finiteSliceNormalizedSeries X I r hr hcodim gKir hKir bX bZ hOneX hOneZ
    nW frame.basis one frame.degree hOne frame.homogeneous P hP bXt ω
  let gen (i : K) : R := TauCeti.NovikovSeries.single 0
    (TauCeti.SuperMvPowerSeries.X parity (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ)) i)
  have hinv := hS.inverse
  rw [isAdmissibleCoordinateInverse_iff] at hinv
  have hVzero : ∀ i, ((V i).coeff 0).coeff 0 = 0 := fun i => (hinv i).1
  have hVsub : ∀ i,
      NovikovSuperSubstitution parity energy V (fourier.1 i) (gen i) ∧
        NovikovSuperSubstitution parity energy fourier.1 (V i) (gen i) :=
    fun i => ⟨(hinv i).2.1, (hinv i).2.2⟩
  have hτsub : ∀ i : Σ q, ιX q,
      NovikovSuperSubstitution parity energy V (fourier.2.1 i) (τ i) :=
    fun i => hS.substitution (.inl i)
  have hςsub : ∀ (j : Fin (r - 1)) (i : Σ q, ιZ q),
      NovikovSuperSubstitution parity energy V (fourier.2.2 j i) (ς j i) :=
    fun j i => hS.substitution (.inr ⟨i.1, j, i.2⟩)
  have hClauseXY := iritaniAuxiliaryXYFree X cn.1 I cn.2.1 r hr hcodim g ω cn.2.2.2.2.2.2.1 ⟨cn.2.2.2.2.2.2.2.1⟩
    ℓX hℓX hiX ℓXt hℓXt hiXt db grading 𝒜 F gKir hKir
    AX hAX AXt hAXt LX φX eX hφX hunitX jX hjX hdegreeX
    LXt ψ eXt hψ hunitψ jXt hjXt hdegreeXt
    AZ hAZ LZ φZ eC hφZ hunitZ jZ hjZ hdZ
    τA z a Q b hpres ops hb hg _hstruct D s₁ hs₁ hconn
  have hSupp := iritaniAuxiliaryParameterSupport X cn.1 I cn.2.1 r hr hcodim g ω cn.2.2.2.2.2.2.1 ⟨cn.2.2.2.2.2.2.2.1⟩
    ℓX hℓX hiX ℓXt hℓXt hiXt db grading 𝒜 F gKir hKir
    AX hAX AXt hAXt LX φX eX hφX hunitX jX hjX hdegreeX
    LXt ψ eXt hψ hunitψ jXt hjXt hdegreeXt
    AZ hAZ LZ φZ eC hφZ hunitZ jZ hjZ hdZ
    τA z a Q b hpres ops hg _hstruct D hClauseXY
  have hSuppX := hSupp.1
  have hSuppZ := hSupp.2
  have hClauseD2 := iritaniAuxiliaryDegreeTwoClause X cn.1 I cn.2.1 r hr hcodim g ω cn.2.2.2.2.2.2.1 ⟨cn.2.2.2.2.2.2.2.1⟩
    ℓX hℓX hiX ℓXt hℓXt hiXt db grading 𝒜 F gKir hKir
    AX hAX AXt hAXt LX φX eX hφX hunitX jX hjX hdegreeX
    LXt ψ eXt hψ hunitψ jXt hjXt hdegreeXt
    AZ hAZ LZ φZ eC hφZ hunitZ jZ hjZ hdZ hg _hstruct D
  have hLaurent := iritaniSliceStride X cn.1 I cn.2.1 r hr hcodim g ω ℓX hℓX ℓXt hℓXt db
    gKir hKir LX φX LXt ψ jXt LZ φZ
    D.1.1.1 (fun j => (D.2.1 j).1.1)
    (ιX := ιX) (ιZ := ιZ) bX bZ hOneX hOneZ nW
    frame.basis one frame.degree hOne frame.homogeneous P hP bXt hXt iXt hmono hψXt V τ ς curveIndex
    (by with_reducible exact hcurveIndex)
    (by with_reducible exact hVzero)
    (by with_reducible exact hVsub)
    (by with_reducible exact hτsub)
    (by with_reducible exact hςsub)
    (by with_reducible exact hcoeffX)
    (by with_reducible exact hcoeffZ)
  have hOrigin := iritaniOriginSliceCoefficients X cn.1 I cn.2.1 r hr hcodim g ω ℓX hℓX ℓXt hℓXt db
    gKir hKir LX φX LXt ψ jXt LZ φZ eC hφZ hunitZ
    D.1.1.1 (fun j => (D.2.1 j).1.1)
    (ιX := ιX) (ιZ := ιZ) bX bZ hOneX hOneZ nW
    frame.basis one frame.degree hOne frame.homogeneous P hP bXt hXt iXt hmono hψXt V τ ς curveIndex
    (by with_reducible exact hcurveIndex)
    (by with_reducible exact hVzero)
    (by with_reducible exact hVsub)
    (by with_reducible exact hτsub)
    (by with_reducible exact hςsub)
    (by with_reducible exact hcoeffX)
    (by with_reducible exact hcoeffZ)
  have hClauseInit := iritaniAuxiliaryInitialClause X cn.1 I cn.2.1 r hr hcodim g ω cn.2.2.2.2.2.2.1 ⟨cn.2.2.2.2.2.2.2.1⟩
    ℓX hℓX hiX ℓXt hℓXt hiXt db grading 𝒜 F gKir hKir
    AX hAX AXt hAXt LX φX eX hφX hunitX jX hjX hdegreeX
    LXt ψ eXt hψ hunitψ jXt hjXt hdegreeXt
    AZ hAZ LZ φZ eC hφZ hunitZ jZ hjZ hdZ hg _hstruct D
    (by with_reducible exact hOrigin)
  have hJet := iritaniJacobianFromRamification X cn.1 I cn.2.1 r hr hcodim g ω cn.2.2.2.2.2.2.1 ⟨cn.2.2.2.2.2.2.2.1⟩
    ℓX hℓX ℓXt hℓXt db gKir hKir LX φX LXt ψ jXt hjXt
    AZ hAZ LZ φZ eC hφZ hunitZ jZ hjZ hdZ τA z a Q b hpres ops
    D.1.1.1 (fun j => (D.2.1 j).1.1)
    (ιX := ιX) (ιZ := ιZ) bX bZ hOneX hOneZ nW
    frame.basis one frame.degree hOne frame.homogeneous P hP bXt hXt iXt hmono hψXt V τ ς curveIndex
    (by with_reducible exact hcurveIndex)
    (by with_reducible exact hVzero)
    (by with_reducible exact hVsub)
    (by with_reducible exact hτsub)
    (by with_reducible exact hςsub)
    (by with_reducible exact hcoeffX)
    (by with_reducible exact hcoeffZ)
  have hClauseJac := (iritaniJacobianClause_iff X cn.1 I cn.2.1 r hr hcodim g ω cn.2.2.2.2.2.2.1 ⟨cn.2.2.2.2.2.2.2.1⟩
    ℓX hℓX hiX ℓXt hℓXt hiXt db grading 𝒜 F gKir hKir
    AX hAX AXt hAXt LX φX eX hφX hunitX jX hjX.injective hdegreeX
    LXt ψ eXt hψ hunitψ jXt hjXt.injective hdegreeXt
    AZ hAZ LZ φZ eC hφZ hunitZ jZ hjZ.injective hdZ
    τA z a Q b hpres ops hg _hstruct D).mpr (by with_reducible exact hJet)
  have hnotInf : ∀ c : tc.1, c.val.2 ≠ 0 → ¬ (c.val.2 0 = 0 ∧ c.val.2 1 = 0) :=
    fun c hc hinf => by
      have hthird : c.val.2 2 = 0 := by
        have h := equivariantCurveLattice_qW_snd_two_eq_zero (K := ℂ) (R := ℂ)
          (X := X.over) I r hr hcodim _ gKir
          (q := (curveIndex c).val) (curveIndex c).2
        rwa [hcurveIndex c] at h
      exact hc (funext fun ⟨i, hi⟩ => match i, hi with
        | 0, _ => hinf.1
        | 1, _ => hinf.2
        | 2, _ => hthird
        | _ + 3, hi => absurd hi (Nat.not_lt.mpr (Nat.le_add_left 3 _)))
  have hEX := exists_basis_complexBettiToTauCeti (TopCat.of (ComplexPoint X.over)) bX
  let targetBasisX := hEX.choose
  have htargetBasisX_raw := hEX.choose_spec
  have htargetBasisX : ∀ s, targetBasisX s = targetX s :=
    fun s => (htargetBasisX_raw s).trans (htargetX s)
  have hEZ := exists_basis_pullback_iso cn.2.1 bZ
  let targetBasisZ := hEZ.choose
  have htargetBasisZ_raw := hEZ.choose_spec
  have htargetBasisZ : ∀ s, targetBasisZ s = targetZ s :=
    fun s => (htargetBasisZ_raw s).trans (htargetZ s)
  have hPsiExp (a : KIdx(ιX,ιZ,r)) :
      D.2.2.1 ((quantumPoincareBasis (X̃) ψ).1 (iXt a) ⊗ₜ[ℂ] (1 : 𝔸)) =
        (∑ s : Σ q, ιX q, targetBasisX s ⊗ₜ[ℂ] E (.inl s) a,
         fun j => ∑ s : Σ q, ιZ q,
            targetBasisZ s ⊗ₜ[ℂ] E (.inr ⟨s.1, j, s.2⟩) a) := by
    have h := hD_comp a
    rw [← congr_bettiHcCochainIso_eq_symm, hψXt a] at h
    exact h.trans (Prod.ext
      (Finset.sum_congr rfl fun s _ =>
        congrArg (· ⊗ₜ[ℂ] E (.inl s) a) (htargetBasisX_raw s).symm)
      (funext fun j => Finset.sum_congr rfl fun s _ =>
        congrArg (· ⊗ₜ[ℂ] E (.inr ⟨s.1, j, s.2⟩) a) (htargetBasisZ_raw s).symm))
  have hFree := @iritaniComparisonSupport
    X cn.1 I hInt hSm cn.2.1 r hr hcodim g ω cn.2.2.2.2.2.2.1 ⟨cn.2.2.2.2.2.2.2.1⟩
    ℓX hℓX hiX ℓXt hℓXt hiXt db grading hGR hSC 𝒜 hGA F _hstruct gKir hKir hg
    AX hAX AXt hAXt LX φX eX hφX hunitX jX hjX hdegreeX
    LXt ψ eXt hψ hunitψ jXt hjXt hdegreeXt
    AZ hAZ LZ φZ eC hφZ hunitZ jZ hjZ hdZ τA z a Q b hpres ops D hClauseXY
  have hFreeX := hFree.1
  have hFreeZ := hFree.2.1
  refine ⟨hClauseD2, hClauseInit, hClauseJac, hClauseXY, hLaurent, ?_⟩
  change ∀ c : tc.1, c.val.2 ≠ 0 →
    (∀ i mb, coneBulkCoefficient tc.2.2.2 c mb (toCompletion (t i)) = 0) ∧
    ∀ i j mb, coneBulkCoefficient tc.2.2.2 c mb (toCompletion (E i j)) = 0
  intro c hc
  have hni := hnotInf c hc
  refine ⟨?_, ?_⟩
  · intro i mb
    apply blowupLaurent_separation ℂ (r : ℤ)
    intro m k
    change sliceCoeff (t i) c mb m k = 0
    rw [hcoeff_t i c mb m k]
    cases i with
    | inl s0 =>
      have hright : (∑ s : Σ q, ιX q, nativeCoeff (τ s) c mb m k • targetBasisX s) = 0 :=
        (Finset.sum_congr rfl fun s _ =>
          congrArg (nativeCoeff (τ s) c mb m k • ·) (htargetBasisX s)).trans
          ((hcoeffX c mb m k).symm.trans (Finset.sum_eq_zero fun l _ =>
            (congrArg (· • (quantumPoincareBasis X φX).1 l) (hSuppX l c hni mb m k)).trans
              (zero_smul _ _)))
      exact Fintype.linearIndependent_iff.mp targetBasisX.linearIndependent _ hright s0
    | inr x =>
      rcases x with ⟨q, j, v⟩
      have hright : (∑ s : Σ q, ιZ q, nativeCoeff (ς j s) c mb m k • targetBasisZ s) = 0 :=
        (Finset.sum_congr rfl fun s _ =>
          congrArg (nativeCoeff (ς j s) c mb m k • ·) (htargetBasisZ s)).trans
          ((hcoeffZ j c mb m k).symm.trans (Finset.sum_eq_zero fun l _ =>
            (congrArg (· • (quantumPoincareBasis cn.1 φZ).1 l) (hSuppZ j l c hni mb m k)).trans
              (zero_smul _ _)))
      exact Fintype.linearIndependent_iff.mp targetBasisZ.linearIndependent _ hright ⟨q, v⟩
  · intro i j mb
    apply blowupLaurent_separation ℂ (r : ℤ)
    intro m k
    cases i with
    | inl s0 =>
      exact clauses_tensorCoordVanish (A := 𝔸) (B := coneBulkCompletedAlgebra tc.2.2.2)
        (C := (blowupLaurent ℂ (r : ℤ)).1)
        toCompletion (coneBulkCoefficient tc.2.2.2 c mb) (laurCoeff m k)
        (quantumPoincareBasis X φX).1 targetBasisX
        (D.2.2.1 ((quantumPoincareBasis (X̃) ψ).1 (iXt j) ⊗ₜ[ℂ] (1 : 𝔸))).1
        (fun s => E (.inl s) j)
        (congrArg Prod.fst (hPsiExp j))
        (fun l => hFreeX (iXt j) l c hni mb m k)
        s0
    | inr x =>
      rcases x with ⟨q, j', v⟩
      exact clauses_tensorCoordVanish (A := 𝔸) (B := coneBulkCompletedAlgebra tc.2.2.2)
        (C := (blowupLaurent ℂ (r : ℤ)).1)
        toCompletion (coneBulkCoefficient tc.2.2.2 c mb) (laurCoeff m k)
        (quantumPoincareBasis cn.1 φZ).1 targetBasisZ
        ((D.2.2.1 ((quantumPoincareBasis (X̃) ψ).1 (iXt j) ⊗ₜ[ℂ] (1 : 𝔸))).2 j')
        (fun s => E (.inr ⟨s.1, j', s.2⟩) j)
        (congrArg (fun p => p.2 j') (hPsiExp j))
        (fun l => hFreeZ (iXt j) j' l c hni mb m k)
        ⟨q, v⟩

end

end HodgeAtoms
