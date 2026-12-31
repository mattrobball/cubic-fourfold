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
public import HodgeAtoms.Nodes.«def».iritani.kirwan_slice_series
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_kirwan_classes
public import HodgeAtoms.Nodes.«def».iritani.finite_cone_bulk_completion
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_frame
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.curve_energy_and_cone_filtrations
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.source_map_injective.proper_pushforward_effective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fourier_connection_intertwining.base_fourier_maps.child1.lattice_independent_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fourier_connection_intertwining.base_fourier_maps.child1.blowup_target_completion.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.euler_intertwining.presented_coordinates
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_fixed_decomposition.blowup_target_completion_wt_finite
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.bulk_series_value.of_coefficients
import HodgeAtoms.Nodes.«def».iritani.kirwan_slice_series.nonneg
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.kirwan_core.decomposition_of_matrices.cohomology_bases

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.v1.curve_support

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
open Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials
open Nodes.«def».proper_numerical_curve_pushforward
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

section Helpers

attribute [local irreducible] blowupCoefficientRings actualZBulkSeriesRing
attribute [local irreducible] Scheme.IdealSheafData.blowUp
attribute [local irreducible] admissibleSubstitution quantumPoincareBasis
attribute [local irreducible] admissibleParameterPullback smoothCenterBlowupVariety
attribute [local irreducible] oneCycleGroup
attribute [local irreducible] equivariantCurveLattice laurentQuantumModules

/-- When the rational cohomology basis `ψ` of the blowup agrees with the Kirwan basis `bXt` via
the index equivalence `iXt`, the bulk point expressed in the Kirwan basis has `i`-th coordinate
`b (τIndex i)`. -/
theorem kirwan_bulk_point_eq
    (X : SmoothProjectiveComplexVariety)
    (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (LXt : ℕ)
    (ψ : Module.Basis (Fin (LXt + 1)) ℚ (DirectSum ℕ (fun n =>
      Singular.Cohomology ℚ (TopCat.of (ComplexPoint (smoothCenterBlowupVariety X I r hr hcodim).over)) n)))
    (jXt : Fin (LXt + 1) → {a : ℕ // 0 < a})
    {ιX ιZ : ℕ → Type}
    [Fintype (KIdx(ιX,ιZ,r))]
    (bXt : Module.Basis (KIdx(ιX,ιZ,r)) ℂ
      (OrdinaryCohomologyRing (ComplexPoint (smoothCenterBlowupVariety X I r hr hcodim).over) ℂ))
    (iXt : KIdx(ιX,ιZ,r) ≃ Fin (LXt + 1))
    (hψXt : ∀ i, DirectSum.congrLinearEquiv (fun n =>
        ((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) n).mapIso
          (bettiHcCochainIso ℂ (TopCat.of (ComplexPoint (smoothCenterBlowupVariety X I r hr hcodim).over)))).toLinearEquiv) (bXt i) =
      (quantumPoincareBasis (smoothCenterBlowupVariety X I r hr hcodim) ψ).1 (iXt i))
    (τIndex : KIdx(ιX,ιZ,r) ↪ {a : ℕ // 0 < a}) (hτIndex : ∀ i, τIndex i = jXt (iXt i))
    {A : Type} [AddCommMonoid A] [Module ℂ A] (b : {k : ℕ // 0 < k} → A) :
    ∀ i : KIdx(ιX,ιZ,r),
      (∑ α : Fin (LXt + 1), bXt.repr (complexBettiToTauCeti
        (TopCat.of (ComplexPoint (smoothCenterBlowupVariety X I r hr hcodim).over))
        ((quantumPoincareBasis (smoothCenterBlowupVariety X I r hr hcodim) ψ).1 α)) i •
          b (jXt α)) = b (τIndex i) := by
  intro i
  have hcoeff : ∀ α : Fin (LXt + 1),
      complexBettiToTauCeti (TopCat.of (ComplexPoint (smoothCenterBlowupVariety X I r hr hcodim).over))
          ((quantumPoincareBasis (smoothCenterBlowupVariety X I r hr hcodim) ψ).1 α) = bXt (iXt.symm α) := by
    intro α
    have h := hψXt (iXt.symm α)
    have h' : DirectSum.congrLinearEquiv (fun n =>
        ((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) n).mapIso
          (bettiHcCochainIso ℂ (TopCat.of (ComplexPoint (smoothCenterBlowupVariety X I r hr hcodim).over)))).toLinearEquiv)
        (bXt (iXt.symm α)) = (quantumPoincareBasis (smoothCenterBlowupVariety X I r hr hcodim) ψ).1 α := by
      simpa using h
    have hc := congrArg (complexBettiToTauCeti (TopCat.of (ComplexPoint (smoothCenterBlowupVariety X I r hr hcodim).over))) h'
    rw [congr_bettiHcCochainIso_eq_symm (TopCat.of (ComplexPoint (smoothCenterBlowupVariety X I r hr hcodim).over))] at hc
    simpa using hc.symm
  calc
    (∑ α : Fin (LXt + 1), bXt.repr (complexBettiToTauCeti
        (TopCat.of (ComplexPoint (smoothCenterBlowupVariety X I r hr hcodim).over))
          ((quantumPoincareBasis (smoothCenterBlowupVariety X I r hr hcodim) ψ).1 α)) i • b (jXt α))
        = ∑ α : Fin (LXt + 1), bXt.repr (bXt (iXt.symm α)) i • b (jXt α) := by
          refine Finset.sum_congr rfl ?_
          intro α _
          rw [hcoeff α]
    _ = ∑ s : KIdx(ιX,ιZ,r), bXt.repr (bXt s) i • b (jXt (iXt s)) := by
          let g' : KIdx(ιX,ιZ,r) → A :=
            fun s => bXt.repr (bXt s) i • b (jXt (iXt s))
          have hsum := Equiv.sum_comp (iXt.symm : Fin (LXt + 1) ≃ KIdx(ιX,ιZ,r)) g'
          simpa [g'] using hsum
    _ = ∑ s : KIdx(ιX,ιZ,r), (if s = i then (1 : ℂ) else 0) • b (τIndex s) := by
          refine Finset.sum_congr rfl ?_
          intro s _
          rw [Module.Basis.repr_self_apply,
            show jXt (iXt s) = τIndex s from (hτIndex s).symm]
    _ = b (τIndex i) := by
          rw [Finset.sum_eq_single i]
          · simp
          · intro s _ hsi
            simp [hsi]
          · intro hi
            exact absurd (Finset.mem_univ i) hi

/-- The even degree shifts on the exceptional summands preserve parity. -/
theorem kirwanSlice_parity {ιX ιZ : ℕ → Type} (r : ℕ)
    (db : {k : ℕ // 0 < k} → ℕ) (τIndex : KIdx(ιX,ιZ,r) ↪ {k : ℕ // 0 < k})
    (h : ∀ i, db (τIndex i) = Sum.elim (fun a => a.1) (fun a => 2 * a.2.1.val + a.1 + 2) i) :
    let p : KIdx(ιX,ιZ,r) → ZMod 2 := Sum.elim (fun i => (i.1 : ZMod 2)) (fun i => (i.1 : ZMod 2))
    ∀ j, p j = 1 ↔ Odd (db (τIndex j)) := by
    intro p j
    rw [h j]
    rcases j with a | ⟨q, l⟩
    · exact ZMod.natCast_eq_one_iff_odd (n := a.1)
    · rcases l with ⟨m, s⟩
      have hcast : ((2 * m.val + q + 2 : ℕ) : ZMod 2) = (q : ZMod 2) := by
        push_cast
        have h2 : (2 : ZMod 2) = 0 := by decide
        simp only [h2, zero_mul, zero_add]
        ring
      change (q : ZMod 2) = 1 ↔ Odd (2 * m.val + q + 2)
      rw [← ZMod.natCast_eq_one_iff_odd (n := 2 * m.val + q + 2), hcast]

/-- The base curve monoid embeds as exactly the locus with zero auxiliary coordinates. -/
theorem kirwanCurveEmbedding
    (X : SmoothProjectiveComplexVariety)
    (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I)
    (gKir : degenerationGeometry X.over I
      ⟨Ttor, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (curve0 : effectiveNumericalCurveClasses X.structureMap →
        (equivariantCurveLattice ℂ X.over I r hr hcodim _ gKir).2.1.1)
    (hcurve0 : ∀ d, (curve0 d).val = (d.val, 0)) :
    let lat := equivariantCurveLattice ℂ X.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) g
    ∃ h : ∀ d : effectiveNumericalCurveClasses X.structureMap, (d.val, 0) ∈ lat.2.1.1,
      let curve := fun d : effectiveNumericalCurveClasses X.structureMap => (⟨(d.val, 0), h d⟩ : lat.2.1.1)
      Function.Injective curve ∧ ∀ c : lat.2.1.1, c.val.2 = 0 → c ∈ Set.range curve := by
  intro lat
  have hM := (equivariantCurveLattice_independent X I r hr hcodim g gKir).2.1
  have hm : ∀ d : effectiveNumericalCurveClasses X.structureMap, (d.val, 0) ∈ lat.2.1.1 := by
    intro d
    rw [← hcurve0 d]
    exact (congrArg (fun M : AddSubmonoid _ => (curve0 d).val ∈ M) hM).mpr (curve0 d).property
  refine ⟨hm, fun _ _ e => Subtype.ext (congrArg (fun c : lat.2.1.1 => c.val.1) e), ?_⟩
  intro c hc
  exact ⟨⟨c.val.1, (blowupTargetCurve_third_zero_and_fst_effective X I r hr hcodim g c).2⟩,
    Subtype.ext (Prod.ext rfl hc.symm)⟩

end Helpers

end HodgeAtoms
