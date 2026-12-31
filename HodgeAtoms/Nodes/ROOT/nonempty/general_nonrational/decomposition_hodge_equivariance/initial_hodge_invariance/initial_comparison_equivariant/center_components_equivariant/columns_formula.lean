module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_frame
import HodgeAtoms.Nodes.«def».iritani.completed_fourier_projections
public import HodgeAtoms.Nodes.«def».iritani.geometric_fourier_unit_factorization
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input
public import HodgeAtoms.Nodes.«def».iritani.master_shifted_fourier_word
public import HodgeAtoms.Nodes.«def».iritani.center_ramified_reindex_public.centerAmplitudePower
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.finite_slice_basis.actual_slice_family
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.q_amplitude
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.q_phase
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.fourier_BC_initial_columns.center_fourier_columns.center_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.fourier_BC_initial_columns.center_fourier_columns.center_restriction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.initial_hodge_invariance.initial_comparison_equivariant.center_components_equivariant.columns_projection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.correlator_evaluation
public import HodgeAtoms.Nodes.«def».iritani.initial_slice_columns
public import HodgeAtoms.Nodes.«def».iritani.master_center_chern_gaussian
public import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback
import HodgeAtoms.Nodes.«def».iritani.initial_slice_columns.api
import HodgeAtoms.Nodes.«def».iritani.master_center_chern_gaussian.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_source_filtration.center_map_word
import HodgeAtoms.Nodes.«def».iritani.master_fourier_source_filtration.base_map_sub
import HodgeAtoms.Nodes.«def».iritani.geometric_fourier_unit_factorization.api
import HodgeAtoms.Nodes.«def».iritani.cohomological_center_chern_gaussian.leading_term
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.initial_hodge_invariance.initial_comparison_equivariant.center_components_equivariant.pole

public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory CategoryTheory.Limits
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring (AmpleRealDivisorClass)
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj DirectSum BigOperators Classical AlgebraicGeometry ContDiff Manifold TensorProduct
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index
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

attribute [local irreducible] masterFourierSourceFiltration CompletedFourierProjections

theorem initialCenterColumns_formula
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I
      ⟨Torus, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (h : DegenerationHyperplaneClasses g)
    (ampleW : AmpleRealDivisorClass (masterBlowupCentre X.over I).blowUp)
    {ιX ιZ : ℕ → Type}
    (bX : ∀ d, Module.Basis (ιX d) ℂ ((TopCat.of (ComplexPoint X.over)).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) d))
    (bZ : ∀ d, Module.Basis (ιZ d) ℂ ((TopCat.of (ComplexPoint
      (Over.mk (I.subschemeι ≫ X.over.hom)))).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) d))
    (unitX : ∃ i, bX 0 i = (TopCat.of (ComplexPoint X.over)).singularCohomologyZeroOne (k := ℂ))
    (unitZ : ∃ i, bZ 0 i = (TopCat.of (ComplexPoint
      (Over.mk (I.subschemeι ≫ X.over.hom)))).singularCohomologyZeroOne (k := ℂ))
    {N : ℕ} (frame : MasterEquivariantFrame X I g N)
    (one : Fin N) (hOne : frame.basis one = 1)
    (P : MasterFourierParameterSpace X I r hr codimension g
      (fun (a : Fin N ×ₗ ℕ) => 2 - (frame.degree a.1 : ℤ) - 2 * (a.2 : ℤ)))
    (hP : GeometricFourierUnitFactorization X I r hr codimension g N frame.basis one
      frame.degree P)
    (B) (C)
    (hBC : IritaniInitialSliceColumns X I r hr codimension g ampleW h bX bZ
      (unitX.imp fun _ hi => hi.trans (TopCat.singularCohomologyZeroOne_def _))
      (unitZ.imp fun _ hi => hi.trans (TopCat.singularCohomologyZeroOne_def _)) frame P B C) :
    let cn := masterCenterNormalData X I r hr codimension
    let YZ := Over.mk (I.subschemeι ≫ X.over.hom)
    let HC := OrdinaryCohomologyRing (ComplexPoint cn.1.over) ℂ
    let K := (Σ d, ιX d) ⊕ (Σ d, Fin (r - 1) × ιZ d)
    let stride : ℤ := if Even r then 1 else 2
    let amp := centerAmplitudePower r hr
    let toCenter := ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.hom)
    let inclusion : YZ ⟶ X.over := Over.homMk I.subschemeι rfl
    let resX := ordinaryCohomologyPullback ℂ (Point.continuousMap inclusion)
    let pole : K → ℕ := Sum.elim (fun _ => 0) (fun i => i.2.1.val + 1)
    let input : K → LaurentSeries (LaurentPolynomial HC) := Sum.elim
      (fun i => HahnSeries.C (LaurentPolynomial.C
        (toCenter (resX (DirectSum.of _ i.1 (bX i.1 i.2))))))
      (fun i => HahnSeries.single (-((i.2.1.val : ℤ) + 1)) (LaurentPolynomial.C
        (((-1 : ℂ) ^ i.2.1.val) • toCenter (DirectSum.of _ i.1 (bZ i.1 i.2.2)))))
    let tailSeries (j : Fin (r-1)) : PowerSeries (LaurentPolynomial HC) :=
      PowerSeries.mk fun k => LaurentPolynomial.C ((P.center j).primary (0,k) 0) *
        LaurentPolynomial.T (-1)
    let Em (j : Fin (r-1)) : PowerSeries (LaurentPolynomial HC) :=
      PowerSeries.mk fun k => ∑ a ∈ Finset.range (k + 1), (a.factorial : ℂ)⁻¹ •
        PowerSeries.coeff k ((-(tailSeries j)) ^ a)
    (∀ j i k, Polynomial.toLaurent (C j i k) =
      if stride ∣ k - amp then
        ((qAmplitude r : ℂ) * qPhase r j.val) •
          (HahnSeries.ofPowerSeries ℤ (LaurentPolynomial HC) (Em j) *
            masterCenterChernGaussian X I r hr codimension j (input i)).coeff ((k - amp) / stride)
      else 0) ∧
    (∀ j i, let raw := masterCenterChernGaussian X I r hr codimension j (input i)
      let scaled : PowerSeries (LaurentPolynomial HC) := PowerSeries.mk fun k : ℕ =>
        ((qAmplitude r : ℂ) * qPhase r j.val) • raw.coeff ((k : ℤ) - pole i)
      let normalized : PowerSeries (LaurentPolynomial HC) := PowerSeries.mk fun k : ℕ =>
        ∑ a ∈ Finset.range (k + 1), (a.factorial : ℂ)⁻¹ •
          PowerSeries.coeff k ((-(tailSeries j)) ^ a * scaled)
      ∀ k, let offset := k - amp + stride * pole i
        Polynomial.toLaurent (C j i k) = if 0 ≤ offset ∧ stride ∣ offset then
          PowerSeries.coeff (offset / stride).toNat normalized else 0) := by
  intro cn YZ HC K stride amp toCenter inclusion resX pole input tailSeries Em
  let : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
  let : ModObj (Torus).X W[X.over,I] := g.action
  let : MulAction (𝟙_ (Over S) ⟶ (Torus).X) (ComplexPoint W[X.over,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  let : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  let : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) :=
    complexPoint_continuousSMul W[X.over,I]
  let : MulAction ℂˣ (ComplexPoint Z[X.over,I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Z[X.over,I]))
  let : ContinuousSMul ℂˣ (ComplexPoint Z[X.over,I]) :=
    trivialTorusAction_continuousSMul (ComplexPoint Z[X.over,I])
  have : AlgebraicGeometry.IsIntegral X.over.left := X.isIntegral
  have : ConnectedSpace X.over.left := inferInstance
  have : ConnectedSpace I.subscheme := inferInstance
  have : Smooth X.over.hom := X.smooth
  obtain ⟨Φ, hC, key⟩ := initialCenterColumns_projection X I r hr codimension g h ampleW bX bZ
    unitX unitZ frame one hOne P hP B C hBC
  have hall (j : Fin (r-1)) (i : K) (k : ℤ) :
      Polynomial.toLaurent (C j i k) =
        if stride ∣ k - amp then
          ((qAmplitude r : ℂ) * qPhase r j.val) •
            (HahnSeries.ofPowerSeries ℤ (LaurentPolynomial HC) (Em j) *
              masterCenterChernGaussian X I r hr codimension j (input i)).coeff ((k - amp) / stride)
        else 0 := by
    have hzero : ∀ d : ℕ, Φ j k d 0 = 0 := by
      intro d
      apply Polynomial.toLaurent_injective
      refine (key d 0 0 0 (by rw [map_zero, map_zero, map_zero, zero_mul]; rfl) j k).trans ?_
      simp only [map_zero, masterCenterChernGaussian_zero, mul_zero, HahnSeries.coeff_zero,
        smul_zero, ite_self]
    rw [hC]
    rcases i with i | ⟨q, l, m⟩
    · refine (congrArg Polynomial.toLaurent (DFinsupp.sum_single_index
        (h := fun (d : ℕ) w => Φ j k d w) (hzero i.1))).trans ?_
      have hres := actualSliceFamily_fst_centerRestriction X.over ⟨X.isIntegral, X.projective⟩ I r hr
        codimension g h bX bZ (unitX.imp fun _ hi => hi.trans (TopCat.singularCohomologyZeroOne_def _))
        (unitZ.imp fun _ hi => hi.trans (TopCat.singularCohomologyZeroOne_def _)) i.1 i.2
      refine (key i.1 _ _ 0 (hres.trans (by rw [pow_zero, mul_one])) j k).trans ?_
      dsimp only [input, Sum.elim_inl, toCenter, resX, inclusion]
      rw [Nat.cast_zero, neg_zero, HahnSeries.C_apply]
      have hp : ordinaryCohomologyPullback ℂ (Point.continuousMap
          (Over.homMk I.subschemeι rfl : Z[X.over,I] ⟶ X.over)) (DirectSum.of _ i.1 (bX i.1 i.2)) = _ :=
        Stack.ordinaryCohomologyPullback_lof ℂ (TopCat.ofHom (Point.continuousMap
          (Over.homMk I.subschemeι rfl : Z[X.over,I] ⟶ X.over))) i.1 (bX i.1 i.2)
      rw [hp]
      rfl
    · refine (congrArg Polynomial.toLaurent (DFinsupp.sum_single_index
        (h := fun (d : ℕ) w => Φ j k d w) (hzero (2 * l.val + q + 2)))).trans ?_
      have hres := actualSliceFamily_snd_centerRestriction X.over ⟨X.isIntegral, X.projective⟩ I r hr
        codimension g h bX bZ (unitX.imp fun _ hi => hi.trans (TopCat.singularCohomologyZeroOne_def _))
        (unitZ.imp fun _ hi => hi.trans (TopCat.singularCohomologyZeroOne_def _)) q l m
      refine (key (2 * l.val + q + 2) _ _ (l.val + 1) hres j k).trans ?_
      dsimp only [input, Sum.elim_inr, toCenter]
      rw [Nat.cast_add, Nat.cast_one, map_smul]
  refine ⟨hall, fun j i => ?_⟩
  intro raw scaled normalized k offset
  have hi : ∀ t < -(pole i : ℤ), (input i).coeff t = 0 := by
    intro t ht
    rcases i with x | z <;>
      simp only [input, pole, Sum.elim_inl, Sum.elim_inr, HahnSeries.C_apply,
        HahnSeries.coeff_single, Nat.cast_zero, Nat.cast_add, Nat.cast_one] at ht ⊢ <;>
      exact if_neg (by omega)
  have hrw : ∀ t < -(pole i : ℤ), raw.coeff t = 0 := by
    unfold raw
    rw [masterCenterChernGaussian_def]
    exact (cohomologicalCenterChernGaussian_leading_term _ r hr j _ (pole i) (input i) hi).1
  obtain ⟨-, -, -, -, hprim⟩ := geometricFourierUnitFactorization_center X I r hr codimension g N
    frame.basis one frame.degree P hP j
  have ht : PowerSeries.coeff 0 (tailSeries j) = 0 := by
    simp only [tailSeries, PowerSeries.coeff_mk, Nat.cast_zero, (hprim 0 le_rfl).1, map_zero, zero_mul]
  exact (hall j i k).trans (coeff_truncExpNeg_ramified_pole (tailSeries j) ht raw (pole i)
    hrw _ stride (by unfold stride; split <;> decide) (k - amp))

end HodgeAtoms
