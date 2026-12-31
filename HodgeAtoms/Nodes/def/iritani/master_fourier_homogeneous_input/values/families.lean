module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.«def».iritani.fourier_coefficient_reindex
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.singular_cohomology_gring
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.graded_cohomology_ring_public.singularCohomologyGAlgebra
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_images
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.localizedZ
public import HodgeAtoms.Nodes.«def».iritani.master_blowup.curve_equiv
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign
import HodgeAtoms.Nodes.«def».iritani.master_fourier_images.input_solutions
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input
public import HodgeAtoms.Nodes.«def».iritani.geometric_fourier_unit_factorization
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.h_scalar
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.q_amplitude
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.q_phase
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_substitution_coordinates
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring.actual_novikov_grading
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_novikov_exponents
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_parameter_space
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value
public import HodgeAtoms.Nodes.«def».iritani.fourier_positive_input_weight

import HodgeAtoms.Nodes.«def».iritani.geometric_fourier_unit_factorization.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.api
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative
import HodgeAtoms.Nodes.«def».iritani.master_fourier_dressed_series_bulk_derivative
import HodgeAtoms.Nodes.«def».iritani.master_fourier_dressed_series_expansion
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.values_phi
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.values_conv
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.values_finite
import HodgeAtoms.Nodes.«def».iritani.master_fourier_novikov_exponents.mem_cones
import HodgeAtoms.Nodes.«def».iritani.master_fourier_novikov_exponents.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_dressed_series.api
import HodgeAtoms.Nodes.«def».iritani.fourier_positive_input_weight.api
import HodgeAtoms.Nodes.change.borel_loop_expansion_at_infinity.api
import HodgeAtoms.Nodes.change.fundamental_solution_tangent_coefficient.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.kirwan_novikov_landing.tangent_grading
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_coefficient_extension.center_tangent_degree_relation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring.actual_novikov_grading.api
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Basic.Finite.Prod
import Mathlib.Data.Finsupp.Order
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.values.bulk_family
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.values.finite_cone
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.values.exponent_facts
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.values.convolution
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.values_exponent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fourier_connection_intertwining.base_fourier_maps.child2.operators
import HodgeAtoms.Nodes.«def».iritani.master_fourier_images.cone_finite
import HodgeAtoms.Nodes.«def».iritani.fourier_left_bulk_coefficient.api
import HodgeAtoms.Nodes.«def».iritani.fourier_positive_input_weight.api
import HodgeAtoms.Nodes.«def».iritani.geometric_fourier_unit_factorization.center_bound.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.values.bulk_family
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.values.finite_cone
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.values.exponent_facts
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.values_exponent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fourier_connection_intertwining.base_fourier_maps.child2.operators
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.complexPoint_continuousSMul
public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj BigOperators
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants
open HodgeAtoms.BlowupCoefficientRings
open HodgeAtoms.Nodes.«def».proper_numerical_curve_pushforward
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index
namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "C[" X "," I "]" => masterBlowupCentre X I
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "W[" X "," I "]" => masterBlowup X I

local notation "N₁[" X "]" => oneCycleGroup (X).left ⧸
  (⨅ L : InvertibleSheaf (X).left, (oneCyclePairing (X).hom L).ker)

open scoped Classical in
/-- The bulk-derivative families of the unit series: dressed series of the single
monomials `λ ^ k b i`, their Fourier images, their solution values from the bulk
family wrapper, and the resulting homogeneous positive values on the source,
blowup and center. -/
@[blueprint "master_fourier_homogeneous_input_values_families"]
theorem masterFourierHomogeneousInput_families (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z)) (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (N : ℕ) :
    (by
    letI : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
    letI : ModObj (T).X W[X.over,I] := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X.over,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
    let F := ComplexPoint W[X.over,I]
    let A := Polynomial ℂ
    let H := BorelCohomologyRing F ℂ
    letI : Module A H := Module.compHom H (Polynomial.aeval (R := ℂ) (borelLambda F ℂ)).toRingHom
    let J := Fin N ×ₗ ℕ
    let M := J →₀ ℕ
    let Λ := N₁[X.over] × (Fin 3 → ℤ)
    let D := effectiveNumericalCurveClasses (W[X.over,I]).hom
    let lat := equivariantCurveLattice ℂ X.over I r hr codimension _ g
    let QW := lat.2.1.1
    let CX := lat.2.1.2.1
    let Ct := lat.2.1.2.2
    let wt := lat.1.2.2.2
    let coord (d : D) : Λ := lat.1.2.1 (masterBlowupCurveEquiv X.over I d.val)
    let Xt := smoothCenterBlowupVariety X I r hr codimension
    let Z := (masterCenterNormalData X I r hr codimension).1
    let ex := masterFourierNovikovExponents X I r hr codimension g
    letI : DecidableEq D := Classical.decEq D
    exact ∀ (b : Module.Basis (Fin N) A H) (one : Fin N) (degree : Fin N → ℕ),
      b one = 1 → (∀ i k, k ≠ degree i → (b i) k = 0) →
      let θ (a : J) : ℤ := 2 - (degree a.1 : ℤ) - 2 * (a.2 : ℤ)
      let bw (m : M) : ℤ := m.sum (fun j e => (e : ℤ) * θ j)
      -- `nz l m k n`: the degree-`n` part of the `z ^ k` coefficient at `(l, m)` is nonzero.
      let good (cone : Set Λ) (weight : Λ → ℤ) (w : ℤ) (nz : Λ → M → ℕ → ℕ → Prop) : Prop :=
        ∀ l m k n, nz l m k n → l ∈ cone ∧ (∀ j, Odd (θ j) → m j ≤ 1) ∧
          (n : ℤ) + 2 * (k : ℤ) + weight l + bw m = w
      let goodC (cone : Set (Λ × ℤ)) (weight : (Λ × ℤ) → ℤ) (w : ℤ) (nz : (Λ × ℤ) → M → ℕ → ℕ → Prop) : Prop :=
        ∀ l m k n, nz l m k n → l ∈ cone ∧ (∀ j, Odd (θ j) → m j ≤ 1) ∧
          (n : ℤ) + 2 * (k : ℤ) + weight l + bw m = w
      ∀ (P : MasterFourierParameterSpace X I r hr codimension g θ),
        GeometricFourierUnitFactorization X I r hr codimension g N b one degree P →
        ∃ (sf : Fin N × ℕ → D → M → LocalizedBorelLoopCohomology F ℂ)
          (sbx : Fin N × ℕ → Λ → M → ℤ → OrdinaryCohomologyRing (ComplexPoint X.over) ℂ)
          (sbt : Fin N × ℕ → Λ → M → ℤ → OrdinaryCohomologyRing (ComplexPoint Xt.over) ℂ)
          (scz : Fin N × ℕ → Fin (r-1) → (Λ × ℤ) → M → ℤ →
            OrdinaryCohomologyRing (ComplexPoint Z.over) ℂ)
          (vx : Fin N × ℕ → Λ → M → Polynomial (OrdinaryCohomologyRing (ComplexPoint X.over) ℂ))
          (vt : Fin N × ℕ → Λ → M → Polynomial (OrdinaryCohomologyRing (ComplexPoint Xt.over) ℂ))
          (uz : Fin N × ℕ → Fin (r-1) → (Λ × ℤ) → M →
            Polynomial (OrdinaryCohomologyRing (ComplexPoint Z.over) ℂ)),
          (∀ i k, MasterFourierDressedSeries X I g N b degree
            (fun d m => if d = 0 ∧ m = 0 then Finsupp.single (i, 0) (Polynomial.X ^ k) else 0)
            (sf (i, k))) ∧
          (∀ a : Fin N × ℕ,
            good CX wt (degree a.1 + 2 * (a.2 : ℤ)) (fun l m k n => ((vx a l m).coeff k) n ≠ 0) ∧
            good Ct wt (degree a.1 + 2 * (a.2 : ℤ)) (fun l m k n => ((vt a l m).coeff k) n ≠ 0) ∧
            ∀ j, goodC {l : Λ × ℤ | l.1 ∈ QW} (fun l => wt l.1 - 2 * l.2)
                (degree a.1 + 2 * (a.2 : ℤ)) (fun l m k n => ((uz a j l m).coeff k) n ≠ 0) ∧
              ∀ l m, ∃ low : ℤ, ∀ k < low, uz a j (l,k) m = 0) ∧
          ∀ a : Fin N × ℕ,
      MasterFourierImages X I r hr codimension g M (sf a) (sbx a) (sbt a) (scz a) ∧
      OrdinaryFourierSolutionValue X θ ex.1 (fun _ => 1) P.source.primary
        (vx a) (sbx a) ∧
      OrdinaryFourierSolutionValue Xt θ ex.2.1 (fun _ => 1) P.blowup.primary
        (vt a) (sbt a) ∧
      (∀ j, OrdinaryFourierSolutionValue Z θ ex.2.2
        (fun d => Complex.exp (hScalar r j.val * ((ex.2.2 d).2 : ℂ)))
        (P.center j).primary (uz a j) (scz a j)) ∧
      good CX wt ((degree a.1 : ℤ) + 2 * (a.2 : ℤ))
        (fun l m k n => ((vx a l m).coeff k) n ≠ 0) ∧
      good Ct wt ((degree a.1 : ℤ) + 2 * (a.2 : ℤ))
        (fun l m k n => ((vt a l m).coeff k) n ≠ 0) ∧
      ∀ j, goodC {l : Λ × ℤ | l.1 ∈ QW} (fun l => wt l.1 - 2 * l.2)
          ((degree a.1 : ℤ) + 2 * (a.2 : ℤ))
          (fun l m k n => ((uz a j l m).coeff k) n ≠ 0) ∧
        ∀ l m, ∃ low : ℤ, ∀ k < low, uz a j (l, k) m = 0 : Prop) := by
  intro F A H J M Λ D lat QW CX Ct wt coord Xt Z ex b one degree hb1 hdeg θ bw good goodC P hP
  obtain ⟨f, bx, bt, cz, hf_dressed, hf_images, hsolx, hsolt, hsolz⟩ :=
    geometricFourierUnitFactorization_images X I r hr codimension g N b one degree P hP
  obtain ⟨φX, φXt, hφXpos, hφXfin, hφXtpos, hφXtfin⟩ :=
    coneWeights_exists X I r hr codimension g
  have hdim : ∀ Y : SmoothProjectiveComplexVariety,
      SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom := by
    intro Y
    exact SmoothOfRelativeDimension.of_isIntegral Y.over.hom
  have hproper : ∀ Y : SmoothProjectiveComplexVariety, IsProper Y.over.hom := by
    intro Y
    haveI : IsProjective Y.over.hom := Y.projective
    infer_instance
  haveI := hdim X
  haveI := hdim Xt
  haveI := hdim Z
  haveI := hproper X
  haveI := hproper Xt
  haveI := hproper Z
  haveI : IsProper (X.over.left ↘ Spec (.of ℂ)) := inferInstanceAs (IsProper X.over.hom)
  haveI : IsProper (Xt.over.left ↘ Spec (.of ℂ)) := inferInstanceAs (IsProper Xt.over.hom)
  haveI : IsProper (Z.over.left ↘ Spec (.of ℂ)) := inferInstanceAs (IsProper Z.over.hom)
  haveI : SmoothOfRelativeDimension (TopologicalSpace.dim X.over.left)
      (X.over.left ↘ Spec (.of ℂ)) := SmoothOfRelativeDimension.of_isIntegral X.over.hom
  haveI : SmoothOfRelativeDimension (TopologicalSpace.dim Xt.over.left)
      (Xt.over.left ↘ Spec (.of ℂ)) := SmoothOfRelativeDimension.of_isIntegral Xt.over.hom
  haveI : SmoothOfRelativeDimension (TopologicalSpace.dim Z.over.left)
      (Z.over.left ↘ Spec (.of ℂ)) := SmoothOfRelativeDimension.of_isIntegral Z.over.hom
  obtain ⟨haddX, hzeroX, hfibX, hmemX, hevenwt⟩ := sourceExponentFacts X I r hr codimension g
  obtain ⟨haddT, hzeroT, hfibT, hmemT, -⟩ := blowupExponentFacts X I r hr codimension g
  obtain ⟨haddZ, hzeroZ, hfibZ, hmemZ, hwtLZ⟩ := centerExponentFacts X I r hr codimension g
  have hwtLX : ∀ d, wt (ex.1 d) = 2 *
      numericalTangentFirstChernDegree (k := ℂ) (X := X.over.left)
        (TopologicalSpace.dim X.over.left) d :=
    exponentWeightSource X I r hr codimension g
  have hwtLT : ∀ d, wt (ex.2.1 d) = 2 *
      numericalTangentFirstChernDegree (k := ℂ) (X := Xt.over.left)
        (TopologicalSpace.dim Xt.over.left) d :=
    exponentWeightBlowup X I r hr codimension g
  choose bound hb0 hsuper hpole hexbound horigin using
    geometricFourierUnitFactorization_center_bound X I r hr codimension g N b one degree P hP
  have hQWCX : ∀ l ∈ QW, l ∈ CX := by
    intro l hl
    show l ∈ lat.2.1.2.1
    rw [fourierInputCX_eq X I r hr codimension g]
    exact AddSubmonoid.mem_sup_left (AddSubmonoid.mem_sup_left hl)
  have hQWCt : ∀ l ∈ QW, l ∈ Ct := by
    intro l hl
    show l ∈ lat.2.1.2.2
    rw [fourierInputCt_eq X I r hr codimension g]
    exact AddSubmonoid.mem_sup_left (AddSubmonoid.mem_sup_left hl)
  have hτ00X : P.source.primary 0 0 = 0 := by
    have hqne : ((0, ![0, -1, 1]) : Λ) ≠ 0 := by
      intro hh
      have h2 := congrFun (congrArg Prod.snd hh) 1
      simp at h2
    have hgenX : ((0, ![0, -1, 1]) : Λ) ∈ CX := by
      show (0, ![0, -1, 1]) ∈ lat.2.1.2.1
      rw [fourierInputCX_eq X I r hr codimension g]
      exact AddSubmonoid.mem_sup_right
        (AddSubmonoid.subset_closure (Set.mem_singleton (0, ![0, -1, 1])))
    have hnegX : ∀ q : Λ, q ∈ CX → q ≠ 0 → (0 : Λ) - q ∉ CX := by
      intro q hq hq0 hmem
      have hpos1 : (0 : ℝ) < φX q := hφXpos q hq hq0
      have hpos2 : (0 : ℝ) < φX ((0 : Λ) - q) :=
        hφXpos _ hmem (by
          intro hh
          apply hq0
          rw [← neg_eq_zero, ← zero_sub]
          exact hh)
      have heq : φX ((0 : Λ) - q) = -φX q := by simp [map_sub]
      linarith
    have hnorm := (geometricFourierUnitFactorization_source_norm_general X I r hr codimension g N
      b one degree P hP (0 : Λ) ⟨zero_mem _, hnegX _ hgenX hqne,
        fun d hd hd0 => hnegX d (hQWCX d hd) hd0⟩).1
    rw [hnorm]
    have hlead : (0 : Λ) ≠ (0, ![1, 0, -1]) := by
      intro hh
      have h2 := congrFun (congrArg Prod.snd hh) 0
      simp at h2
    simp [hlead]
  have hτ00T : P.blowup.primary 0 0 = 0 := by
    have hqne : ((0, ![0, 1, -1]) : Λ) ≠ 0 := by
      intro hh
      have h2 := congrFun (congrArg Prod.snd hh) 1
      simp at h2
    have hgenT : ((0, ![0, 1, -1]) : Λ) ∈ Ct := by
      show (0, ![0, 1, -1]) ∈ lat.2.1.2.2
      rw [fourierInputCt_eq X I r hr codimension g]
      apply AddSubmonoid.mem_sup_left
      apply AddSubmonoid.mem_sup_right
      exact AddSubmonoid.subset_closure (Set.mem_singleton _)
    have hnegT : ∀ q : Λ, q ∈ Ct → q ≠ 0 → (0 : Λ) - q ∉ Ct := by
      intro q hq hq0 hmem
      have hpos1 : (0 : ℝ) < φXt q := hφXtpos q hq hq0
      have hpos2 : (0 : ℝ) < φXt ((0 : Λ) - q) :=
        hφXtpos _ hmem (by
          intro hh
          apply hq0
          rw [← neg_eq_zero, ← zero_sub]
          exact hh)
      have heq : φXt ((0 : Λ) - q) = -φXt q := by simp [map_sub]
      linarith
    have hnorm := (geometricFourierUnitFactorization_blowup_norm_general X I r hr codimension g N
      b one degree P hP (0 : Λ) ⟨zero_mem _, hnegT _ hgenT hqne,
        fun d hd hd0 => hnegT d (hQWCt d hd) hd0⟩).1
    rw [hnorm]
    have hlead : (0 : Λ) ≠ (0, ![0, 0, 1]) := by
      intro hh
      have h2 := congrFun (congrArg Prod.snd hh) 2
      simp at h2
    simp [hlead]
  have hparityOfEven : ∀ (w b : ℤ) (n : ℕ), Even w → (n : ℤ) + w + b = 2 →
      (Odd n ↔ Odd b) := by
    intro w b n hev hdeg
    obtain ⟨c, hc⟩ := hev
    constructor
    · intro hn
      obtain ⟨k, hk⟩ := hn
      refine ⟨-(k : ℤ) - c, ?_⟩
      have hkZ : (n : ℤ) = 2 * (k : ℤ) + 1 := by exact_mod_cast hk
      linarith
    · intro hb
      obtain ⟨k, hk⟩ := hb
      have hoddZ : Odd ((n : ℤ)) := ⟨-c - k, by linarith⟩
      exact_mod_cast hoddZ
  have hparityX : ∀ (l : Λ) (m : M) (n : ℕ), (P.source.primary l m) n ≠ 0 →
      (Odd n ↔ Odd (m.sum fun j e => (e : ℤ) * θ j)) := by
    intro l m n hn
    have hdeg : (n : ℤ) + wt l + (m.sum fun j e => (e : ℤ) * θ j) = 2 :=
      P.source.primary_degree l m n hn
    exact hparityOfEven _ _ _ (hevenwt l) hdeg
  have hparityT : ∀ (l : Λ) (m : M) (n : ℕ), (P.blowup.primary l m) n ≠ 0 →
      (Odd n ↔ Odd (m.sum fun j e => (e : ℤ) * θ j)) := by
    intro l m n hn
    have hdeg : (n : ℤ) + wt l + (m.sum fun j e => (e : ℤ) * θ j) = 2 :=
      P.blowup.primary_degree l m n hn
    exact hparityOfEven _ _ _ (hevenwt l) hdeg
  have hfamX := ordinaryFourierSolutionBulkFamily X θ ex.1 (fun _ => 1) (CX.prod ⊤)
    P.source.primary P.source.regular bx wt (CX : Set Λ)
    rfl (fun d d' => by simp) haddX hzeroX hfibX
    (fun d => AddSubmonoid.mem_prod.mpr ⟨hmemX d, trivial⟩)
    (fun x hx => finite_lists_prod_cone CX φX hφXpos hφXfin x hx)
    (fun l m hlm => (P.source.support l m (Or.inl (fun hl =>
      hlm (AddSubmonoid.mem_prod.mpr ⟨hl, trivial⟩)))).1)
    (fun l m hlm => (P.source.support l m (Or.inl (fun hl =>
      hlm (AddSubmonoid.mem_prod.mpr ⟨hl, trivial⟩)))).2)
    hτ00X
    (fun l m hodd => (P.source.support l m (Or.inr hodd)).1)
    (fun l m hodd => (P.source.support l m (Or.inr hodd)).2)
    hparityX hsolx hwtLX
    (fun l m n hn => P.source.primary_degree l m n hn)
    (fun l m k n hn => P.source.regular_degree l m k n hn)
    (fun l m hlm => (AddSubmonoid.mem_prod.mp hlm).1)
  obtain ⟨vxJ, hvxJ⟩ := hfamX
  have hfamT := ordinaryFourierSolutionBulkFamily Xt θ ex.2.1 (fun _ => 1) (Ct.prod ⊤)
    P.blowup.primary P.blowup.regular bt wt (Ct : Set Λ)
    rfl (fun d d' => by simp) haddT hzeroT hfibT
    (fun d => AddSubmonoid.mem_prod.mpr ⟨hmemT d, trivial⟩)
    (fun x hx => finite_lists_prod_cone Ct φXt hφXtpos hφXtfin x hx)
    (fun l m hlm => (P.blowup.support l m (Or.inl (fun hl =>
      hlm (AddSubmonoid.mem_prod.mpr ⟨hl, trivial⟩)))).1)
    (fun l m hlm => (P.blowup.support l m (Or.inl (fun hl =>
      hlm (AddSubmonoid.mem_prod.mpr ⟨hl, trivial⟩)))).2)
    hτ00T
    (fun l m hodd => (P.blowup.support l m (Or.inr hodd)).1)
    (fun l m hodd => (P.blowup.support l m (Or.inr hodd)).2)
    hparityT hsolt hwtLT
    (fun l m n hn => P.blowup.primary_degree l m n hn)
    (fun l m k n hn => P.blowup.regular_degree l m k n hn)
    (fun l m hlm => (AddSubmonoid.mem_prod.mp hlm).1)
  obtain ⟨vtJ, hvtJ⟩ := hfamT
  let wtLZ : (Λ × ℤ) →+ ℤ :=
    { toFun := fun l => wt l.1 - 2 * l.2
      map_zero' := by simp
      map_add' := fun a b => by
        simp only [Prod.fst_add, Prod.snd_add, map_add]
        ring }
  have hfamZ : ∀ j, ∃ v' : J → (Λ × ℤ) → M →
      Polynomial (OrdinaryCohomologyRing (ComplexPoint Z.over) ℂ), ∀ a : J,
        OrdinaryFourierSolutionValue Z θ ex.2.2
          (fun d => Complex.exp (hScalar r j.val * ((ex.2.2 d).2 : ℂ)))
          (P.center j).primary (v' a)
          (fun l m z => fourierLeftBulkCoefficient θ a m •
            cz j l (m + Finsupp.single a 1) (z - 1)) ∧
        (∀ l m, ((l, m + Finsupp.single a 1) ∉
          poleConeSubmonoid QW (bound j) (hsuper j) (hb0 j)) → v' a l m = 0) ∧
        (∀ (l : Λ × ℤ) (m : M) (k n : ℕ), ((v' a l m).coeff k) n ≠ 0 →
          (n : ℤ) + 2 * (k : ℤ) + wtLZ l + (m.sum fun j e => (e : ℤ) * θ j) =
            2 - θ a) ∧
        (∀ l m, (∃ j', Odd (θ j') ∧ 1 < m j') → v' a l m = 0) ∧
        (∀ l m, v' a l m ≠ 0 → l.1 ∈ QW) := by
    intro j
    have hchar0 : (fun d => Complex.exp (hScalar r j.val * ((ex.2.2 d).2 : ℂ)))
        (0 : effectiveNumericalCurveClasses Z.structureMap) = 1 := by
      show Complex.exp (hScalar r j.val * ((ex.2.2 0).2 : ℂ)) = 1
      rw [masterFourierNovikovExponents_center_snd]
      simp
    have hcharAdd : ∀ d d', (fun d => Complex.exp (hScalar r j.val * ((ex.2.2 d).2 : ℂ)))
        (d + d') = (fun d => Complex.exp (hScalar r j.val * ((ex.2.2 d).2 : ℂ))) d *
        (fun d => Complex.exp (hScalar r j.val * ((ex.2.2 d).2 : ℂ))) d' := by
      intro d d'
      show Complex.exp (hScalar r j.val * ((ex.2.2 (d + d')).2 : ℂ)) =
        Complex.exp (hScalar r j.val * ((ex.2.2 d).2 : ℂ)) *
          Complex.exp (hScalar r j.val * ((ex.2.2 d').2 : ℂ))
      rw [masterFourierNovikovExponents_center_add X I r hr codimension g d d']
      simp only [Prod.snd_add]
      push_cast
      rw [mul_add, Complex.exp_add]
    have hτsuppZ : ∀ l m, (l, m) ∉ poleConeSubmonoid QW (bound j) (hsuper j) (hb0 j) →
        (P.center j).primary l m = 0 := by
      intro l m hlm
      by_cases hl1 : l.1 ∈ QW
      · have hlt : l.2 < -(bound j l.1 m : ℤ) := by
          by_contra hc
          exact hlm ((poleConeSubmonoid_mem QW (bound j) (hsuper j) (hb0 j) (l, m)).mpr
            ⟨hl1, le_of_not_gt hc⟩)
        exact (hpole j l.1 m l.2 hlt).1
      · exact ((P.center j).support l m (Or.inl (fun hmem => hl1 (Set.mem_prod.mp hmem).1))).1
    have hvsuppZ : ∀ l m, (l, m) ∉ poleConeSubmonoid QW (bound j) (hsuper j) (hb0 j) →
        (P.center j).regular l m = 0 := by
      intro l m hlm
      by_cases hl1 : l.1 ∈ QW
      · have hlt : l.2 < -(bound j l.1 m : ℤ) := by
          by_contra hc
          exact hlm ((poleConeSubmonoid_mem QW (bound j) (hsuper j) (hb0 j) (l, m)).mpr
            ⟨hl1, le_of_not_gt hc⟩)
        exact (hpole j l.1 m l.2 hlt).2
      · exact ((P.center j).support l m (Or.inl (fun hmem => hl1 (Set.mem_prod.mp hmem).1))).2
    have hparityZ : ∀ (l : Λ × ℤ) (m : M) (n : ℕ), ((P.center j).primary l m) n ≠ 0 →
        (Odd n ↔ Odd (m.sum fun j e => (e : ℤ) * θ j)) := by
      intro l m n hn
      have hdeg : (n : ℤ) + wtLZ l + (m.sum fun j e => (e : ℤ) * θ j) = 2 :=
        (P.center j).primary_degree l m n hn
      exact hparityOfEven _ _ _ ((hevenwt l.1).sub (even_two_mul _)) hdeg
    exact ordinaryFourierSolutionBulkFamily Z θ ex.2.2
      (fun d => Complex.exp (hScalar r j.val * ((ex.2.2 d).2 : ℂ)))
      (poleConeSubmonoid QW (bound j) (hsuper j) (hb0 j))
      (P.center j).primary (P.center j).regular (cz j) wtLZ {l : Λ × ℤ | l.1 ∈ QW}
      hchar0 hcharAdd haddZ hzeroZ hfibZ
      (fun d => (poleConeSubmonoid_mem QW (bound j) (hsuper j) (hb0 j) _).mpr
        ⟨hmemZ d, hexbound j d⟩)
      (fun x hx => finite_lists_pole_cone QW (bound j) (hsuper j) (hb0 j) φX
        (fun l hl hl0 => hφXpos l (hQWCX l hl) hl0)
        (fun B => (hφXfin B).subset (fun l hl => ⟨hQWCX l hl.1, hl.2⟩)) x hx)
      hτsuppZ hvsuppZ (horigin j 0 le_rfl).1
      (fun l m hodd => ((P.center j).support l m (Or.inr hodd)).1)
      (fun l m hodd => ((P.center j).support l m (Or.inr hodd)).2)
      hparityZ (hsolz j) (fun d => hwtLZ d)
      (fun l m n hn => (P.center j).primary_degree l m n hn)
      (fun l m k n hn => (P.center j).regular_degree l m k n hn)
      (fun l m hlm => ((poleConeSubmonoid_mem QW (bound j) (hsuper j) (hb0 j) _).mp hlm).1)
  choose uzJ huzJ using hfamZ
  have hθa : ∀ a : Fin N × ℕ, θ (toLex a) = 2 - (degree a.1 : ℤ) - 2 * (a.2 : ℤ) := fun a => rfl
  have hgood : ∀ a : Fin N × ℕ,
      good CX wt (degree a.1 + 2 * (a.2 : ℤ))
        (fun l m k n => ((vxJ (toLex a) l m).coeff k) n ≠ 0) ∧
      good Ct wt (degree a.1 + 2 * (a.2 : ℤ))
        (fun l m k n => ((vtJ (toLex a) l m).coeff k) n ≠ 0) ∧
      ∀ j, goodC {l : Λ × ℤ | l.1 ∈ QW} (fun l => wt l.1 - 2 * l.2)
          (degree a.1 + 2 * (a.2 : ℤ))
          (fun l m k n => ((uzJ j (toLex a) l m).coeff k) n ≠ 0) ∧
        ∀ l m, ∃ low : ℤ, ∀ k < low, uzJ j (toLex a) (l, k) m = 0 := by
    intro a
    have hneX : ∀ l m k n, ((vxJ (toLex a) l m).coeff k) n ≠ 0 → vxJ (toLex a) l m ≠ 0 :=
      fun l m k n hn hv => hn (by rw [hv]; simp)
    have hneT : ∀ l m k n, ((vtJ (toLex a) l m).coeff k) n ≠ 0 → vtJ (toLex a) l m ≠ 0 :=
      fun l m k n hn hv => hn (by rw [hv]; simp)
    have hneZ : ∀ j l m k n, ((uzJ j (toLex a) l m).coeff k) n ≠ 0 →
        uzJ j (toLex a) l m ≠ 0 :=
      fun j l m k n hn hv => hn (by rw [hv]; simp)
    refine ⟨?_, ?_, fun j => ⟨?_, ?_⟩⟩
    · intro l m k n hn
      refine ⟨(hvxJ (toLex a)).2.2.2.2 l m (hneX l m k n hn), ?_, ?_⟩
      · intro j hj
        by_contra hc
        exact hneX l m k n hn ((hvxJ (toLex a)).2.2.2.1 l m ⟨j, hj, by omega⟩)
      · have hw : (n : ℤ) + 2 * (k : ℤ) + wt l + bw m = 2 - θ (toLex a) :=
          (hvxJ (toLex a)).2.2.1 l m k n hn
        rw [hθa a] at hw
        linarith
    · intro l m k n hn
      refine ⟨(hvtJ (toLex a)).2.2.2.2 l m (hneT l m k n hn), ?_, ?_⟩
      · intro j hj
        by_contra hc
        exact hneT l m k n hn ((hvtJ (toLex a)).2.2.2.1 l m ⟨j, hj, by omega⟩)
      · have hw : (n : ℤ) + 2 * (k : ℤ) + wt l + bw m = 2 - θ (toLex a) :=
          (hvtJ (toLex a)).2.2.1 l m k n hn
        rw [hθa a] at hw
        linarith
    · intro l m k n hn
      refine ⟨(huzJ j (toLex a)).2.2.2.2 l m (hneZ j l m k n hn), ?_, ?_⟩
      · intro j' hj
        by_contra hc
        exact hneZ j l m k n hn ((huzJ j (toLex a)).2.2.2.1 l m ⟨j', hj, by omega⟩)
      · have hw : (n : ℤ) + 2 * (k : ℤ) + (wt l.1 - 2 * l.2) + bw m = 2 - θ (toLex a) :=
          (huzJ j (toLex a)).2.2.1 l m k n hn
        rw [hθa a] at hw
        linarith
    · intro l m
      refine ⟨-(bound j l (m + Finsupp.single (toLex a) 1) : ℤ), fun k hk => ?_⟩
      apply (huzJ j (toLex a)).2.1 (l, k) m
      intro hmem
      have hle := ((poleConeSubmonoid_mem QW (bound j) (hsuper j) (hb0 j) _).mp hmem).2
      exact (not_le_of_gt hk) hle
  letI : ModObj (T).X W[X.over,I] := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X.over,I]) :=
    CategoryTheory.Hom.mulAction _
  letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) :=
    complexPoint_continuousSMul W[X.over,I]
  let sf : Fin N × ℕ → D → M →
      LocalizedBorelLoopCohomology (ComplexPoint W[X.over,I]) ℂ := fun a d m =>
    fourierLeftBulkCoefficient θ (toLex a) m •
      (localizedZ (ComplexPoint W[X.over,I]) * f d (m + Finsupp.single (toLex a) 1))
  let sbx : Fin N × ℕ → Λ → M → ℤ → OrdinaryCohomologyRing (ComplexPoint X.over) ℂ :=
    fun a l m z => fourierLeftBulkCoefficient θ (toLex a) m •
      bx l (m + Finsupp.single (toLex a) 1) (z - 1)
  let sbt : Fin N × ℕ → Λ → M → ℤ → OrdinaryCohomologyRing (ComplexPoint Xt.over) ℂ :=
    fun a l m z => fourierLeftBulkCoefficient θ (toLex a) m •
      bt l (m + Finsupp.single (toLex a) 1) (z - 1)
  let scz : Fin N × ℕ → Fin (r - 1) → (Λ × ℤ) → M → ℤ →
      OrdinaryCohomologyRing (ComplexPoint Z.over) ℂ :=
    fun a j l m z => fourierLeftBulkCoefficient θ (toLex a) m •
      cz j l (m + Finsupp.single (toLex a) 1) (z - 1)
  have hf_a : ∀ a : Fin N × ℕ, MasterFourierDressedSeries X I g N b degree
      (fun d m => @ite ((Fin N × ℕ) →₀ Polynomial ℂ) (d = 0 ∧ m = 0)
        (@instDecidableAnd (d = 0) (m = 0) (Classical.decEq ↥D d 0) inferInstance)
        (Finsupp.single (a.1, 0) (Polynomial.X ^ a.2)) 0)
      (sf a) :=
    fun a => by
      have h := masterFourierDressedSeries_bulk_derivative X I g N b one degree hb1 hdeg f
        hf_dressed (toLex a)
      convert h using 2
      funext m
      split_ifs with hd <;> rfl
  have hfam_F : ∀ a : Fin N × ℕ,
      MasterFourierImages X I r hr codimension g M (sf a) (sbx a) (sbt a) (scz a) ∧
      OrdinaryFourierSolutionValue X θ ex.1 (fun _ => 1) P.source.primary
        (vxJ (toLex a)) (sbx a) ∧
      OrdinaryFourierSolutionValue Xt θ ex.2.1 (fun _ => 1) P.blowup.primary
        (vtJ (toLex a)) (sbt a) ∧
      (∀ j, OrdinaryFourierSolutionValue Z θ ex.2.2
        (fun d => Complex.exp (hScalar r j.val * ((ex.2.2 d).2 : ℂ)))
        (P.center j).primary (uzJ j (toLex a)) (scz a j)) ∧
      good CX wt ((degree a.1 : ℤ) + 2 * (a.2 : ℤ))
        (fun l m k n => ((vxJ (toLex a) l m).coeff k) n ≠ 0) ∧
      good Ct wt ((degree a.1 : ℤ) + 2 * (a.2 : ℤ))
        (fun l m k n => ((vtJ (toLex a) l m).coeff k) n ≠ 0) ∧
      ∀ j, goodC {l : Λ × ℤ | l.1 ∈ QW} (fun l => wt l.1 - 2 * l.2)
          ((degree a.1 : ℤ) + 2 * (a.2 : ℤ))
          (fun l m k n => ((uzJ j (toLex a) l m).coeff k) n ≠ 0) ∧
        ∀ l m, ∃ low : ℤ, ∀ k < low, uzJ j (toLex a) (l, k) m = 0 := by
    intro a
    have himg := masterFourierImages_bulk_shift X I r hr codimension g M M f bx bt cz hf_images
      (fun m => m + Finsupp.single (toLex a) 1) (fun m => fourierLeftBulkCoefficient θ (toLex a) m)
    exact ⟨himg, (hvxJ (toLex a)).1, (hvtJ (toLex a)).1, fun j => (huzJ j (toLex a)).1,
      (hgood a).1, (hgood a).2.1, (hgood a).2.2⟩
  exact ⟨sf, sbx, sbt, scz, fun a => vxJ (toLex a), fun a => vtJ (toLex a),
    fun a j => uzJ j (toLex a), (fun i k => hf_a (i, k)), fun a => hgood a, hfam_F⟩

end HodgeAtoms
