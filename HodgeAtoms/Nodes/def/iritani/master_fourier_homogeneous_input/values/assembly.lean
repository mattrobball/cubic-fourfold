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
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.values.convolution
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
/-- Convolution assembly: from the bulk-derivative families and a homogeneous
positive input, the dressed series expands by the single-monomial expansion and
the convolution lemma, and the input convolution theorem gives the Fourier
images, solution values, weights, convolution formulas and cone supports. -/
@[blueprint "master_fourier_homogeneous_input_values_assembly"]
theorem masterFourierHomogeneousInput_convolution (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z)) (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (ω : AmpleRealDivisorClass C[X.over,I].blowUp) (N : ℕ) :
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
    let slice (R : M → localizedRationalGiventalSpace X.over I r hr codimension g ω) (d : D) (m : M) :
        LocalizedBorelLoopCohomology F ℂ :=
      (localizedRationalGiventalToSeries X.over I r hr codimension g ω (R m)).coeff
        ⟨lat.1.2.1 (masterBlowupCurveEquiv X.over I d.val), ⟨masterBlowupCurveEquiv X.over I d.val,
          masterBlowupCurveEquiv_mem_effective X.over I d.property, rfl⟩⟩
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
      ∀ (P : MasterFourierParameterSpace X I r hr codimension g θ)
        (sf : Fin N × ℕ → D → M → LocalizedBorelLoopCohomology F ℂ)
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
          (sf (i, k))) →
        (∀ a : Fin N × ℕ,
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
        ∀ l m, ∃ low : ℤ, ∀ k < low, uz a j (l, k) m = 0) →
        ∀ (w : ℤ) (p : D → M → ((Fin N × ℕ) →₀ Polynomial ℂ))
          (R : M → localizedRationalGiventalSpace X.over I r hr codimension g ω),
          MasterFourierHomogeneousInput X I r hr codimension g ω N b degree w p R →
          ∃ (bx' : Λ → M → ℤ → OrdinaryCohomologyRing (ComplexPoint X.over) ℂ)
          (bt' : Λ → M → ℤ → OrdinaryCohomologyRing (ComplexPoint Xt.over) ℂ)
          (cz' : Fin (r-1) → (Λ × ℤ) → M → ℤ → OrdinaryCohomologyRing (ComplexPoint Z.over) ℂ)
          (vx' : Λ → M → Polynomial (OrdinaryCohomologyRing (ComplexPoint X.over) ℂ))
          (vt' : Λ → M → Polynomial (OrdinaryCohomologyRing (ComplexPoint Xt.over) ℂ))
          (uz' : Fin (r-1) → (Λ × ℤ) → M →
          Polynomial (OrdinaryCohomologyRing (ComplexPoint Z.over) ℂ)),
          MasterFourierImages X I r hr codimension g M (slice R) bx' bt' cz' ∧
          OrdinaryFourierSolutionValue X θ ex.1 (fun _ => 1) P.source.primary vx' bx' ∧
          OrdinaryFourierSolutionValue Xt θ ex.2.1 (fun _ => 1) P.blowup.primary vt' bt' ∧
          (∀ j, OrdinaryFourierSolutionValue Z θ ex.2.2
          (fun d => Complex.exp (hScalar r j.val * ((ex.2.2 d).2 : ℂ)))
          (P.center j).primary (uz' j) (cz' j)) ∧
          good CX wt w (fun l m k n => ((vx' l m).coeff k) n ≠ 0) ∧
          good Ct wt w (fun l m k n => ((vt' l m).coeff k) n ≠ 0) ∧
          (∀ j, goodC {l : Λ × ℤ | l.1 ∈ QW} (fun l => wt l.1 - 2 * l.2) w
          (fun l m k n => ((uz' j l m).coeff k) n ≠ 0) ∧
          ∀ l m, ∃ low : ℤ, ∀ k < low, uz' j (l,k) m = 0) ∧
          -- the values are the convolutions of `p` with the values of the families
          (∀ (l : Λ) (m : M), vx' l m = if ∃ i, Odd (θ i) ∧ 1 < m i then 0 else
          ∑ᶠ s : D × {s : M × M // s.1 + s.2 = m},
          (bulkKoszulSign θ (s.2.1.1.toMultiset.sort (fun a b : J => a ≤ b) ++
          s.2.1.2.toMultiset.sort (fun a b : J => a ≤ b)).get) •
          (∑ᶠ q : (Fin N × ℕ) × ℕ, ((p s.1 s.2.1.1 q.1).coeff q.2) •
          ((Polynomial.X : Polynomial (OrdinaryCohomologyRing (ComplexPoint X.over) ℂ)) ^ q.1.2 * vx (q.1.1, q.2) (l - coord s.1) s.2.1.2 :
          Polynomial (OrdinaryCohomologyRing (ComplexPoint X.over) ℂ)) : Polynomial (OrdinaryCohomologyRing (ComplexPoint X.over) ℂ))) ∧
          (∀ (l : Λ) (m : M), vt' l m = if ∃ i, Odd (θ i) ∧ 1 < m i then 0 else
          ∑ᶠ s : D × {s : M × M // s.1 + s.2 = m},
          (bulkKoszulSign θ (s.2.1.1.toMultiset.sort (fun a b : J => a ≤ b) ++
          s.2.1.2.toMultiset.sort (fun a b : J => a ≤ b)).get) •
          (∑ᶠ q : (Fin N × ℕ) × ℕ, ((p s.1 s.2.1.1 q.1).coeff q.2) •
          ((Polynomial.X : Polynomial (OrdinaryCohomologyRing (ComplexPoint Xt.over) ℂ)) ^ q.1.2 * vt (q.1.1, q.2) (l - coord s.1) s.2.1.2 :
          Polynomial (OrdinaryCohomologyRing (ComplexPoint Xt.over) ℂ)) : Polynomial (OrdinaryCohomologyRing (ComplexPoint Xt.over) ℂ))) ∧
          (∀ (j : Fin (r-1)) (l : Λ × ℤ) (m : M), uz' j l m = if ∃ i, Odd (θ i) ∧ 1 < m i then 0 else
          ∑ᶠ s : D × {s : M × M // s.1 + s.2 = m},
          (bulkKoszulSign θ (s.2.1.1.toMultiset.sort (fun a b : J => a ≤ b) ++
          s.2.1.2.toMultiset.sort (fun a b : J => a ≤ b)).get) •
          (∑ᶠ q : (Fin N × ℕ) × ℕ, ((p s.1 s.2.1.1 q.1).coeff q.2) •
          ((Polynomial.X : Polynomial (OrdinaryCohomologyRing (ComplexPoint Z.over) ℂ)) ^ q.1.2 * uz (q.1.1, q.2) j (l.1 - coord s.1, l.2) s.2.1.2 :
          Polynomial (OrdinaryCohomologyRing (ComplexPoint Z.over) ℂ)) : Polynomial (OrdinaryCohomologyRing (ComplexPoint Z.over) ℂ))) ∧
          -- every exponent is that of a curve class of the input plus an element of the cone
          (∀ (l : Λ) (m : M), vx' l m ≠ 0 → ∃ (d : D) (m' : M), m' ≤ m ∧ p d m' ≠ 0 ∧ l - coord d ∈ CX) ∧
          (∀ (l : Λ) (m : M), vt' l m ≠ 0 → ∃ (d : D) (m' : M), m' ≤ m ∧ p d m' ≠ 0 ∧ l - coord d ∈ Ct) ∧
          ∀ (j : Fin (r-1)) (l : Λ × ℤ) (m : M), uz' j l m ≠ 0 → ∃ (d : D) (m' : M), m' ≤ m ∧ p d m' ≠ 0 ∧ l.1 - coord d ∈ QW : Prop) := by
  intro F A H J M Λ D lat QW CX Ct wt coord Xt Z ex slice b one degree hb1 hdeg θ bw good goodC P sf sbx sbt scz vx vt uz hf_a hfam_F w p R hintro
  letI : ModObj (T).X W[X.over,I] := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X.over,I]) :=
    CategoryTheory.Hom.mulAction _
  letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) :=
    complexPoint_continuousSMul W[X.over,I]
  have hdressed_p : MasterFourierDressedSeries X I g N b degree p (slice R) :=
    masterFourierHomogeneousInput_dressed X I r hr codimension g ω N b degree w p R hintro
  have hweight_p := masterFourierHomogeneousInput_weight X I r hr codimension g ω N
    b degree w p R hintro
  obtain ⟨hpodd, hpw⟩ := (fourierPositiveInputWeight_iff _ _ _ _ _).mp hweight_p
  have hpodd_F : ∀ d m, (∃ j, Odd (θ j) ∧ 1 < m j) → p d m = 0 := hpodd
  have hpwt_F : ∀ d m a k n, ((p d m (a, k)).coeff n) ≠ 0 →
      wt (coord d) + bw m + (degree a : ℤ) + 2 * (k : ℤ) + 2 * (n : ℤ) = w := by
    intro d m a k n hn
    have h : wt (coord d) + bw m + (degree a : ℤ) + 2 * (k : ℤ) + 2 * (n : ℤ) = w :=
      hpw d m a k n hn
    exact h
  have hfp : ∀ d m, slice R d m = if ∃ j, Odd (θ j) ∧ 1 < m j then 0 else
      ∑ᶠ s : {s : (D × D) × (M × M) // s.1.1 + s.1.2 = d ∧ s.2.1 + s.2.2 = m},
        (bulkKoszulSign θ (s.1.2.1.toMultiset.sort (fun a b : J => a ≤ b) ++
            s.1.2.2.toMultiset.sort (fun a b : J => a ≤ b)).get) •
          (∑ᶠ q : (Fin N × ℕ) × ℕ, ((p s.1.1.1 s.1.2.1 q.1).coeff q.2) •
            ((localizedZ (ComplexPoint W[X.over,I]) ^ q.1.2) * sf (q.1.1, q.2) s.1.1.2 s.1.2.2 :
              LocalizedBorelLoopCohomology (ComplexPoint W[X.over,I]) ℂ)) :=
    dressedSeries_convolution_formula X I r hr codimension g ω N b one degree hb1 hdeg P sf
      hf_a w p R hintro
  obtain ⟨bx', bt', cz', vx', vt', uz', hImages, hSolX, hSolT, hSolZ, hGoodX, hGoodT,
    hGoodZ, hFormX, hFormT, hFormZ, hSuppX, hSuppT, hSuppZ⟩ :=
    fourierInputConvolution_solutions X I r hr codimension g N degree P (Fin N)
      (fun i => (degree i : ℤ)) sf sbx sbt scz vx
      vt uz hfam_F w p hpodd_F hpwt_F
      (slice R) hfp
  exact ⟨bx', bt', cz', vx', vt', uz', hImages, hSolX, hSolT, hSolZ, hGoodX, hGoodT, hGoodZ,
    hFormX, hFormT, hFormZ, hSuppX, hSuppT, hSuppZ⟩



end HodgeAtoms
